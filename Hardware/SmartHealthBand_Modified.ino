#include <Wire.h>
#include <BLEDevice.h>
#include <BLEServer.h>
#include <BLEUtils.h>
#include <BLE2902.h>

#include <MAX30105.h>
#include <heartRate.h>
#include <Adafruit_MPU6050.h>
#include <ClosedCube_MAX30205.h>
#include <ArduinoJson.h>
#include "spo2_algorithm.h"  // SparkFun SPO2 Algorithm

/* ================= BLE ================= */
#define SERVICE_UUID        "12345678-1234-1234-1234-1234567890ab"
#define CHARACTERISTIC_UUID "abcd1234-ab12-cd34-ef56-abcdef123456"

BLECharacteristic *pCharacteristic;
bool deviceConnected = false;

class MyServerCallbacks: public BLEServerCallbacks {
    void onConnect(BLEServer* pServer)    { deviceConnected = true; }
    void onDisconnect(BLEServer* pServer) {
      deviceConnected = false;
      BLEDevice::startAdvertising();
    }
};

/* ================= Sensors ================= */
MAX30105            max30102;
Adafruit_MPU6050    mpu;
ClosedCube_MAX30205 tempSensor;

/* ================================================================
   MAX30102 — HR & SpO2
   ================================================================ */

// EMA-smoothed output values sent over BLE
float hrFiltered   = 0;
float spo2Filtered = 0;

// [MOD-3][MOD-4] Anchors used for spike rejection / history tracking
float lastValidHR   = 0;
float lastValidSpO2 = 0;

unsigned long lastBeatTime = 0;  // kept for library compatibility

// ── Range limits ──────────────────────────────────────────────────
#define HR_MIN   40
#define HR_MAX   200
#define SPO2_MIN 80   // [MOD-4] Reject SpO2 below 80 (bad contact / noise)
#define SPO2_MAX 100  // [MOD-4] Reject values above 100 (impossible)

// ── Detection / filtering thresholds ─────────────────────────────
#define FINGER_THRESHOLD  30000  // IR ADC count; below → no finger

// [MOD-2] How many consecutive ticks must agree before state flips
#define NO_FINGER_CONFIRM  15   // ticks of low-IR  → declare "not wearing"
#define FINGER_CONFIRM      5   // ticks of high-IR → declare "wearing"

// [MOD-3] Spike rejection: max BPM change allowed in a single EMA update
#define HR_MAX_JUMP  20

// [MOD-3] Consecutive valid algorithm outputs required before updating EMA
#define HR_VALID_STREAK  5

// [MOD-5] Number of samples that must be collected before the algorithm runs
#define WARMUP_SAMPLES  100     // must equal the buffer length below

// [MOD-7] How often (ms) the SparkFun algorithm is allowed to execute
#define ALGORITHM_INTERVAL  1000

// ── SparkFun algorithm sample buffers ────────────────────────────
// [MOD-6] These are now a true sliding window (index 0 = oldest, 99 = newest).
//         bufferIndex has been removed; memmove manages the window instead.
uint32_t irBuffer[100];
uint32_t redBuffer[100];

int32_t spo2;
int32_t hr;
int8_t  spo2Valid;
int8_t  hrValid;

// [MOD-1][MOD-2] Wearing-state variables
bool fingerDetected     = false;  // True when band is reliably worn
int  noFingerCount      = 0;      // Consecutive low-IR loop ticks
int  fingerConfirmCount = 0;      // Consecutive high-IR loop ticks

// [MOD-5] Warm-up state — reset whenever the band is removed
bool warmupComplete = false;  // True once WARMUP_SAMPLES samples collected
int  sampleCount    = 0;      // Counts samples during the warm-up phase

// [MOD-3] Streak counter for HR validation gate
int consecutiveValidHR = 0;

/* ================= Step Counter ================= */
int   stepCount  = 0;
float prevMag    = 1.0;
unsigned long lastStepTime = 0;

#define STEP_THRESHOLD 1.5
#define STEP_DELAY     300

/* ================= Fall Detection ================= */
bool  freeFall     = false;
bool  impact       = false;
bool  fallDetected = false;

unsigned long freeFallTime   = 0;
unsigned long impactTime     = 0;
unsigned long lastMotionTime = 0;

#define FREE_FALL_THRESHOLD 0.4
#define IMPACT_THRESHOLD    2.5
#define INACTIVITY_TIME     3000
#define MOTION_THRESHOLD    1.2

/* ================= Timers ================= */
unsigned long lastBLETime       = 0;
unsigned long lastMPUTime       = 0;
unsigned long lastAlgorithmTime = 0;  // [MOD-7] Gate for algorithm rate-limiting

/* ================= Utility ================= */
float magnitude(float x, float y, float z) {
  return sqrt(x * x + y * y + z * z);
}

/* ================= Step Detection (unchanged) ================= */
void detectStep(float ax, float ay, float az) {
  float mag   = magnitude(ax, ay, az);
  float delta = abs(mag - prevMag);
  prevMag = mag;

  if (delta > STEP_THRESHOLD && millis() - lastStepTime > STEP_DELAY) {
    stepCount++;
    lastStepTime = millis();
  }
}

/* ================= Fall Detection (unchanged) ================= */
void detectFall(float ax, float ay, float az) {
  float mag = magnitude(ax, ay, az) / 9.81;

  if (mag < FREE_FALL_THRESHOLD && !freeFall) {
    freeFall     = true;
    freeFallTime = millis();
  }

  if (freeFall && mag > IMPACT_THRESHOLD) {
    impact     = true;
    impactTime = millis();
  }

  if (impact) {
    if (mag > MOTION_THRESHOLD) lastMotionTime = millis();

    if (millis() - impactTime     > INACTIVITY_TIME &&
        millis() - lastMotionTime > INACTIVITY_TIME) {
      fallDetected = true;
    }
  }

  if (millis() - freeFallTime > 3000 && !impact) {
    freeFall = false;
  }
}

/* ================================================================
   [MOD-3] processHR — validate, spike-reject, streak-gate, EMA update
   Called once per ALGORITHM_INTERVAL when warmupComplete == true.

   Rules (all must pass to update hrFiltered):
     1. Algorithm must report hrValid == 1
     2. Raw value must be inside [HR_MIN, HR_MAX]
     3. Jump from current EMA must be <= HR_MAX_JUMP
     4. At least HR_VALID_STREAK consecutive calls must have passed

   On any failure: streak resets, hrFiltered is kept unchanged.
   ================================================================ */
void processHR(int32_t newHR, bool valid) {
  // ── Gate 1: algorithm confidence + physiological range ──────────
  if (!valid || newHR < HR_MIN || newHR > HR_MAX) {
    // Uncertain or impossible reading — reset streak, keep prior EMA
    consecutiveValidHR = 0;
    return;
  }

  // ── Gate 2: spike rejection ──────────────────────────────────────
  // Only applied once we already have a stable baseline.
  // A jump larger than HR_MAX_JUMP BPM in one call is treated as noise.
  if (hrFiltered > 0.0f && fabsf((float)newHR - hrFiltered) > HR_MAX_JUMP) {
    // Sudden spike detected — discard, reset streak, keep current EMA
    consecutiveValidHR = 0;
    return;
  }

  // ── Gate 3: streak accumulation ──────────────────────────────────
  // Reading passed both gates; increment streak (cap to avoid overflow)
  if (consecutiveValidHR < HR_VALID_STREAK) {
    consecutiveValidHR++;
  }

  // Only update EMA once we have enough consecutive clean outputs.
  // A single lucky valid reading in a noisy burst is ignored.
  if (consecutiveValidHR >= HR_VALID_STREAK) {
    if (hrFiltered == 0.0f) {
      // Cold start: seed the filter directly instead of blending with 0
      hrFiltered = (float)newHR;
    } else {
      // EMA with alpha = 0.15
      // New reading has only 15% influence → slow, stable output.
      // Original was alpha = 0.25 (too reactive).
      hrFiltered = 0.85f * hrFiltered + 0.15f * (float)newHR;
    }
    lastValidHR = hrFiltered;  // Update anchor for next spike check
  }
}

/* ================================================================
   [MOD-4] processSpO2 — validate, EMA update
   Called once per ALGORITHM_INTERVAL when warmupComplete == true.

   Rules:
     1. Algorithm must report spo2Valid == 1
     2. Value must be inside [SPO2_MIN, SPO2_MAX]

   On failure: spo2Filtered is kept unchanged (no zeroing).
   ================================================================ */
void processSpO2(int32_t newSpO2, bool valid) {
  // ── Gate: algorithm confidence + physiological range ────────────
  if (!valid || newSpO2 < SPO2_MIN || newSpO2 > SPO2_MAX) {
    // Invalid or out-of-range — preserve current value, return silently
    return;
  }

  if (spo2Filtered == 0.0f) {
    // Cold start: seed directly
    spo2Filtered = (float)newSpO2;
  } else {
    // EMA with alpha = 0.12 (stronger smoothing than original's 0.20).
    // SpO2 is physiologically very stable; small alpha keeps output clean.
    spo2Filtered = 0.88f * spo2Filtered + 0.12f * (float)newSpO2;
  }
  lastValidSpO2 = spo2Filtered;
}

/* ================= Setup (unchanged) ================= */
void setup() {
  Serial.begin(115200);
  Wire.begin(21, 22);

  // MAX30102
  if (!max30102.begin(Wire, I2C_SPEED_FAST)) {
    Serial.println("MAX30102 not found");
    while (1);
  }
  max30102.setup();
  max30102.setPulseAmplitudeRed(0x3F);
  max30102.setPulseAmplitudeIR(0x3F);

  // MPU6050
  if (!mpu.begin()) {
    Serial.println("MPU6050 not found");
    while (1);
  }
  mpu.setAccelerometerRange(MPU6050_RANGE_4_G);
  mpu.setFilterBandwidth(MPU6050_BAND_21_HZ);

  // MAX30205
  tempSensor.begin(0x48);

  // BLE
  BLEDevice::init("SmartHealthBand");
  BLEServer *server = BLEDevice::createServer();
  server->setCallbacks(new MyServerCallbacks());
  BLEService *service = server->createService(SERVICE_UUID);

  pCharacteristic = service->createCharacteristic(
    CHARACTERISTIC_UUID,
    BLECharacteristic::PROPERTY_NOTIFY | BLECharacteristic::PROPERTY_READ
  );
  pCharacteristic->addDescriptor(new BLE2902());

  service->start();

  BLEAdvertising *pAdvertising = BLEDevice::getAdvertising();
  pAdvertising->addServiceUUID(SERVICE_UUID);
  pAdvertising->setScanResponse(true);
  pAdvertising->setMinPreferred(0x06);
  pAdvertising->setMinPreferred(0x12);
  BLEDevice::startAdvertising();
}

/* ================= Loop ================= */
void loop() {
  unsigned long currentMillis = millis();

  /* ============================================================
     MAX30102 — read raw values, manage wearing state and buffers
     ============================================================ */
  long irValue  = max30102.getIR();
  long redValue = max30102.getRed();

  if (irValue < FINGER_THRESHOLD) {
    /* ── IR below threshold: finger absent or contact too weak ── */

    // Reset re-wearing counter so future attachment must be confirmed fresh
    fingerConfirmCount = 0;

    // [MOD-2] Count consecutive low-IR ticks; cap to prevent overflow
    if (noFingerCount <= NO_FINGER_CONFIRM) noFingerCount++;

    // Flip to "not wearing" only after sustained low-IR, not a single blip.
    // Prevents a momentary lift or pressure change from triggering removal.
    if (noFingerCount >= NO_FINGER_CONFIRM && fingerDetected) {
      fingerDetected = false;

      // [MOD-1][MOD-5][MOD-6] Full reset — all state clears on removal.
      // Warm-up must complete again from scratch on next wear.
      hrFiltered         = 0.0f;
      spo2Filtered       = 0.0f;
      lastValidHR        = 0.0f;
      lastValidSpO2      = 0.0f;
      consecutiveValidHR = 0;
      warmupComplete     = false;   // [MOD-5] Force fresh warm-up on re-wear
      sampleCount        = 0;       // [MOD-5] Reset warm-up counter
      lastAlgorithmTime  = 0;       // [MOD-7] Reset algorithm timer
      memset(irBuffer,  0, sizeof(irBuffer));   // [MOD-6] Zero stale samples
      memset(redBuffer, 0, sizeof(redBuffer));
      lastBeatTime = currentMillis;             // Library compatibility reset
    }

  } else {
    /* ── IR above threshold: finger present ── */

    // Reset the removal debounce counter
    noFingerCount = 0;

    // [MOD-2] Require FINGER_CONFIRM consecutive high-IR ticks before
    // declaring "wearing". First contact is often unstable; waiting a few
    // extra ticks avoids triggering the normal path on a brief touch.
    if (fingerConfirmCount <= FINGER_CONFIRM) fingerConfirmCount++;

    if (!fingerDetected && fingerConfirmCount >= FINGER_CONFIRM) {
      fingerDetected = true;  // Band confirmed as re-worn
    }

    if (fingerDetected) {
      /* ── [MOD-5] WARM-UP PHASE: collect first WARMUP_SAMPLES samples ──
         Fill the buffer sequentially from index 0.
         No algorithm, no filter updates, no BLE health data during this phase.
         The BLE section below sends {"wearing":false} until warmupComplete. */
      if (!warmupComplete) {
        irBuffer[sampleCount]  = (uint32_t)irValue;
        redBuffer[sampleCount] = (uint32_t)redValue;
        sampleCount++;

        if (sampleCount >= WARMUP_SAMPLES) {
          // All 100 warm-up samples are now in the buffer in chronological
          // order (index 0 = first sample, index 99 = most recent).
          warmupComplete    = true;
          // Seed the algorithm timer so the first run happens after
          // exactly one ALGORITHM_INTERVAL, not immediately.
          lastAlgorithmTime = currentMillis;
        }

      } else {
        /* ── [MOD-6] SLIDING WINDOW: shift + append ──────────────────
           Moves all 99 existing samples one position toward index 0
           (discarding the oldest sample at [0]), then places the newest
           sample at index 99. The buffer always stays in strict
           chronological order, which is required by the SparkFun algorithm.

           Cost: two memmove() calls on 99 × 4 = 396 bytes each.
           At 240 MHz this is negligible compared to the I2C read above. */
        memmove(irBuffer,  irBuffer  + 1, 99 * sizeof(uint32_t));
        memmove(redBuffer, redBuffer + 1, 99 * sizeof(uint32_t));
        irBuffer[99]  = (uint32_t)irValue;
        redBuffer[99] = (uint32_t)redValue;

        /* ── [MOD-7] RATE-LIMITED ALGORITHM: once per ALGORITHM_INTERVAL ──
           Running the 100-sample SparkFun algorithm every loop iteration
           (potentially kHz) produced near-identical results each cycle and
           introduced high-frequency noise into the HR output.
           Limiting to once per second gives the window time to accumulate
           genuinely new data between runs. */
        if (currentMillis - lastAlgorithmTime >= ALGORITHM_INTERVAL) {
          lastAlgorithmTime = currentMillis;

          maxim_heart_rate_and_oxygen_saturation(
            irBuffer, 100,
            redBuffer,
            &spo2,
            &spo2Valid,
            &hr,
            &hrValid
          );

          // [MOD-3] HR: spike rejection + streak gate + EMA
          processHR(hr, hrValid == 1);

          // [MOD-4] SpO2: range gate + stronger EMA
          processSpO2(spo2, spo2Valid == 1);
        }
      }
    }
  }

  /* ============================================================
     MPU6050 — step counting + fall detection (unchanged, runs always)
     ============================================================ */
  if (currentMillis - lastMPUTime >= 20) {
    lastMPUTime = currentMillis;
    sensors_event_t a, g, t;
    mpu.getEvent(&a, &g, &t);

    detectStep(a.acceleration.x, a.acceleration.y, a.acceleration.z);
    detectFall(a.acceleration.x, a.acceleration.y, a.acceleration.z);
  }

  /* ============================================================
     BLE — transmit every 1 second (timer interval unchanged)
     ============================================================ */
  if (currentMillis - lastBLETime >= 1000) {
    lastBLETime = currentMillis;

    // Single output buffer used by both branches — avoids double stack alloc
    char buffer[256];

    if (!fingerDetected || !warmupComplete) {
      /* ── [MOD-1][MOD-5] Not worn OR still in warm-up ──────────────
         Both states send {"wearing":false}.

         During warm-up, fingerDetected is true but warmupComplete is false.
         We still send {"wearing":false} here to prevent the receiver from
         seeing HR=0 / SpO2=0.0 while filters are uninitialized.
         Once all 100 warm-up samples are collected and the first algorithm
         run completes, the next BLE tick will send the full health JSON.

         StaticJsonDocument<32> is intentionally tiny (RAM optimisation). */
      StaticJsonDocument<32> doc;
      doc["wearing"] = false;
      serializeJson(doc, buffer, sizeof(buffer));

    } else {
      /* ── Band worn + warm-up complete: normal full JSON ────────────
         Key names and value rounding are identical to the original. */
      float temperature = tempSensor.readTemperature();

      StaticJsonDocument<256> doc;
      doc["hr"]    = round(hrFiltered);
      doc["spo2"]  = round(spo2Filtered * 10.0) / 10.0;
      doc["temp"]  = round(temperature  * 100.0) / 100.0;
      doc["steps"] = stepCount;
      doc["fall"]  = fallDetected;
      serializeJson(doc, buffer, sizeof(buffer));
    }

    if (deviceConnected) {
      pCharacteristic->setValue(buffer);
      pCharacteristic->notify();
    }

    Serial.println(buffer);

    // Reset fall flag after each transmission (unchanged behaviour)
    if (fallDetected) fallDetected = false;
  }
}
