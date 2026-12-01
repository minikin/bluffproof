# Spec 34: RFC 6238 TOTP Drift Window and Replay Protection

- **Status:** Draft
- **Target Languages:** Lean 4, Rust, TypeScript, Python
- **Wire Contract:** Unsigned safe integers (`0 .. 9007199254740991`) and `camelCase` JSON keys

## Context

Time-based One-Time Password (TOTP) verifiers under RFC 6238 tolerate bounded clock skew around the current time step while rejecting replayed or older steps. Implementations across Lean 4, Rust, TypeScript, and Python must derive the same current time step, clamp window bounds without overflow, and advance `lastAcceptedStep` strictly monotonically on acceptance.

## Wire Contract

All numeric wire values are unsigned safe integers in `0 .. 9007199254740991` (`2^53 - 1`). Keys use `camelCase`, and sums like `currentStep + windowSteps` must use exact arithmetic before clamping `windowEnd` to `9007199254740991`:

- `Config`: `{ "stepSec": uint, "windowSteps": uint, "lastAcceptedStep": uint }`
- `TotpAttempt`: `{ "nowSec": uint, "candidateStep": uint }`
- `VerifyReason`: `"accepted" | "invalidConfig" | "outOfWindow" | "replay"`
- `TotpState`: `{ "lastAcceptedStep": uint }`
- `AttemptDecision`: `{ "nowSec": uint, "currentStep": uint, "candidateStep": uint, "windowStart": uint, "windowEnd": uint, "absDrift": uint, "accepted": bool, "reason": VerifyReason, "lastAcceptedStepAfter": uint }`
- `SpecInput`: `{ "config": Config, "attempts": TotpAttempt[] }`
- `SpecOutput`: `{ "finalState": TotpState, "decisions": AttemptDecision[], "acceptedCount": uint, "rejectedCount": uint }`

## Rules

- **Rule 1 (Initial watermark):** `initState(config)` initializes `lastAcceptedStep` to `config.lastAcceptedStep`.
- **Rule 2 (Zero step-period guard):** When `config.stepSec == 0`, reject every attempt with `accepted = false` and `reason = "invalidConfig"`. Set `currentStep`, `windowStart`, `windowEnd`, and `absDrift` to `0` while keeping `lastAcceptedStep` unchanged.
- **Rule 3 (Current step and drift window):** When `config.stepSec > 0`, `currentStep = nowSec / config.stepSec` using integer floor division. Lower bound `windowStart = max(0, currentStep - windowSteps)` saturates at `0`, exact upper bound is `currentStep + windowSteps`, `windowEnd = min(9007199254740991, currentStep + windowSteps)`, and `absDrift = |candidateStep - currentStep|`.
- **Rule 4 (Out-of-window rejection):** If `candidateStep < windowStart` or `candidateStep > currentStep + windowSteps`, reject with `accepted = false`, `reason = "outOfWindow"`, and leave `lastAcceptedStep` unchanged.
- **Rule 5 (Replay protection):** When `candidateStep` is inside `[windowStart, currentStep + windowSteps]` and `candidateStep <= state.lastAcceptedStep`, reject with `accepted = false`, `reason = "replay"`, and leave `lastAcceptedStep` unchanged.
- **Rule 6 (Acceptance and watermark advance):** When `candidateStep` is inside `[windowStart, currentStep + windowSteps]` and `candidateStep > state.lastAcceptedStep`, set `state.lastAcceptedStep = candidateStep` and emit `accepted = true` with `reason = "accepted"`.
- **Rule 7 (Strict monotonicity and trace accounting):** Accepted `candidateStep` values form a strictly increasing sequence above `config.lastAcceptedStep`. Output `decisions` preserves attempt order with `acceptedCount + rejectedCount == attempts.length`.

## Acceptance Scenarios

### Scenario 1: Clock drift acceptance, replay rejection, and out-of-window bounds

- **Given** `config = { stepSec: 30, windowSteps: 1, lastAcceptedStep: 99 }`
- **When** evaluating:
  1. `{ nowSec: 3005, candidateStep: 100 }`
  2. `{ nowSec: 3015, candidateStep: 100 }`
  3. `{ nowSec: 3030, candidateStep: 101 }`
  4. `{ nowSec: 3030, candidateStep: 100 }`
  5. `{ nowSec: 3030, candidateStep: 103 }`
- **Then**:
  - Attempt 1 is accepted at `currentStep = 100`, advancing `lastAcceptedStep` to `100`.
  - Attempt 2 is rejected as `"replay"` (`100 <= 100`).
  - Attempt 3 is accepted at `currentStep = 101`, advancing `lastAcceptedStep` to `101`.
  - Attempt 4 is in `[100, 102]` with `absDrift = 1` but rejected as `"replay"` (`100 <= 101`).
  - Attempt 5 is rejected as `"outOfWindow"` (`103 > 102`), leaving `acceptedCount = 2`, `rejectedCount = 3`, and `finalState.lastAcceptedStep = 101`.

### Scenario 2: Near-zero saturation and backward drift within window

- **Given** `config = { stepSec: 30, windowSteps: 2, lastAcceptedStep: 0 }`
- **When** evaluating `[{ nowSec: 29, candidateStep: 0 }, { nowSec: 29, candidateStep: 2 }, { nowSec: 120, candidateStep: 3 }]`
- **Then** attempt 1 (`0 <= 0`) is `"replay"`, attempt 2 (`absDrift = 2`) is `"accepted"` (`lastAcceptedStep = 2`), and attempt 3 (`currentStep = 4`, `absDrift = 1`) is `"accepted"` (`lastAcceptedStep = 3`).

### Scenario 3: Invalid stepSec guard and maximum safe integer window clamping

- **Given** `{ stepSec: 0, windowSteps: 1, lastAcceptedStep: 50 }` with `{ nowSec: 3000, candidateStep: 100 }`, and `{ stepSec: 1, windowSteps: 5, lastAcceptedStep: 9007199254740989 }` with `{ nowSec: 9007199254740990, candidateStep: 9007199254740991 }`
- **When** evaluating both inputs
- **Then** the zero-step config rejects with `"invalidConfig"` keeping `lastAcceptedStep = 50`, and the ceiling case clamps `windowEnd` to `9007199254740991` and accepts `candidateStep = 9007199254740991`.
