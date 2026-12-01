# Spec 34: RFC 6238 TOTP Drift Window and Replay Protection

**Status:** Implemented
**Module:** `formal/Specs/TotpWindow.lean`, `src/specs/totp_window.rs`, `ts/specs/totpWindow.ts`, `py/bluffproof_specs/specs/totp_window.py`.

## Context

TOTP verifiers (RFC 6238) permit bounded clock drift around `currentStep = nowSec / stepSec` while tracking `lastAcceptedStep` so replayed or older time steps cannot authenticate twice. Wide `currentStep + windowSteps` must not overflow 53 bits before clamping `windowEnd`, and drift below zero saturates at `windowStart = 0`.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys. `currentStep + windowSteps` computes in `Nat`, `u128`, `BigInt`, or Python `int` before clamping `windowEnd` to `9007199254740991`.

- `Config`: `{ "stepSec": uint, "windowSteps": uint, "lastAcceptedStep": uint }`
- `TotpAttempt`: `{ "nowSec": uint, "candidateStep": uint }`
- `VerifyReason`: `"accepted" | "invalidConfig" | "outOfWindow" | "replay"`
- `TotpState`: `{ "lastAcceptedStep": uint }`
- `AttemptDecision`: `{ "nowSec": uint, "currentStep": uint, "candidateStep": uint, "windowStart": uint, "windowEnd": uint, "absDrift": uint, "accepted": bool, "reason": VerifyReason, "lastAcceptedStepAfter": uint }`
- `SpecInput`: `{ "config": Config, "attempts": TotpAttempt[] }`
- `SpecOutput`: `{ "finalState": TotpState, "decisions": AttemptDecision[], "acceptedCount": uint, "rejectedCount": uint }`

## Rules

- **Rule 1 (Watermark init):** `initState(config)` initializes `lastAcceptedStep = config.lastAcceptedStep`.
- **Rule 2 (Zero period guard):** When `config.stepSec == 0`, reject every attempt with `accepted = false` and `reason = "invalidConfig"`. Zero `currentStep`, `windowStart`, `windowEnd`, and `absDrift` leaving `lastAcceptedStep` fixed.
- **Rule 3 (Step and window bounds):** When `config.stepSec > 0`, `currentStep = nowSec / config.stepSec` (floor division) and `windowStart = max(0, currentStep - windowSteps)` saturating at `0`. Set `windowEnd = min(9007199254740991, currentStep + windowSteps)` and `absDrift = |candidateStep - currentStep|`.
- **Rule 4 (Out-of-window vs replay vs accept):** If `candidateStep < windowStart` or `candidateStep > currentStep + windowSteps`, reject with `"outOfWindow"`. Else if `candidateStep <= state.lastAcceptedStep`, reject with `"replay"`. Else update `state.lastAcceptedStep = candidateStep` and accept with `"accepted"`.
- **Rule 5 (Monotonic watermark and counts):** Accepted steps strictly increase above `config.lastAcceptedStep`, `decisions.length == attempts.length`, and `acceptedCount + rejectedCount == attempts.length`.

## Acceptance tests

### Scenario: Clock drift, replay rejection, and out-of-window rejection

```text
Given config = { stepSec: 30, windowSteps: 1, lastAcceptedStep: 99 }
When  evaluating:
      1. { nowSec: 3005, candidateStep: 100 }
      2. { nowSec: 3015, candidateStep: 100 }
      3. { nowSec: 3030, candidateStep: 101 }
      4. { nowSec: 3030, candidateStep: 100 }
      5. { nowSec: 3030, candidateStep: 103 }
Then  attempt 1 accepts at currentStep = 100 (lastAcceptedStep = 100)
And   attempt 2 rejects as "replay" (100 <= 100)
And   attempt 3 accepts at currentStep = 101 (lastAcceptedStep = 101)
And   attempt 4 rejects as "replay" (100 <= 101) even though absDrift = 1
And   attempt 5 rejects as "outOfWindow" (103 > 102)
And   acceptedCount = 2, rejectedCount = 3, finalState.lastAcceptedStep = 101
```

### Scenario: Zero-clamped window start and step-0 replay

```text
Given config = { stepSec: 30, windowSteps: 2, lastAcceptedStep: 0 }
When  evaluating [{ nowSec: 29, candidateStep: 0 }, { nowSec: 29, candidateStep: 2 }, { nowSec: 120, candidateStep: 3 }]
Then  attempt 1 rejects as "replay" (0 <= 0)
And   attempt 2 accepts (absDrift = 2, lastAcceptedStep = 2)
And   attempt 3 accepts (currentStep = 4, absDrift = 1, lastAcceptedStep = 3)
```

### Scenario: Zero stepSec guard and ceiling clamping

```text
Given zero = { stepSec: 0, windowSteps: 1, lastAcceptedStep: 50 } with { nowSec: 3000, candidateStep: 100 }
And   ceil = { stepSec: 1, windowSteps: 5, lastAcceptedStep: 9007199254740989 } with { nowSec: 9007199254740990, candidateStep: 9007199254740991 }
Then  zero rejects with "invalidConfig" keeping lastAcceptedStep = 50
And   ceil clamps windowEnd to 9007199254740991 and accepts candidateStep = 9007199254740991
```
