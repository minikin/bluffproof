# Spec 05: Circuit Breaker State Machine

**Status:** Implemented
**Module:** `formal/Specs/CircuitBreaker.lean`, `src/specs/circuit_breaker.rs`, `ts/specs/circuitBreaker.ts`, `py/bluffproof_specs/specs/circuit_breaker.py`.

## Context

Service clients isolate failing dependencies with a three-state breaker (`closed`, `open`, `halfOpen`) that trips after consecutive failures, blocks requests across a cooldown interval, and closes again after repeated successes. Cooldown comparison and monotonic clock tracking prevent skewed timestamps or zero thresholds from triggering premature recovery or 53-bit sum overflow.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys. Cooldown checks (`openedAtMs + openTimeoutMs <= effectiveTimeMs`) subtract when `openedAtMs <= effectiveTimeMs` or widen to `Nat`, `u128`, `BigInt`, or Python `int`.

- `EventKind`: `"probe" | "success" | "failure"`
- `BreakerState`: `"closed" | "open" | "halfOpen"`
- `Config`: `{ "failureThreshold": uint, "openTimeoutMs": uint, "halfOpenSuccesses": uint }`
- `BreakerEvent`: `{ "kind": EventKind, "timestampMs": uint }`
- `SpecInput`: `{ "config": Config, "events": BreakerEvent[] }`
- `Decision`: `{ "kind": EventKind, "effectiveTimeMs": uint, "allowed": bool, "stateAfter": BreakerState, "consecutiveFailures": uint, "halfOpenSuccesses": uint }`
- `BreakerSnapshot`: `{ "state": BreakerState, "consecutiveFailures": uint, "halfOpenSuccesses": uint, "openedAtMs": uint, "lastTimestampMs": uint }`
- `SpecOutput`: `{ "finalState": BreakerSnapshot, "decisions": Decision[], "allowedCount": uint, "rejectedCount": uint, "tripCount": uint, "recoveryCount": uint }`

## Rules

- **Rule 1 (Initial state and threshold clamping):** `initState` starts in `"closed"` with zero counters, `openedAtMs = 0`, and `lastTimestampMs = 0`. Zero thresholds normalize to `1`: `effFailureThreshold = max(1, config.failureThreshold)` and `effHalfOpenSuccesses = max(1, config.halfOpenSuccesses)`.
- **Rule 2 (Monotonic clock):** Each event computes `effectiveTimeMs = max(state.lastTimestampMs, event.timestampMs)`.
- **Rule 3 (Cooldown transition):** Before handling an event, if `state == "open"` and `openedAtMs + config.openTimeoutMs <= effectiveTimeMs`, the state becomes `"halfOpen"`. `consecutiveFailures`, `halfOpenSuccesses`, and `openedAtMs` all reset to `0`.
- **Rule 4 (Open block):** If `state == "open"` after Rule 3, the event returns `allowed = false` leaving state, counters, and `openedAtMs` unchanged.
- **Rule 5 (Closed transitions):** In `"closed"`, `"probe"` is allowed with no counter change, and `"success"` sets `consecutiveFailures = 0`. `"failure"` increments `consecutiveFailures`, and reaching `effFailureThreshold` trips to `"open"` with `openedAtMs = effectiveTimeMs`, zeroed counters, and `tripCount + 1`.
- **Rule 6 (Half-open recovery):** In `"halfOpen"`, `"probe"` leaves counters fixed and `"failure"` re-trips to `"open"` (`openedAtMs = effectiveTimeMs`, `tripCount + 1`). `"success"` increments `halfOpenSuccesses`, and reaching `effHalfOpenSuccesses` moves to `"closed"` with zeroed counters and `recoveryCount + 1`.
- **Rule 7 (Bounds and trace accounting):** Ending in `"closed"` satisfies `consecutiveFailures < effFailureThreshold`, ending in `"halfOpen"` satisfies `halfOpenSuccesses < effHalfOpenSuccesses`, and `allowedCount + rejectedCount == events.length`.

## Acceptance tests

### Scenario: Trip, cooldown block, half-open re-trip, and recovery

```text
Given config = { failureThreshold: 2, openTimeoutMs: 50, halfOpenSuccesses: 3 }
When  evaluating:
      1. { kind: "probe", timestampMs: 10 }
      2. { kind: "failure", timestampMs: 20 }
      3. { kind: "failure", timestampMs: 35 }
      4. { kind: "probe", timestampMs: 84 }
      5. { kind: "success", timestampMs: 84 }
      6. { kind: "probe", timestampMs: 85 }
      7. { kind: "success", timestampMs: 90 }
      8. { kind: "failure", timestampMs: 97 }
      9. { kind: "probe", timestampMs: 147 }
      10. { kind: "success", timestampMs: 150 }
      11. { kind: "success", timestampMs: 160 }
      12. { kind: "success", timestampMs: 170 }
Then  step 3 trips to "open" at 35
And   steps 4 and 5 at 84 are rejected (84 < 35 + 50)
And   step 6 enters "halfOpen" and step 8 re-trips to "open" at 97
And   steps 10 to 12 recover to "closed"
And   allowedCount = 10, rejectedCount = 2, tripCount = 2, recoveryCount = 1
```

### Scenario: Zero thresholds and backward timestamp

```text
Given config = { failureThreshold: 0, openTimeoutMs: 25, halfOpenSuccesses: 0 }
When  evaluating failure at 100, probe at 60, success at 125
Then  failure at 100 trips immediately to "open"
And   skewed probe at 60 sees effectiveTimeMs = 100 and allowed = false
And   success at 125 enters "halfOpen" and closes immediately (recoveryCount = 1)
```
