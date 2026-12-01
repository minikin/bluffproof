# Spec 05: Circuit Breaker State Machine

**Status:** Draft.
**Target Languages:** Rust, TypeScript, and Python.
**Wire Contract:** NDJSON over UTF-8 with JSON safe integers (`0 .. 9007199254740991`).

## Context

Service clients use a three-state circuit breaker (`closed`, `open`, `halfOpen`) to stop cascading failures, hold traffic during cooldown windows, and recover gradually after downstream health returns. Each implementation in Rust, TypeScript, and Python must match one verified transition model across clock skew, zero thresholds, and safe-integer timestamps.

## Wire Contract

All wire numbers are unsigned JSON integers in `0 .. 9007199254740991` (`2^53 - 1`), and all object keys use `camelCase`. Cooldown comparisons (`openedAtMs + openTimeoutMs <= effectiveTimeMs`) must avoid 53-bit precision loss or overflow by subtracting after `openedAtMs <= effectiveTimeMs` or widening to `Nat`, `u128`, `BigInt`, or `int`.

- `EventKind`: `"probe" | "success" | "failure"`
- `BreakerState`: `"closed" | "open" | "halfOpen"`
- `Config`: `{ "failureThreshold": uint, "openTimeoutMs": uint, "halfOpenSuccesses": uint }`
- `BreakerEvent`: `{ "kind": EventKind, "timestampMs": uint }`
- `SpecInput`: `{ "config": Config, "events": BreakerEvent[] }`
- `Decision`: `{ "kind": EventKind, "effectiveTimeMs": uint, "allowed": bool, "stateAfter": BreakerState, "consecutiveFailures": uint, "halfOpenSuccesses": uint }`
- `BreakerSnapshot`: `{ "state": BreakerState, "consecutiveFailures": uint, "halfOpenSuccesses": uint, "openedAtMs": uint, "lastTimestampMs": uint }`
- `SpecOutput`: `{ "finalState": BreakerSnapshot, "decisions": Decision[], "allowedCount": uint, "rejectedCount": uint, "tripCount": uint, "recoveryCount": uint }`

## Rules

- **Rule 1 (Initial state and effective thresholds):** `initState` begins in `"closed"` with zero counters, `openedAtMs = 0`, and `lastTimestampMs = 0`. Effective thresholds normalize zero inputs via `effFailureThreshold = max(1, config.failureThreshold)` and `effHalfOpenSuccesses = max(1, config.halfOpenSuccesses)`.
- **Rule 2 (Monotonic clock):** Every event computes `effectiveTimeMs = max(state.lastTimestampMs, event.timestampMs)` so backward timestamps never move `lastTimestampMs` or `openedAtMs` into the past.
- **Rule 3 (Cooldown transition from open to halfOpen):** Before evaluating any event, if `state == "open"` and `openedAtMs + config.openTimeoutMs <= effectiveTimeMs`, the breaker moves to `"halfOpen"`. This resets `consecutiveFailures`, `halfOpenSuccesses`, and `openedAtMs` to `0`.
- **Rule 4 (Open rejection before cooldown):** If `state == "open"` after the cooldown check, every incoming event is rejected with `allowed = false`. The breaker leaves `state`, counters, and `openedAtMs` unchanged.
- **Rule 5 (Closed state transitions and tripping):** In `"closed"`, `"probe"` is allowed with no counter change, and `"success"` resets `consecutiveFailures` to `0`. A `"failure"` increments `consecutiveFailures` and trips to `"open"` at `effFailureThreshold`, setting `openedAtMs = effectiveTimeMs`, zeroing counters, and incrementing `tripCount`.
- **Rule 6 (Half-open recovery and re-trip):** In `"halfOpen"`, `"probe"` is allowed without changing counters, and `"failure"` re-trips immediately to `"open"` with `openedAtMs = effectiveTimeMs` and increments `tripCount`. A `"success"` increments `halfOpenSuccesses` and recovers to `"closed"` at `effHalfOpenSuccesses`, zeroing counters and incrementing `recoveryCount`.
- **Rule 7 (Trace and count invariants):** `decisions` preserves input event order with `allowedCount + rejectedCount == events.length`. Whenever the breaker ends in `"closed"`, `consecutiveFailures < effFailureThreshold`, and whenever it ends in `"halfOpen"`, `halfOpenSuccesses < effHalfOpenSuccesses`.

## Acceptance Scenarios

### Scenario 1: Trip, cooldown rejection, half-open re-trip, and recovery

- **Given** `config = { failureThreshold: 2, openTimeoutMs: 50, halfOpenSuccesses: 3 }`.
- **When** evaluating:
  1. `{ kind: "probe", timestampMs: 10 }`
  2. `{ kind: "failure", timestampMs: 20 }`
  3. `{ kind: "failure", timestampMs: 35 }`
  4. `{ kind: "probe", timestampMs: 84 }`
  5. `{ kind: "success", timestampMs: 84 }`
  6. `{ kind: "probe", timestampMs: 85 }`
  7. `{ kind: "success", timestampMs: 90 }`
  8. `{ kind: "failure", timestampMs: 97 }`
  9. `{ kind: "probe", timestampMs: 147 }`
  10. `{ kind: "success", timestampMs: 150 }`
  11. `{ kind: "success", timestampMs: 160 }`
  12. `{ kind: "success", timestampMs: 170 }`
- **Then**:
  - The second failure at `35` trips to `"open"` and events at `84` are rejected.
  - The `"probe"` at `85` enters `"halfOpen"`, and the failure at `97` re-trips to `"open"`.
  - Three successes from `150` to `170` recover to `"closed"`.
  - Final counts are `allowedCount = 10`, `rejectedCount = 2`, `tripCount = 2`, and `recoveryCount = 1`.

### Scenario 2: Zero thresholds and clock skew

- **Given** `config = { failureThreshold: 0, openTimeoutMs: 25, halfOpenSuccesses: 0 }`.
- **When** evaluating `failure` at `100`, `probe` at `60`, and `success` at `125`.
- **Then**:
  - The first failure trips immediately, and the skewed `probe` at `60` evaluates at `effectiveTimeMs = 100` with `allowed = false`.
  - The `success` at `125` enters `"halfOpen"` and immediately recovers to `"closed"`.
