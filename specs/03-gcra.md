# Spec 03: Generic Cell Rate Algorithm (GCRA)

**Status:** Draft
**Target Languages:** Lean 4, Rust, TypeScript, Python
**Wire Format:** UTF-8 JSON with unsigned safe integers (`0 .. 9007199254740991`)

## Context

GCRA schedules a Theoretical Arrival Time (`tat`) per flow to enforce an average rate (`emissionInterval`) while permitting bounded burstiness (`delayTolerance`). Implementations across Lean 4, Rust, TypeScript, and Python must evaluate the arrival condition and update `tat` in exact integer arithmetic so wide `cost * emissionInterval` products behave identically.

## Wire Contract

All numeric wire values are canonical unsigned JSON integers in `0 .. 9007199254740991` (`2^53 - 1`). Negative integers, `-0`, decimals, exponents, booleans, strings, and unknown object keys are rejected. Internal `tat` values can exceed `2^53 - 1` when `cost * emissionInterval` is large, so internal arithmetic uses `Nat`, `u128`, `BigInt`, or Python `int`, while wire outputs report `tatCapped = min(tat, 9007199254740991)` and `tatOverflowed = (tat > 9007199254740991)`.

JSON fields use `camelCase`:

- `Config`: `{ "emissionInterval": uint, "delayTolerance": uint }`
- `Request`: `{ "timestampMs": uint, "cost": uint }`
- `Outcome`: `"allowed" | "denied"`
- `WireState`: `{ "tatCapped": uint, "tatOverflowed": bool }`
- `Decision`: `{ "timestampMs": uint, "cost": uint, "outcome": Outcome, "tatCapped": uint, "tatOverflowed": bool }`
- `SpecInput`: `{ "config": Config, "requests": Request[] }`
- `SpecOutput`: `{ "finalState": WireState, "decisions": Decision[], "allowedCount": uint, "deniedCount": uint }`

## Rules

- **Rule 1 (Initial state):** `initState` sets internal `tat` to `0`.
- **Rule 2 (Arrival eligibility):** Given current internal `tat`, a request at `timestampMs` is allowed iff `timestampMs + config.delayTolerance >= max(timestampMs, tat)`.
- **Rule 3 (Allowed TAT advance):** When a request is allowed, internal `tat` updates to `max(timestampMs, tat) + request.cost * config.emissionInterval`, computed in exact arithmetic without clamping internal `tat`.
- **Rule 4 (Denied state preservation):** When `timestampMs + config.delayTolerance < max(timestampMs, tat)`, the request returns `Outcome.denied` and internal `tat` stays unchanged.
- **Rule 5 (Monotonic TAT):** Every transition satisfies `tat <= tat'` regardless of backward or out-of-order `timestampMs`.
- **Rule 6 (Bounded wire output):** Every `tatCapped` emitted in `Decision` or `finalState` equals `min(tat, 9007199254740991)` and satisfies `tatCapped <= 9007199254740991`, with `tatOverflowed = true` iff `tat > 9007199254740991`.
- **Rule 7 (Trace accounting):** `evaluate(input)` produces one `Decision` per input request in input order, and `allowedCount + deniedCount == requests.length`.

## Acceptance Scenarios

### Scenario 1: Burst tolerance, boundary admission, denial, and zero-cost pass

- **Given** `config = { emissionInterval: 7, delayTolerance: 11 }`
- **When** evaluating:
  1. `{ timestampMs: 100, cost: 3 }`
  2. `{ timestampMs: 110, cost: 1 }`
  3. `{ timestampMs: 116, cost: 1 }`
  4. `{ timestampMs: 117, cost: 0 }`
  5. `{ timestampMs: 140, cost: 2 }`
- **Then**:
  - Request 1 sees `max(100, 0) = 100 <= 111`, returns `"allowed"`, and advances `tat` to `100 + 21 = 121`.
  - Request 2 sees `110 + 11 = 121 >= 121`, returns `"allowed"`, and advances `tat` to `121 + 7 = 128`.
  - Request 3 sees `116 + 11 = 127 < 128`, returns `"denied"`, and leaves `tat = 128`.
  - Request 4 sees `117 + 11 = 128 >= 128`, returns `"allowed"`, and keeps `tat = 128` (`0 * 7 = 0`).
  - Request 5 sees `max(140, 128) = 140`, returns `"allowed"`, and sets `tat = 154`.
  - Final output has `allowedCount = 4`, `deniedCount = 1`, and `finalState = { tatCapped: 154, tatOverflowed: false }`.

### Scenario 2: Wide TAT overflow preserved internally across steps

- **Given** `config = { emissionInterval: 9007199254740991, delayTolerance: 5 }`
- **When** evaluating `[{ timestampMs: 10, cost: 2 }, { timestampMs: 9007199254740991, cost: 1 }]`
- **Then** request 1 is `"allowed"` with `tatCapped = 9007199254740991` and `tatOverflowed = true`, and request 2 sees exact internal `tat = 18014398509481992 > 9007199254740996` and returns `"denied"`.

### Scenario 3: Zero emission interval and out-of-order skew

- **Given** `config = { emissionInterval: 0, delayTolerance: 3 }`
- **When** evaluating `[{ timestampMs: 50, cost: 99 }, { timestampMs: 40, cost: 5 }]`
- **Then** request 1 advances `tat` to `50` (`"allowed"`), and request 2 sees `40 + 3 = 43 < 50` and returns `"denied"` with `tatCapped = 50`.
