# Spec 02: ITU-T I.371 Leaky Bucket Queue Meter

**Status:** Draft.
**Target Languages:** Lean 4, Rust, TypeScript, Python.
**Wire Format:** UTF-8 JSON with unsigned safe integers (`0 .. 9007199254740991`).

## Context

Traffic shapers and network policers meter incoming work against a fixed-capacity queue that drains at a constant rate per millisecond, following the continuous-state leaky bucket formulation in ITU-T I.371. Implementations across Lean 4, Rust, TypeScript, and Python must match one deterministic state machine across clock skew, zero capacity, and wide drain products.

## Wire Contract

All numeric wire values are canonical unsigned JSON integers in `0 .. 9007199254740991` (`2^53 - 1`). Negative integers, `-0`, decimals, exponents, booleans, strings, and unknown object keys are rejected. Intermediate products `elapsed * leakPerMs` must use arbitrary precision (`Nat`, `BigInt`, Python `int`) or `u128` before saturating subtraction.

JSON fields use `camelCase`:

- `Config`: `{ "capacity": uint, "leakPerMs": uint, "initialTimeMs": uint }`
- `Op`: `{ "id": uint, "timestampMs": uint, "amount": uint }`
- `Outcome`: `"accepted" | "overflow"`
- `BucketState`: `{ "queue": uint, "lastLeakMs": uint }`
- `Decision`: `{ "id": uint, "outcome": Outcome, "queueAfter": uint, "effectiveTimeMs": uint }`
- `SpecInput`: `{ "config": Config, "ops": Op[] }`
- `SpecOutput`: `{ "finalState": BucketState, "decisions": Decision[], "acceptedCount": uint, "overflowCount": uint }`

## Rules

- **Rule 1 (Initial state):** `initState(config)` sets `queue` to `0` and `lastLeakMs` to `config.initialTimeMs`.
- **Rule 2 (Clock monotonicity on drain):** When `op.timestampMs <= state.lastLeakMs`, zero work drains, `lastLeakMs` remains unchanged, and `effectiveTimeMs` equals `state.lastLeakMs`.
- **Rule 3 (Saturating drain):** When `op.timestampMs > state.lastLeakMs`, `elapsed = op.timestampMs - state.lastLeakMs`, `drained = max(0, state.queue - elapsed * config.leakPerMs)` using saturating subtraction at `0`, and `effectiveTimeMs` advances to `op.timestampMs`.
- **Rule 4 (Acceptance and capacity bound):** If `drained + op.amount <= config.capacity`, the operation returns `Outcome.accepted`, updates `queue` to `drained + op.amount` and `lastLeakMs` to `effectiveTimeMs`, and reports `queueAfter = drained + op.amount`.
- **Rule 5 (Overflow preservation):** If `drained + op.amount > config.capacity`, the operation returns `Outcome.overflow`, updates `queue` to `drained` and `lastLeakMs` to `effectiveTimeMs`, and reports `queueAfter = drained`.
- **Rule 6 (Queue invariant):** Starting from `initState(config)`, every reachable state satisfies `queue <= config.capacity`.
- **Rule 7 (Trace alignment and accounting):** `evaluate(input)` emits one `Decision` per input operation in exact `id` order, and `acceptedCount + overflowCount == ops.length`.

## Acceptance Scenarios

### Scenario 1: Drain, accept, overflow, and backward timestamp

- **Given** `config = { capacity: 10, leakPerMs: 3, initialTimeMs: 100 }`
- **When** evaluating:
  1. `{ id: 1, timestampMs: 100, amount: 7 }`
  2. `{ id: 2, timestampMs: 102, amount: 5 }`
  3. `{ id: 3, timestampMs: 102, amount: 6 }`
  4. `{ id: 4, timestampMs: 95, amount: 3 }`
- **Then**:
  - Operation `1` accepts `7` into an empty queue (`queueAfter = 7`, `effectiveTimeMs = 100`).
  - Operation `2` drains `2 * 3 = 6` to `1`, accepts `5`, and ends with `queueAfter = 6`, `effectiveTimeMs = 102`.
  - Operation `3` sees `6 + 6 = 12 > 10` and returns `"overflow"` with `queueAfter = 6`, `effectiveTimeMs = 102`.
  - Operation `4` arrives with skewed timestamp `95 <= 102`, drains `0`, accepts `3`, and ends with `queueAfter = 9`, `effectiveTimeMs = 102`.
  - Final output has `acceptedCount = 3`, `overflowCount = 1`, and `finalState = { queue: 9, lastLeakMs: 102 }`.

### Scenario 2: Zero capacity and wide drain product

- **Given** `config = { capacity: 0, leakPerMs: 9007199254740991, initialTimeMs: 10 }`
- **When** evaluating `[{ id: 1, timestampMs: 9007199254740991, amount: 0 }, { id: 2, timestampMs: 9007199254740991, amount: 1 }]`
- **Then** operation `1` returns `"accepted"` with `queueAfter = 0`, operation `2` returns `"overflow"` with `queueAfter = 0`, `acceptedCount = 1`, and `overflowCount = 1`.

### Scenario 3: Saturating drain past zero

- **Given** `config = { capacity: 15, leakPerMs: 4, initialTimeMs: 50 }`
- **When** evaluating `[{ id: 10, timestampMs: 51, amount: 11 }, { id: 11, timestampMs: 56, amount: 5 }, { id: 12, timestampMs: 58, amount: 16 }]`
- **Then** operation `10` sets `queue = 11`, operation `11` drains `5 * 4 = 20` saturating to `0` and accepts `5`, and operation `12` drains `2 * 4 = 8` saturating to `0` and overflows on `amount = 16` with `queueAfter = 0`.
