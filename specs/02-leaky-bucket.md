# Spec 02: ITU-T I.371 Leaky Bucket Queue Meter

**Status:** Implemented
**Module:** `formal/Specs/LeakyBucket.lean`, `src/specs/leaky_bucket.rs`, `ts/specs/leakyBucket.ts`, `py/bluffproof_specs/specs/leaky_bucket.py`.

## Context

Traffic policers meter incoming work against a fixed-capacity queue draining at a constant rate per millisecond, following ITU-T I.371. Implementations need saturating drain at zero, monotonic timestamps on backward arrivals, and exact wide multiplication before subtraction so skewed clocks or huge time deltas cannot wrap or overflow.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys. `elapsed * leakPerMs` must use `Nat`, `u128`, `BigInt`, or Python `int` before saturating subtraction.

- `Config`: `{ "capacity": uint, "leakPerMs": uint, "initialTimeMs": uint }`
- `Op`: `{ "id": uint, "timestampMs": uint, "amount": uint }`
- `Outcome`: `"accepted" | "overflow"`
- `BucketState`: `{ "queue": uint, "lastLeakMs": uint }`
- `Decision`: `{ "id": uint, "outcome": Outcome, "queueAfter": uint, "effectiveTimeMs": uint }`
- `SpecInput`: `{ "config": Config, "ops": Op[] }`
- `SpecOutput`: `{ "finalState": BucketState, "decisions": Decision[], "acceptedCount": uint, "overflowCount": uint }`

## Rules

- **Rule 1 (Initial state):** `initState(config)` sets `queue = 0` and `lastLeakMs = config.initialTimeMs`.
- **Rule 2 (Clock monotonicity on drain):** When `op.timestampMs <= state.lastLeakMs`, zero work drains, `lastLeakMs` stays unchanged, and `effectiveTimeMs = state.lastLeakMs`.
- **Rule 3 (Saturating drain):** When `op.timestampMs > state.lastLeakMs`, `elapsed = op.timestampMs - state.lastLeakMs`, `drained = max(0, state.queue - elapsed * config.leakPerMs)` using saturating subtraction, and `effectiveTimeMs = op.timestampMs`.
- **Rule 4 (Admission):** If `drained + op.amount <= config.capacity`, return `Outcome.accepted` and set `queue = drained + op.amount`, `lastLeakMs = effectiveTimeMs`, and `queueAfter = drained + op.amount`.
- **Rule 5 (Overflow):** If `drained + op.amount > config.capacity`, return `Outcome.overflow` and set `queue = drained`, `lastLeakMs = effectiveTimeMs`, and `queueAfter = drained`.
- **Rule 6 (Queue bound and trace parity):** Every reachable state keeps `queue <= config.capacity`. `evaluate(input)` emits one `Decision` per input op in `id` order with `acceptedCount + overflowCount == ops.length`.

## Acceptance tests

### Scenario: Drain, admit, overflow, and backward timestamp

```text
Given config = { capacity: 10, leakPerMs: 3, initialTimeMs: 100 }
When  evaluating:
      1. { id: 1, timestampMs: 100, amount: 7 }
      2. { id: 2, timestampMs: 102, amount: 5 }
      3. { id: 3, timestampMs: 102, amount: 6 }
      4. { id: 4, timestampMs: 95, amount: 3 }
Then  op 1 emits "accepted", queueAfter = 7, effectiveTimeMs = 100
And   op 2 drains 6 to 1, accepts 5 -> "accepted", queueAfter = 6, effectiveTimeMs = 102
And   op 3 sees 6 + 6 > 10 -> "overflow", queueAfter = 6, effectiveTimeMs = 102
And   op 4 arrives at 95 <= 102, drains 0, accepts 3 -> queueAfter = 9, effectiveTimeMs = 102
And   acceptedCount = 3, overflowCount = 1, finalState = { queue: 9, lastLeakMs: 102 }
```

### Scenario: Zero capacity and wide drain product

```text
Given config = { capacity: 0, leakPerMs: 9007199254740991, initialTimeMs: 10 }
When  evaluating:
      1. { id: 1, timestampMs: 9007199254740991, amount: 0 }
      2. { id: 2, timestampMs: 9007199254740991, amount: 1 }
Then  op 1 emits "accepted" with queueAfter = 0
And   op 2 emits "overflow" with queueAfter = 0
And   acceptedCount = 1, overflowCount = 1
```

### Scenario: Saturating drain past zero

```text
Given config = { capacity: 15, leakPerMs: 4, initialTimeMs: 50 }
When  evaluating:
      1. { id: 10, timestampMs: 51, amount: 11 }
      2. { id: 11, timestampMs: 56, amount: 5 }
      3. { id: 12, timestampMs: 58, amount: 16 }
Then  op 10 sets queue = 11
And   op 11 drains 20 saturating to 0 and accepts 5 (queueAfter = 5)
And   op 12 drains 8 saturating to 0 and emits "overflow" on amount = 16 with queueAfter = 0
```
