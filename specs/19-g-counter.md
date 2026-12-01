# Spec 19: State-Based Grow-Only Counter CRDT

**Status:** Implemented
**Module:** `formal/Specs/GCounter.lean`, `src/specs/g_counter.rs`, `ts/specs/gCounter.ts`, `py/bluffproof_specs/specs/g_counter.py`.

## Context

Grow-Only Counters (G-Counters) store one slot per replica in an unsigned count vector. Replicas increment only their own index and merge remote vectors by pointwise `max` (zero-padding shorter vectors) so vector totals stay commutative, associative, and idempotent.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys. Element additions and vector sums widen to `Nat`, `u128`, `BigInt`, or Python `int` before clamping to `9007199254740991`.

- `CounterOpKind`: `"increment" | "merge"`
- `CounterOp`: `{ "op": CounterOpKind, "replica": uint, "delta": uint, "peer": uint[] }`
- `StepOutcome`: `"applied" | "rejected"`
- `CounterStep`: `{ "op": CounterOpKind, "outcome": StepOutcome, "state": uint[], "value": uint }`
- `SpecInput`: `{ "initial": uint[], "operations": CounterOp[] }`
- `SpecOutput`: `{ "finalState": uint[], "finalValue": uint, "steps": CounterStep[], "appliedCount": uint, "rejectedCount": uint }`

## Rules

- **Rule 1 (Pointwise merge):** `merge(a, b)` takes `max(a[i], b[i])` across every index, treating missing entries past a shorter vector's end as `0`. `merge` is commutative, associative, and idempotent.
- **Rule 2 (Counter sum):** `rawValue(s)` sums all entries of `s`, and `value(s)` clamps to `min(9007199254740991, rawValue(s))`.
- **Rule 3 (Increment):** When `op == "increment"` and `op.replica < state.length`, slot `op.replica` updates to `min(9007199254740991, state[op.replica] + op.delta)` with `outcome = "applied"`. Out-of-bounds replicas leave state unchanged with `outcome = "rejected"`.
- **Rule 4 (Peer merge):** When `op == "merge"`, state becomes `merge(state, op.peer)` with `outcome = "applied"`, growing to `peer.length` if `peer` is longer.
- **Rule 5 (Monotonicity and accounting):** Each step preserves element bounds (`<= 9007199254740991`), keeps `state[i] <= nextState[i]` and `value(state) <= value(nextState)`, emits post-step `state` and `value`, and keeps `appliedCount + rejectedCount == operations.length`.

## Acceptance tests

### Scenario: Increments, out-of-bounds rejection, and vector extension merge

```text
Given initial = [1, 0, 2]
When  evaluating:
      1. { op: "increment", replica: 1, delta: 4, peer: [] }
      2. { op: "increment", replica: 5, delta: 3, peer: [] }
      3. { op: "merge", replica: 0, delta: 0, peer: [0, 7, 1] }
      4. { op: "merge", replica: 0, delta: 0, peer: [3, 2, 2, 5] }
      5. { op: "increment", replica: 3, delta: 2, peer: [] }
Then  step 1 yields [1, 4, 2] (value = 7)
And   step 2 rejects replica 5 >= 3
And   step 3 yields [1, 7, 2] (value = 10), step 4 grows to [3, 7, 2, 5] (value = 17)
And   step 5 yields [3, 7, 2, 7] (value = 19), appliedCount = 4, rejectedCount = 1
```

### Scenario: Empty vector extended via merge and zero-delta increment

```text
Given initial = []
When  evaluating increment(0, 2), merge([4, 1]), increment(0, 0)
Then  step 1 emits "rejected"
And   step 2 extends state to [4, 1] (value = 5)
And   step 3 emits "applied" keeping [4, 1]
```

### Scenario: Saturation on slot and sum

```text
Given initial = [9007199254740990, 5]
When  evaluating increment(0, 10) then merge([1, 100])
Then  step 1 saturates entry 0 and value at 9007199254740991
And   step 2 reaches [9007199254740991, 100] with finalValue = 9007199254740991
```
