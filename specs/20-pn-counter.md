# Spec 20: State-Based Positive-Negative Counter CRDT

**Status:** Implemented
**Module:** `formal/Specs/PnCounter.lean`, `src/specs/pn_counter.rs`, `ts/specs/pnCounter.ts`, `py/bluffproof_specs/specs/pn_counter.py`.

## Context

Positive-Negative Counters (PN-Counters) represent signed totals using only unsigned wire values by keeping two grow-only vectors, `p` and `n`. Both vectors merge pointwise by `max`, and the logical difference is projected into `isNegative` and `magnitude`.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys. Element additions and sums compute in `Nat`, `u128`, `BigInt`, or Python `int` before clamping `posSum` and `negSum` to `9007199254740991`.

- `PnOpKind`: `"increment" | "decrement" | "merge"`
- `PnState`: `{ "p": uint[], "n": uint[] }`
- `PnOp`: `{ "op": PnOpKind, "replica": uint, "delta": uint, "peer": PnState }`
- `StepOutcome`: `"applied" | "rejected"`
- `PnStep`: `{ "op": PnOpKind, "outcome": StepOutcome, "state": PnState, "posSum": uint, "negSum": uint, "isNegative": bool, "magnitude": uint }`
- `SpecInput`: `{ "initial": PnState, "operations": PnOp[] }`
- `SpecOutput`: `{ "finalState": PnState, "posSum": uint, "negSum": uint, "isNegative": bool, "magnitude": uint, "steps": PnStep[], "appliedCount": uint, "rejectedCount": uint }`

## Rules

- **Rule 1 (Pointwise merge):** `mergeVec(a, b)` takes element-wise `max`, treating absent entries past a shorter vector's end as `0`. `mergeState(a, b)` applies `mergeVec` separately to `p` and `n`.
- **Rule 2 (Sums, sign, and magnitude):** `posSum = min(9007199254740991, sum(s.p))` and `negSum = min(9007199254740991, sum(s.n))`. `isNegative = (negSum > posSum)`, with `magnitude = negSum - posSum` when `isNegative` is true and `posSum - negSum` otherwise.
- **Rule 3 (Increment and decrement):** `"increment"` updates `state.p[op.replica]` to `min(9007199254740991, state.p[op.replica] + op.delta)` when `op.replica < state.p.length`. `"decrement"` updates `state.n[op.replica]` when `op.replica < state.n.length`. Out-of-bounds indices leave `state` unchanged and emit `"rejected"`.
- **Rule 4 (Merge):** `"merge"` sets `state = mergeState(state, op.peer)` with `outcome = "applied"`, growing `p` or `n` when the peer vector is longer.
- **Rule 5 (Monotonicity and accounting):** Each step preserves safe bounds, increases vector elements and clamped sums monotonically, mirrors post-step summary values in `PnStep`, and satisfies `appliedCount + rejectedCount == operations.length`.

## Acceptance tests

### Scenario: Increments, decrements, rejection, and merge

```text
Given initial = { p: [2, 0], n: [1, 0] }
When  evaluating:
      1. increment(replica = 1, delta = 5)
      2. decrement(replica = 0, delta = 9)
      3. decrement(replica = 4, delta = 3)
      4. merge(peer = { p: [1, 7, 2], n: [3, 1] })
      5. increment(replica = 2, delta = 4)
Then  step 1 gives posSum = 7, negSum = 1, isNegative = false, magnitude = 6
And   step 2 gives posSum = 7, negSum = 10, isNegative = true, magnitude = 3
And   step 3 rejects replica 4
And   step 4 merges to p = [2, 7, 2], n = [10, 1] (isNegative = false, magnitude = 0)
And   step 5 ends at posSum = 15, negSum = 11, isNegative = false, magnitude = 4, appliedCount = 4, rejectedCount = 1
```

### Scenario: Empty vectors grown via merge

```text
Given initial = { p: [], n: [] }
When  evaluating increment(0, 2), merge({ p: [1, 3], n: [5] }), decrement(0, 2)
Then  step 1 rejects replica 0
And   step 2 yields p = [1, 3], n = [5] (isNegative = true, magnitude = 1)
And   step 3 yields posSum = 4, negSum = 7, isNegative = true, magnitude = 3
```

### Scenario: Clamped positive sum near ceiling

```text
Given initial = { p: [9007199254740990, 4], n: [10] }
When  evaluating increment(0, 5), decrement(0, 2)
Then  step 1 clamps p[0] and posSum at 9007199254740991
And   step 2 ends with posSum = 9007199254740991, negSum = 12, isNegative = false, magnitude = 9007199254740979
```
