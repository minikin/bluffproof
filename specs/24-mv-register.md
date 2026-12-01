# Spec 24: Multi-Value Register CRDT

**Status:** Implemented
**Module:** `formal/Specs/MvRegister.lean`, `src/specs/mv_register.rs`, `ts/specs/mvRegister.ts`, `py/bluffproof_specs/specs/mv_register.py`.

## Context

A Multi-Value Register (MV-Register) retains all mutually incomparable `(value, versionClock)` siblings across concurrent branches instead of picking one arbitrarily. Causal writes advance one replica coordinate past the pointwise maximum of active siblings, pruning all dominated entries while preserving distinct concurrent values even when they share a clock.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys. Vector clocks cap at `MAX_REPLICAS = 32`.

- `Sibling`: `{ "value": uint, "versionClock": uint[] }`
- `RegisterOpKind`: `"write" | "merge"`
- `RegisterOp`: `{ "kind": RegisterOpKind, "replica": uint, "value": uint, "peer": Sibling[] }`
- `StepOutcome`: `"applied" | "rejected"`
- `RegisterStep`: `{ "kind": RegisterOpKind, "outcome": StepOutcome, "siblings": Sibling[], "values": uint[], "siblingCount": uint }`
- `SpecInput`: `{ "nodeCount": uint, "initial": Sibling[], "operations": RegisterOp[] }`
- `SpecOutput`: `{ "effectiveNodeCount": uint, "finalSiblings": Sibling[], "finalValues": uint[], "steps": RegisterStep[], "appliedCount": uint, "rejectedCount": uint }`

## Rules

- **Rule 1 (Replica cap and normalization):** `effectiveNodeCount = min(32, input.nodeCount)`. Every `versionClock` in `initial` and `op.peer` normalizes to length `effectiveNodeCount` by truncating trailing coordinates or right-padding with `0`.
- **Rule 2 (Dominance pruning):** For clocks `a` and `b`, `a <= b` holds when `a[i] <= b[i]` for every coordinate, and `a < b` when `a <= b && !(b <= a)`. Pruning drops any sibling whose clock is strictly dominated (`<`) by another sibling, deduplicates equal `(value, versionClock)` pairs, and sorts ascending by `(value, versionClock)`.
- **Rule 3 (Initialization):** Normalize all `initial` sibling clocks to `effectiveNodeCount` and prune per Rule 2.
- **Rule 4 (Write):** On `"write"`, if `op.replica >= effectiveNodeCount`, emit `"rejected"` keeping state unchanged. Otherwise take `baseClock` as the coordinate-wise max of active sibling clocks (`0` vector when empty). If `baseClock[op.replica] >= 9007199254740991`, emit `"rejected"`. Else copy `baseClock`, increment coordinate `op.replica` by `1`, replace active siblings with `[{ value: op.value, versionClock: nextClock }]`, and emit `"applied"`.
- **Rule 5 (Merge):** On `"merge"`, normalize `op.peer`, append to active siblings, and prune strictly dominated entries. `merge` is commutative, associative, and idempotent.
- **Rule 6 (Projection and counts):** `values` and `finalValues` extract ascending distinct `value` entries from active siblings, `siblingCount == siblings.length`, and `appliedCount + rejectedCount == operations.length`.

## Acceptance tests

### Scenario: Concurrent siblings retained on merge then superseded by causal write

```text
Given nodeCount = 2, initial = []
When  evaluating:
      1. { kind: "write", replica: 0, value: 10, peer: [] }
      2. { kind: "merge", replica: 0, value: 0, peer: [{ value: 20, versionClock: [0, 1] }] }
      3. { kind: "merge", replica: 0, value: 0, peer: [{ value: 5, versionClock: [1, 0] }, { value: 30, versionClock: [1, 1] }] }
      4. { kind: "write", replica: 1, value: 40, peer: [] }
      5. { kind: "write", replica: 2, value: 99, peer: [] }
Then  step 1 sets [(10, [1, 0])]
And   step 2 retains concurrent values [10, 20]
And   step 3 prunes [1, 0] and [0, 1], leaving [(30, [1, 1])]
And   step 4 writes 40 at [1, 2], step 5 rejects out-of-range replica 2
And   finalValues = [40], appliedCount = 4, rejectedCount = 1
```

### Scenario: Ragged clock normalization and equal-clock siblings

```text
Given nodeCount = 2, initial = [{ value: 25, versionClock: [1, 2, 99] }, { value: 15, versionClock: [1] }, { value: 15, versionClock: [1, 2] }], operations = []
Then  clocks normalize to [1, 2], [1, 0], [1, 2]
And   [1, 0] is pruned and finalValues = [15, 25] stay at [1, 2]
```

### Scenario: Clock coordinate ceiling rejection

```text
Given nodeCount = 1, initial = [{ value: 7, versionClock: [9007199254740991] }]
When  evaluating [{ kind: "write", replica: 0, value: 8, peer: [] }]
Then  outcome = "rejected", finalValues = [7]
```
