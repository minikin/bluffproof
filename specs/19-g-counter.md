# Spec 19: State-Based Grow-Only Counter CRDT

**Status:** Draft
**Target Languages:** Rust, TypeScript, Python
**Wire Contract:** NDJSON over UTF-8 with JSON safe integers (`0 .. 9007199254740991`)

## Context

State-based Grow-Only Counters (G-Counters) let distributed replicas accept local increments independently and converge via pairwise merges. Each replica maintains a vector of non-negative per-replica counts, merging remote states by pointwise maximum and computing the logical counter total as the vector sum. Every implementation must share identical vector padding, safe-integer clamping, and step accounting across languages.

## Wire Contract

All numeric fields and vector elements are unsigned integers in `0 .. 9007199254740991` (`2^53 - 1`). Implementations must compute vector element additions and vector sums in `u128` (Rust), `BigInt` (TypeScript), `int` (Python), or `Nat` (Lean) before clamping to `9007199254740991`. Field names use `camelCase` in JSON:

- `CounterOpKind`: `"increment" | "merge"`
- `CounterOp`: `{ "op": CounterOpKind, "replica": uint, "delta": uint, "peer": uint[] }`
- `StepOutcome`: `"applied" | "rejected"`
- `CounterStep`: `{ "op": CounterOpKind, "outcome": StepOutcome, "state": uint[], "value": uint }`
- `SpecInput`: `{ "initial": uint[], "operations": CounterOp[] }`
- `SpecOutput`: `{ "finalState": uint[], "finalValue": uint, "steps": CounterStep[], "appliedCount": uint, "rejectedCount": uint }`

## Rules

- **Rule 1 (Pointwise merge semilattice):** `merge(a, b)` combines two replica vectors element-wise using `max(a[i], b[i])`, treating missing positions in a shorter vector as `0`. For all vectors `a`, `b`, and `c`, `merge` satisfies `merge(a, a) == a`, `merge(a, b) == merge(b, a)`, and `merge(merge(a, b), c) == merge(a, merge(b, c))`.
- **Rule 2 (Counter sum and safe clamping):** `rawValue(s)` sums all entries of `s`, and wire `value(s)` clamps the total to `min(9007199254740991, rawValue(s))`.
- **Rule 3 (In-bounds replica increment):** On `"increment"`, if `op.replica < state.length`, entry `op.replica` becomes `min(9007199254740991, state[op.replica] + op.delta)` and `outcome = "applied"`. Otherwise `state` stays unchanged and `outcome = "rejected"`.
- **Rule 4 (Peer state merge):** On `"merge"`, `state` becomes `merge(state, op.peer)` and `outcome = "applied"`. Merging a longer `peer` vector extends `state` to `peer.length`.
- **Rule 5 (Pointwise and total monotonicity):** Whenever all entries in `state` and `op.peer` are within `0 .. 9007199254740991`, every step preserves that safe bound, preserves `state[i] <= nextState[i]` at every index `i`, and preserves `value(state) <= value(nextState)`.
- **Rule 6 (Step-state parity and accounting):** Each emitted `CounterStep` mirrors the post-step `state` and `value(state)`. For every input, `steps.length == operations.length` and `appliedCount + rejectedCount == operations.length`.

## Acceptance Scenarios

### Scenario 1: Local increments, out-of-range replica rejection, and peer merges

- **Given** `initial = [1, 0, 2]` and `operations`:
  1. `{ op: "increment", replica: 1, delta: 4, peer: [] }`
  2. `{ op: "increment", replica: 5, delta: 3, peer: [] }`
  3. `{ op: "merge", replica: 0, delta: 0, peer: [0, 7, 1] }`
  4. `{ op: "merge", replica: 0, delta: 0, peer: [3, 2, 2, 5] }`
  5. `{ op: "increment", replica: 3, delta: 2, peer: [] }`
- **Then** step 1 yields `[1, 4, 2]` (`value = 7`), step 2 rejects replica `5 >= 3`, step 3 merges to `[1, 7, 2]` (`value = 10`), step 4 extends and merges to `[3, 7, 2, 5]` (`value = 17`), and step 5 increments replica `3` to `[3, 7, 2, 7]` (`value = 19`). Final counts are `appliedCount = 4` and `rejectedCount = 1`.

### Scenario 2: Empty initial vector extended via merge and zero-delta increment

- **Given** `initial = []` and `operations`:
  1. `{ op: "increment", replica: 0, delta: 2, peer: [] }`
  2. `{ op: "merge", replica: 0, delta: 0, peer: [4, 1] }`
  3. `{ op: "increment", replica: 0, delta: 0, peer: [] }`
- **Then** step 1 rejects because `0 >= 0`, step 2 expands state to `[4, 1]` (`value = 5`), and step 3 applies zero-delta increment keeping `[4, 1]`.

### Scenario 3: Safe-integer saturation on increment and sum

- **Given** `initial = [9007199254740990, 5]` and `operations`:
  1. `{ op: "increment", replica: 0, delta: 10, peer: [] }`
  2. `{ op: "merge", replica: 0, delta: 0, peer: [1, 100] }`
- **Then** step 1 saturates entry `0` at `9007199254740991` and clamps `value` to `9007199254740991`, and step 2 merges to `[9007199254740991, 100]` with `finalValue = 9007199254740991`.
