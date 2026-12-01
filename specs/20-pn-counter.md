# Spec 20: State-Based Positive-Negative Counter CRDT

**Status:** Draft
**Target Languages:** Rust, TypeScript, Python
**Wire Contract:** NDJSON over UTF-8 with JSON safe integers (`0 .. 9007199254740991`)

## Context

State-based Positive-Negative Counters (PN-Counters) support both increments and decrements across independent replicas using unsigned integers on the wire. Each replica stores two grow-only arrays, `p` for positive counts and `n` for negative counts, merging remote states pointwise and reporting the logical signed difference through unsigned magnitude and a boolean sign flag.

## Wire Contract

All numeric fields and vector elements are unsigned integers in `0 .. 9007199254740991` (`2^53 - 1`). Implementations compute element additions and vector sums in `u128` (Rust), `BigInt` (TypeScript), `int` (Python), or `Nat` (Lean) before clamping sums to `9007199254740991`. Field names use `camelCase` in JSON:

- `PnOpKind`: `"increment" | "decrement" | "merge"`
- `PnState`: `{ "p": uint[], "n": uint[] }`
- `PnOp`: `{ "op": PnOpKind, "replica": uint, "delta": uint, "peer": PnState }`
- `StepOutcome`: `"applied" | "rejected"`
- `PnStep`: `{ "op": PnOpKind, "outcome": StepOutcome, "state": PnState, "posSum": uint, "negSum": uint, "isNegative": bool, "magnitude": uint }`
- `SpecInput`: `{ "initial": PnState, "operations": PnOp[] }`
- `SpecOutput`: `{ "finalState": PnState, "posSum": uint, "negSum": uint, "isNegative": bool, "magnitude": uint, "steps": PnStep[], "appliedCount": uint, "rejectedCount": uint }`

## Rules

- **Rule 1 (Pointwise merge semilattice):** `mergeVec(a, b)` combines two vectors element-wise with `max(a[i], b[i])`, treating missing positions in a shorter vector as `0`. `mergeState(a, b)` applies `mergeVec` independently to `p` and `n`, satisfying idempotence, commutativity, and associativity.
- **Rule 2 (Clamped sums, sign, and magnitude):** For any state `s`, `posSum = min(9007199254740991, sum(s.p))` and `negSum = min(9007199254740991, sum(s.n))`. `isNegative` is `true` if and only if `negSum > posSum`, and `magnitude = negSum - posSum` when `isNegative` is `true`, or `posSum - negSum` otherwise.
- **Rule 3 (In-bounds increment and decrement):** On `"increment"`, if `op.replica < state.p.length`, slot `state.p[op.replica]` becomes `min(9007199254740991, state.p[op.replica] + op.delta)` with `outcome = "applied"`. On `"decrement"`, if `op.replica < state.n.length`, slot `state.n[op.replica]` becomes `min(9007199254740991, state.n[op.replica] + op.delta)` with `outcome = "applied"`. Out-of-range replica indices leave `state` unchanged with `outcome = "rejected"`.
- **Rule 4 (Peer state merge):** On `"merge"`, `state` becomes `mergeState(state, op.peer)` with `outcome = "applied"`, extending `p` or `n` when the corresponding peer vector is longer.
- **Rule 5 (Component monotonicity and bounds):** Whenever input vectors stay within `0 .. 9007199254740991`, every step keeps all entries of `p` and `n` plus the summary fields within `0 .. 9007199254740991`. Each operation increases vector entries and clamped sums monotonically.
- **Rule 6 (Trace and output parity):** Each `PnStep` reflects the post-step state and summary fields (`posSum`, `negSum`, `isNegative`, `magnitude`). Across every trace, `steps.length == operations.length` and `appliedCount + rejectedCount == operations.length`.

## Acceptance Scenarios

### Scenario 1: Increments, decrements, out-of-range rejection, and merge

- **Given** `initial = { p: [2, 0], n: [1, 0] }` and `operations`:
  1. `{ op: "increment", replica: 1, delta: 5, peer: { p: [], n: [] } }`
  2. `{ op: "decrement", replica: 0, delta: 9, peer: { p: [], n: [] } }`
  3. `{ op: "decrement", replica: 4, delta: 3, peer: { p: [], n: [] } }`
  4. `{ op: "merge", replica: 0, delta: 0, peer: { p: [1, 7, 2], n: [3, 1] } }`
  5. `{ op: "increment", replica: 2, delta: 4, peer: { p: [], n: [] } }`
- **Then** step 1 gives `posSum = 7`, `negSum = 1`, `isNegative = false`, `magnitude = 6`, step 2 gives `posSum = 7`, `negSum = 10`, `isNegative = true`, `magnitude = 3`, step 3 rejects replica `4`, step 4 merges to `p = [2, 7, 2]` and `n = [10, 1]` with `isNegative = false` and `magnitude = 0`, and step 5 ends at `posSum = 15`, `negSum = 11`, `isNegative = false`, `magnitude = 4`, `appliedCount = 4`, and `rejectedCount = 1`.

### Scenario 2: Empty initial vectors extended by merge

- **Given** `initial = { p: [], n: [] }` and `operations`:
  1. `{ op: "increment", replica: 0, delta: 2, peer: { p: [], n: [] } }`
  2. `{ op: "merge", replica: 0, delta: 0, peer: { p: [1, 3], n: [5] } }`
  3. `{ op: "decrement", replica: 0, delta: 2, peer: { p: [], n: [] } }`
- **Then** step 1 rejects index `0`, step 2 expands to `p = [1, 3]` and `n = [5]` (`isNegative = true`, `magnitude = 1`), and step 3 yields `posSum = 4`, `negSum = 7`, `isNegative = true`, `magnitude = 3`.

### Scenario 3: Safe-integer saturation across positive sums

- **Given** `initial = { p: [9007199254740990, 4], n: [10] }` and `operations`:
  1. `{ op: "increment", replica: 0, delta: 5, peer: { p: [], n: [] } }`
  2. `{ op: "decrement", replica: 0, delta: 2, peer: { p: [], n: [] } }`
- **Then** step 1 clamps `p[0]` and `posSum` at `9007199254740991`, and step 2 finishes with `posSum = 9007199254740991`, `negSum = 12`, `isNegative = false`, and `magnitude = 9007199254740979`.
