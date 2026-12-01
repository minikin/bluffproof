# Spec 24: Multi-Value Register CRDT

**Status:** Draft
**Target Languages:** Lean 4, Rust, TypeScript, Python
**Wire Contract:** NDJSON over UTF-8 with JSON safe integers (`0 .. 9007199254740991`)

## Context

A Multi-Value Register (MV-Register) CRDT resolves concurrent updates without discarding conflicting writes by retaining all mutually concurrent `(value, versionClock)` siblings. When one replica writes after observing prior siblings, its new version clock dominates those siblings and replaces them, while concurrent branches merged from peers survive together until a later write or dominating clock supersedes them.

## Wire Contract

All numeric fields are unsigned safe integers in `0 .. 9007199254740991` (`2^53 - 1`), and all JSON object keys use `camelCase`. Replica vector clocks are bounded at `MAX_REPLICAS = 32` coordinates:

- `Sibling`: `{ "value": uint, "versionClock": uint[] }`
- `RegisterOpKind`: `"write" | "merge"`
- `RegisterOp`: `{ "kind": RegisterOpKind, "replica": uint, "value": uint, "peer": Sibling[] }`
- `StepOutcome`: `"applied" | "rejected"`
- `RegisterStep`: `{ "kind": RegisterOpKind, "outcome": StepOutcome, "siblings": Sibling[], "values": uint[], "siblingCount": uint }`
- `SpecInput`: `{ "nodeCount": uint, "initial": Sibling[], "operations": RegisterOp[] }`
- `SpecOutput`: `{ "effectiveNodeCount": uint, "finalSiblings": Sibling[], "finalValues": uint[], "steps": RegisterStep[], "appliedCount": uint, "rejectedCount": uint }`

## Rules

- **Rule 1 (Replica count clamping and clock normalization):** `effectiveNodeCount = min(32, input.nodeCount)`. Every `versionClock` in `initial` and in `op.peer` is normalized to length `effectiveNodeCount` by truncating extra trailing entries or padding missing entries on the right with `0`.
- **Rule 2 (Causal dominance and antichain pruning):** For two normalized clocks `a` and `b`, `a <= b` holds when `a[i] <= b[i]` for every index `i`, and `b` strictly dominates `a` (`a < b`) when `a <= b` and `!(b <= a)`. Pruning a sibling list removes every sibling whose normalized `versionClock` is strictly dominated by any sibling in the combined pool, deduplicates identical `(value, versionClock)` pairs, and sorts survivors lexicographically by `(value, versionClock)`.
- **Rule 3 (Initial state normalization):** Initialization normalizes all clocks in `input.initial` to length `effectiveNodeCount` and prunes strictly dominated siblings.
- **Rule 4 (Local write superseding all active siblings):** On `"write"`, if `op.replica >= effectiveNodeCount`, leave state unchanged and emit `outcome = "rejected"`. Otherwise compute `baseClock` as the element-wise maximum of `versionClock` across all active siblings (or `[0, ..., 0]` of length `effectiveNodeCount` when empty). If `baseClock[op.replica] >= 9007199254740991`, leave state unchanged and emit `outcome = "rejected"`. Otherwise set `nextClock = baseClock` with `nextClock[op.replica] = baseClock[op.replica] + 1`, replace active siblings with `[{ value: op.value, versionClock: nextClock }]`, and emit `outcome = "applied"`.
- **Rule 5 (Conflict-preserving peer merge):** On `"merge"`, normalize all entries in `op.peer` to `effectiveNodeCount`, append them to active siblings, and prune strictly dominated siblings. Mutually concurrent siblings are preserved, and `merge` is commutative, associative, and idempotent.
- **Rule 6 (Value projection and trace accounting):** `values` on each step and `finalValues` on `SpecOutput` list distinct `value` entries from the active siblings in ascending order, and `siblingCount` equals `siblings.length`. For every input, `steps.length == operations.length` and `appliedCount + rejectedCount == operations.length`.

## Acceptance Scenarios

### Scenario 1: Concurrent writes survive merge and are superseded by a causal write

- **Given** `nodeCount = 2`, `initial = []`, and `operations`:
  1. `{ kind: "write", replica: 0, value: 10, peer: [] }`
  2. `{ kind: "merge", replica: 0, value: 0, peer: [{ value: 20, versionClock: [0, 1] }] }`
  3. `{ kind: "merge", replica: 0, value: 0, peer: [{ value: 5, versionClock: [1, 0] }, { value: 30, versionClock: [1, 1] }] }`
  4. `{ kind: "write", replica: 1, value: 40, peer: [] }`
  5. `{ kind: "write", replica: 2, value: 99, peer: [] }`
- **Then** step 1 sets `[{ value: 10, versionClock: [1, 0] }]`, step 2 preserves concurrent siblings `[10, 20]`, step 3 prunes dominated clocks `[1, 0]` and `[0, 1]` leaving `[{ value: 30, versionClock: [1, 1] }]`, step 4 writes `40` at clock `[1, 2]`, and step 5 rejects out-of-range replica `2`, yielding `finalValues = [40]`, `appliedCount = 4`, and `rejectedCount = 1`.

### Scenario 2: Ragged initial normalization and identical-clock value retention

- **Given** `nodeCount = 2`, `initial = [{ value: 25, versionClock: [1, 2, 99] }, { value: 15, versionClock: [1] }, { value: 15, versionClock: [1, 2] }]`, and `operations = []`
- **Then** clocks normalize to `[1, 2]`, `[1, 0]`, and `[1, 2]`, `[1, 0]` is pruned as strictly dominated, and both concurrent values `[15, 25]` at clock `[1, 2]` stay in `finalSiblings`.

### Scenario 3: Replica clock ceiling rejection

- **Given** `nodeCount = 1`, `initial = [{ value: 7, versionClock: [9007199254740991] }]`, and `operations = [{ kind: "write", replica: 0, value: 8, peer: [] }]`
- **Then** incrementing `baseClock[0]` would exceed `9007199254740991`, so the write emits `outcome = "rejected"` and retains `finalValues = [7]`.
