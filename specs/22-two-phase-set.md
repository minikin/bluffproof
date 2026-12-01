# Spec 22: Two-Phase Set CRDT

**Status:** Draft
**Target Languages:** Rust, TypeScript, Python
**Wire Contract:** NDJSON over UTF-8 with JSON safe integers (`0 .. 9007199254740991`)

## Context

A Two-Phase Set (2P-Set) CRDT tracks unsigned element IDs using two grow-only sets, `addSet` for insertions and `removeSet` for permanent tombstones. Once an element enters `removeSet`, local reads treat it as absent forever, and merges combine both sets by set union so tombstones propagate monotonically across replicas.

## Wire Contract

All numeric IDs and counts are unsigned integers in `0 .. 9007199254740991` (`2^53 - 1`). Every serialized set array (`addSet`, `removeSet`, and `elements`) is normalized to strictly ascending unique elements. Field names use `camelCase` in JSON:

- `SetOpKind`: `"add" | "remove" | "lookup" | "merge"`
- `TwoPhaseState`: `{ "addSet": uint[], "removeSet": uint[] }`
- `SetOp`: `{ "op": SetOpKind, "element": uint, "peer": TwoPhaseState }`
- `SetStep`: `{ "op": SetOpKind, "element": uint, "present": bool, "activeCount": uint, "state": TwoPhaseState }`
- `SpecInput`: `{ "initial": TwoPhaseState, "operations": SetOp[] }`
- `SpecOutput`: `{ "finalState": TwoPhaseState, "elements": uint[], "size": uint, "steps": SetStep[], "addCount": uint, "removeCount": uint, "lookupTrueCount": uint, "lookupFalseCount": uint, "mergeCount": uint }`

## Rules

- **Rule 1 (Canonical set normalization):** Input arrays in `initial` and `peer` may arrive unsorted or contain duplicates. Normalization sorts elements ascending and removes duplicates.
- **Rule 2 (Membership and visible elements):** `lookup(state, e)` is `true` if and only if `e` belongs to `state.addSet` and does not belong to `state.removeSet`. `elements(state)` filters `state.addSet` to keep elements absent from `state.removeSet`, preserving ascending order.
- **Rule 3 (Add, remove, and lookup transitions):** On `"add"`, `op.element` is inserted into `addSet`. On `"remove"`, `op.element` is inserted into `removeSet`. On `"lookup"`, state stays unchanged. Each step sets `present = lookup(nextState, op.element)` and `activeCount = elements(nextState).length`.
- **Rule 4 (Peer state merge semilattice):** On `"merge"`, `nextState` sets `addSet = union(state.addSet, op.peer.addSet)` and `removeSet = union(state.removeSet, op.peer.removeSet)` in sorted unique order. `merge` is commutative, associative, and idempotent on normalized states.
- **Rule 5 (Permanent tombstones):** If `e` belongs to `state.removeSet` or `op.peer.removeSet`, then `lookup` for `e` is `false`. Every subsequent operation keeps `e` in `removeSet` and keeps `lookup` equal to `false`.
- **Rule 6 (Trace accounting and bounds):** `steps.length == operations.length`, `size == elements.length`, and `addCount + removeCount + lookupTrueCount + lookupFalseCount + mergeCount == operations.length`, where `lookupTrueCount` and `lookupFalseCount` count `"lookup"` operations by `present`.

## Acceptance Scenarios

### Scenario 1: Initial normalization and active element filtering

- **Given** `initial = { addSet: [5, 2, 5, 1], removeSet: [2, 9] }` and `operations = []`
- **Then** `finalState` normalizes to `{ addSet: [1, 2, 5], removeSet: [2, 9] }`, `elements = [1, 5]`, and `size = 2`.

### Scenario 2: Tombstone blocks re-addition and survives merge

- **Given** `initial = { addSet: [10], removeSet: [] }` and `operations`:
  1. `{ op: "add", element: 20, peer: { addSet: [], removeSet: [] } }`
  2. `{ op: "lookup", element: 20, peer: { addSet: [], removeSet: [] } }`
  3. `{ op: "remove", element: 20, peer: { addSet: [], removeSet: [] } }`
  4. `{ op: "add", element: 20, peer: { addSet: [], removeSet: [] } }`
  5. `{ op: "lookup", element: 20, peer: { addSet: [], removeSet: [] } }`
  6. `{ op: "merge", element: 20, peer: { addSet: [20, 30], removeSet: [10] } }`
  7. `{ op: "lookup", element: 30, peer: { addSet: [], removeSet: [] } }`
- **Then** steps 1 and 2 report `present = true`, steps 3 through 6 report `present = false` with `20` and `10` tombstoned, step 7 reports `present = true`, and final `elements = [30]`, `size = 1`, `addCount = 2`, `removeCount = 1`, `lookupTrueCount = 2`, `lookupFalseCount = 1`, and `mergeCount = 1`.

### Scenario 3: Pre-tombstone before add and boundary IDs

- **Given** `initial = { addSet: [9007199254740991, 0], removeSet: [] }` and `operations`:
  1. `{ op: "lookup", element: 9007199254740991, peer: { addSet: [], removeSet: [] } }`
  2. `{ op: "merge", element: 9007199254740991, peer: { addSet: [1], removeSet: [9007199254740991] } }`
  3. `{ op: "lookup", element: 9007199254740991, peer: { addSet: [], removeSet: [] } }`
- **Then** step 1 returns `present = true`, step 2 tombstones `9007199254740991`, step 3 returns `present = false`, and final `elements = [0, 1]` with `size = 2`.
