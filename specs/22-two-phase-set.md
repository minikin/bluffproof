# Spec 22: Two-Phase Set CRDT

**Status:** Implemented
**Module:** `formal/Specs/TwoPhaseSet.lean`, `src/specs/two_phase_set.rs`, `ts/specs/twoPhaseSet.ts`, `py/bluffproof_specs/specs/two_phase_set.py`.

## Context

A Two-Phase Set (2P-Set) pairs a grow-only `addSet` with a grow-only tombstone `removeSet`. Elements in `removeSet` stay absent across re-adds and merges, and unordered or duplicate input arrays normalize to ascending unique element lists.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys. `addSet`, `removeSet`, and `elements` serialize sorted ascending without duplicates.

- `SetOpKind`: `"add" | "remove" | "lookup" | "merge"`
- `TwoPhaseState`: `{ "addSet": uint[], "removeSet": uint[] }`
- `SetOp`: `{ "op": SetOpKind, "element": uint, "peer": TwoPhaseState }`
- `SetStep`: `{ "op": SetOpKind, "element": uint, "present": bool, "activeCount": uint, "state": TwoPhaseState }`
- `SpecInput`: `{ "initial": TwoPhaseState, "operations": SetOp[] }`
- `SpecOutput`: `{ "finalState": TwoPhaseState, "elements": uint[], "size": uint, "steps": SetStep[], "addCount": uint, "removeCount": uint, "lookupTrueCount": uint, "lookupFalseCount": uint, "mergeCount": uint }`

## Rules

- **Rule 1 (Canonical sets):** `initial` and `peer` arrays sort ascending with duplicates stripped.
- **Rule 2 (Membership):** `lookup(state, e)` is `true` iff `e` is in `addSet` and not in `removeSet`. `elements(state)` filters `addSet` excluding `removeSet` in ascending order.
- **Rule 3 (Local ops):** `"add"` inserts `op.element` into `addSet`. `"remove"` inserts `op.element` into `removeSet`. `"lookup"` leaves state unchanged. Each step reports `present = lookup(nextState, op.element)` and `activeCount = elements(nextState).length`.
- **Rule 4 (Merge):** `"merge"` takes sorted unique unions `addSet = union(state.addSet, op.peer.addSet)` and `removeSet = union(state.removeSet, op.peer.removeSet)`, forming a commutative, associative, idempotent semilattice.
- **Rule 5 (Tombstone permanence and counts):** Any element entering `removeSet` remains absent (`lookup == false`) forever after. `steps.length == operations.length`, `size == elements.length`, and `addCount + removeCount + lookupTrueCount + lookupFalseCount + mergeCount == operations.length`.

## Acceptance tests

### Scenario: Input normalization and visible element difference

```text
Given initial = { addSet: [5, 2, 5, 1], removeSet: [2, 9] }, operations = []
Then  finalState = { addSet: [1, 2, 5], removeSet: [2, 9] }
And   elements = [1, 5], size = 2
```

### Scenario: Permanent tombstones block re-add and survive merge

```text
Given initial = { addSet: [10], removeSet: [] }
When  evaluating add(20), lookup(20), remove(20), add(20), lookup(20), merge({ addSet: [20, 30], removeSet: [10] }), lookup(30)
Then  steps 1 and 2 report present = true
And   steps 3 to 6 report present = false with 10 and 20 in removeSet
And   step 7 reports present = true
And   elements = [30], size = 1, addCount = 2, removeCount = 1, lookupTrueCount = 2, lookupFalseCount = 1, mergeCount = 1
```

### Scenario: Remote tombstone supersedes local safe-max element

```text
Given initial = { addSet: [9007199254740991, 0], removeSet: [] }
When  evaluating lookup(9007199254740991), merge({ addSet: [1], removeSet: [9007199254740991] }), lookup(9007199254740991)
Then  step 1 returns present = true, step 3 returns present = false
And   elements = [0, 1], size = 2
```
