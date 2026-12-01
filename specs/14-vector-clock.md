# Spec 14: Vector Clock

- **Status:** Draft
- **Target Languages:** Lean 4, Rust, TypeScript, Python
- **Wire Contract:** Unsigned safe integers (`0 .. 9007199254740991`) and `camelCase` JSON keys

## Context

Distributed nodes track partial causal order without synchronized physical clocks by maintaining an array of logical counters indexed by node ID. All four implementations must agree on row normalization, bounded counter increments, pointwise merge, and four-way causal comparison.

## Wire Contract

All numeric wire values are unsigned integers in `0 .. 9007199254740991` (`2^53 - 1`). Keys use `camelCase`:

- `OpKind`: `"tick" | "merge" | "compare"`
- `CausalOrder`: `"before" | "after" | "equal" | "concurrent"`
- `Operation`: `{ "kind": OpKind, "nodeA": uint, "nodeB": uint }`
- `SpecInput`: `{ "initialClocks": uint[][], "operations": Operation[] }`
- `StepResult`: `{ "kind": OpKind, "nodeA": uint, "nodeB": uint, "applied": bool, "order": CausalOrder | null, "clock": uint[] }`
- `SpecOutput`: `{ "nodeCount": uint, "finalClocks": uint[][], "steps": StepResult[], "appliedCount": uint, "beforeCount": uint, "afterCount": uint, "equalCount": uint, "concurrentCount": uint }`

## Rules

- **Rule 1:** Set `nodeCount` to `initialClocks.length` and normalize every row in `initialClocks` to length `nodeCount` by truncating extra trailing entries or padding missing entries on the right with `0`.
- **Rule 2:** On `tick` with `nodeA < nodeCount`, increment entry `nodeA` of node `nodeA`'s clock by `1` when below `9007199254740991` (saturating at `9007199254740991`). Emit `applied = true` with `order = null` and the updated row in `clock`. If `nodeA >= nodeCount`, leave all clocks unchanged and emit `applied = false` with `order = null` and `clock = []`.
- **Rule 3:** On `merge` with `nodeA < nodeCount` and `nodeB < nodeCount`, replace node `nodeA`'s clock with `max(clocks[nodeA][i], clocks[nodeB][i])` across `0 <= i < nodeCount`. Emit `applied = true` with `order = null` and the merged row in `clock`. Out-of-bounds indices leave clocks unchanged with `applied = false` and `order = null` and `clock = []`.
- **Rule 4:** On `compare` with `nodeA < nodeCount` and `nodeB < nodeCount`, compare `clocks[nodeA]` (`a`) against `clocks[nodeB]` (`b`) without mutating state. Let `aLeB` hold when `a[i] <= b[i]` for every `i`, and `bLeA` hold when `b[i] <= a[i]` for every `i`. Return `"equal"` if `aLeB && bLeA`, `"before"` if `aLeB && !bLeA`, `"after"` if `!aLeB && bLeA`, and `"concurrent"` otherwise. Emit `applied = true`, `order` as that result, and `clock = a`. Out-of-bounds indices emit `applied = false`, `order = null`, and `clock = []`.
- **Rule 5:** Pointwise `merge` is commutative, associative, and idempotent, and `compare` is reflexive (`compare(a, a) == "equal"`).
- **Rule 6:** `steps.length == operations.length`, `finalClocks` has `nodeCount` rows each of length `nodeCount`, and `beforeCount + afterCount + equalCount + concurrentCount <= appliedCount <= operations.length`.

## Acceptance Scenarios

### Scenario 1: Concurrent branches merge into causal descendant

- **Given** `initialClocks = [[0, 0, 0], [0, 0, 0], [0, 0, 0]]`
- **When** running:
  1. `tick(nodeA=0)`
  2. `tick(nodeA=1)`
  3. `compare(nodeA=0, nodeB=1)`
  4. `merge(nodeA=2, nodeB=0)`
  5. `compare(nodeA=2, nodeB=0)`
  6. `compare(nodeA=2, nodeB=2)`
  7. `merge(nodeA=2, nodeB=1)`
  8. `tick(nodeA=2)`
  9. `compare(nodeA=0, nodeB=2)`
  10. `compare(nodeA=1, nodeB=2)`
  11. `tick(nodeA=2)`
  12. `compare(nodeA=0, nodeB=2)`
- **Then**:
  - Step 3 emits `"concurrent"` (`[1, 0, 0]` vs `[0, 1, 0]`).
  - Steps 5 and 6 emit `"equal"`.
  - Step 8 yields `[1, 1, 1]` at node `2`, and step 11 yields `[1, 1, 2]`.
  - Steps 9, 10, and 12 emit `"before"`.
  - `appliedCount = 12`, `beforeCount = 3`, `afterCount = 0`, `equalCount = 2`, `concurrentCount = 1`.

### Scenario 2: Ragged initialization, out-of-bounds operation, and safe-int saturation

- **Given** `initialClocks = [[9007199254740991, 2, 99], [1]]`
- **When** running `tick(nodeA=0)`, `tick(nodeA=5)`, `merge(nodeA=1, nodeB=0)`, `tick(nodeA=1)`, and `compare(nodeA=1, nodeB=0)`
- **Then**:
  - `nodeCount = 2` normalizes the rows to `[[9007199254740991, 2], [1, 0]]`.
  - `tick(0)` saturates index `0` at `9007199254740991`, `tick(5)` emits `applied = false`, `merge(1, 0)` sets node `1` to `[9007199254740991, 2]`, `tick(1)` advances node `1` to `[9007199254740991, 3]`, and `compare(1, 0)` emits `"after"`.
  - `appliedCount = 4`, `beforeCount = 0`, `afterCount = 1`, `equalCount = 0`, `concurrentCount = 0`.
