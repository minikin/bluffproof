# Spec 14: Vector Clock

**Status:** Implemented
**Module:** `formal/Specs/VectorClock.lean`, `src/specs/vector_clock.rs`, `ts/specs/vectorClock.ts`, `py/bluffproof_specs/specs/vector_clock.py`.

## Context

Vector clocks capture partial causal order (`before`, `after`, `equal`, `concurrent`) across nodes by maintaining one logical counter vector per node. Ragged initial matrices normalize to square shape before simulating ticks, pointwise merges, and comparisons.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys.

- `OpKind`: `"tick" | "merge" | "compare"`
- `CausalOrder`: `"before" | "after" | "equal" | "concurrent"`
- `Operation`: `{ "kind": OpKind, "nodeA": uint, "nodeB": uint }`
- `SpecInput`: `{ "initialClocks": uint[][], "operations": Operation[] }`
- `StepResult`: `{ "kind": OpKind, "nodeA": uint, "nodeB": uint, "applied": bool, "order": CausalOrder | null, "clock": uint[] }`
- `SpecOutput`: `{ "nodeCount": uint, "finalClocks": uint[][], "steps": StepResult[], "appliedCount": uint, "beforeCount": uint, "afterCount": uint, "equalCount": uint, "concurrentCount": uint }`

## Rules

- **Rule 1 (Matrix normalization):** `nodeCount = initialClocks.length`. Each row in `initialClocks` truncates extra trailing items or right-pads with `0` to length `nodeCount`.
- **Rule 2 (Tick):** When `nodeA < nodeCount`, increment `clocks[nodeA][nodeA]` by `1` saturating at `9007199254740991`. That emits `applied = true`, `order = null`, and the updated row in `clock`. If `nodeA >= nodeCount`, state stays fixed with `applied = false`, `order = null`, and `clock = []`.
- **Rule 3 (Merge):** When `nodeA < nodeCount` and `nodeB < nodeCount`, set `clocks[nodeA][i] = max(clocks[nodeA][i], clocks[nodeB][i])` for all `i < nodeCount`. That emits `applied = true`, `order = null`, and `clock = clocks[nodeA]`. Out-of-bounds indices emit `applied = false`, `order = null`, and `clock = []`.
- **Rule 4 (Compare):** When `nodeA < nodeCount` and `nodeB < nodeCount`, leave state unchanged and compare `a = clocks[nodeA]` against `b = clocks[nodeB]`. Let `aLeB` hold iff `a[i] <= b[i]` for all `i`, and `bLeA` hold iff `b[i] <= a[i]` for all `i`. Emit `"equal"` for `aLeB && bLeA`, `"before"` for `aLeB && !bLeA`, `"after"` for `!aLeB && bLeA`, and `"concurrent"` otherwise, with `applied = true` and `clock = a`.
- **Rule 5 (Semilattice and counts):** Pointwise `merge` is commutative, associative, and idempotent. `compare(a, a)` is `"equal"`. `steps.length == operations.length`, `finalClocks` stays `nodeCount` by `nodeCount`, and `beforeCount + afterCount + equalCount + concurrentCount <= appliedCount <= operations.length`.

## Acceptance tests

### Scenario: Concurrent branches merge into a causal descendant

```text
Given initialClocks = [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
When  running tick(0), tick(1), compare(0, 1), merge(2, 0), compare(2, 0),
      compare(2, 2), merge(2, 1), tick(2), compare(0, 2), compare(1, 2),
      tick(2), compare(0, 2)
Then  compare(0, 1) emits "concurrent"
And   compare(2, 0) and compare(2, 2) emit "equal"
And   node 2 reaches [1, 1, 1] then [1, 1, 2]
And   compare(0, 2) and compare(1, 2) emit "before"
And   appliedCount = 12, beforeCount = 3, afterCount = 0, equalCount = 2, concurrentCount = 1
```

### Scenario: Ragged normalization, bounds check, and saturation

```text
Given initialClocks = [[9007199254740991, 2, 99], [1]]
When  running tick(0), tick(5), merge(1, 0), tick(1), compare(1, 0)
Then  nodeCount = 2 normalizes rows to [[9007199254740991, 2], [1, 0]]
And   tick(0) saturates index 0 at 9007199254740991
And   tick(5) returns applied = false
And   merge(1, 0) sets node 1 to [9007199254740991, 2], tick(1) yields [9007199254740991, 3]
And   compare(1, 0) emits "after"
And   appliedCount = 4, beforeCount = 0, afterCount = 1, equalCount = 0, concurrentCount = 0
```
