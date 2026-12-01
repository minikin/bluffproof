# Spec 36: Half-Open Interval Normalizer and Coalescer

**Status:** Implemented
**Module:** `formal/Specs/IntervalMerge.lean`, `src/specs/interval_merge.rs`, `ts/specs/intervalMerge.ts`, `py/bluffproof_specs/specs/interval_merge.py`.

## Context

Quota tables and schedulers normalize lists of half-open integer intervals `[start, stop)` into strictly disjoint sorted intervals. Filtering inverted or empty intervals (`stop <= start`) and merging touching or overlapping intervals preserves exact integer point membership and total covered length across languages.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys. Summing `stop - start` across disjoint intervals computes in `Nat`, `u128`, `BigInt`, or Python `int`.

- `Interval`: `{ "start": uint, "stop": uint }`
- `SpecInput`: `{ "intervals": Interval[] }`
- `SpecOutput`: `{ "merged": Interval[], "inputCount": uint, "keptCount": uint, "droppedCount": uint, "mergedCount": uint, "totalCovered": uint }`

## Rules

- **Rule 1 (Validity filtering):** An interval `[start, stop)` is valid iff `start < stop`. Intervals with `stop <= start` are discarded. `inputCount = intervals.length`, `keptCount` counts valid intervals, and `droppedCount` counts discarded ones (`keptCount + droppedCount == inputCount`).
- **Rule 2 (Lexicographic sort):** Sort valid intervals ascending by `(start, stop)`.
- **Rule 3 (Coalescing):** Scanning left to right, active interval `a` absorbs next interval `b` into `{ start: a.start, stop: max(a.stop, b.stop) }` whenever `b.start <= a.stop`. Otherwise `a` is emitted and `b` becomes active.
- **Rule 4 (Disjointness and idempotence):** Every interval in `merged` has `start < stop`, every adjacent pair `(a, b)` satisfies `a.stop < b.start`, and re-running `evaluate` on `{ intervals: merged }` returns `merged` unchanged.
- **Rule 5 (Point membership and coverage):** Any unsigned `p` lies in `[iv.start, iv.stop)` for some `iv` in `merged` iff it lies in some input interval. `mergedCount = merged.length`, `totalCovered` sums `iv.stop - iv.start` over `merged`, and `totalCovered` stays in `0 .. 9007199254740991`.

## Acceptance tests

### Scenario: Unsorted overlaps, touching edges, and discarded invalid intervals

```text
Given intervals = [{ start: 10, stop: 15 }, { start: 2, stop: 5 }, { start: 4, stop: 4 }, { start: 9, stop: 3 }, { start: 5, stop: 8 }, { start: 12, stop: 14 }]
Then  [4, 4) and [9, 3) are discarded
And   [2, 5) and [5, 8) merge to [2, 8), and [10, 15) absorbs [12, 14)
And   merged = [{ start: 2, stop: 8 }, { start: 10, stop: 15 }]
And   inputCount = 6, keptCount = 4, droppedCount = 2, mergedCount = 2, totalCovered = 11
```

### Scenario: All empty or inverted inputs

```text
Given intervals = [{ start: 0, stop: 0 }, { start: 7, stop: 7 }, { start: 12, stop: 5 }]
Then  merged = [], inputCount = 3, keptCount = 0, droppedCount = 3, mergedCount = 0, totalCovered = 0
```

### Scenario: Touching intervals spanning full safe-integer range

```text
Given intervals = [{ start: 9007199254740985, stop: 9007199254740991 }, { start: 0, stop: 9007199254740985 }]
Then  merged = [{ start: 0, stop: 9007199254740991 }]
And   keptCount = 2, droppedCount = 0, mergedCount = 1, totalCovered = 9007199254740991
```

### Scenario: Shared starts and distinct adjacent gaps

```text
Given intervals = [{ start: 3, stop: 7 }, { start: 3, stop: 5 }, { start: 8, stop: 9 }, { start: 1, stop: 2 }]
Then  merged = [{ start: 1, stop: 2 }, { start: 3, stop: 7 }, { start: 8, stop: 9 }]
And   inputCount = 4, keptCount = 4, droppedCount = 0, mergedCount = 3, totalCovered = 6
```
