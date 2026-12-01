# Spec 36: Half-Open Interval Normalizer and Coalescer

**Status:** Draft
**Target Languages:** Rust, TypeScript, Python
**Wire Contract:** NDJSON over UTF-8 with JSON safe integers (`0 .. 9007199254740991`)

## Context

Schedulers and quota tables normalize collections of half-open integer intervals `[start, stop)` into canonical sorted disjoint form. Discarding empty or inverted intervals and coalescing overlapping or touching ranges keeps membership checks and total coverage identical across Lean, Rust, TypeScript, and Python.

## Wire Contract

All numeric fields are unsigned integers in `0 .. 9007199254740991` (`2^53 - 1`). Implementations must use `u128` (Rust), `BigInt` (TypeScript), `int` (Python), or `Nat` (Lean) when summing covered lengths. Field names use `camelCase` in JSON:

- `Interval`: `{ "start": uint, "stop": uint }`
- `SpecInput`: `{ "intervals": Interval[] }`
- `SpecOutput`: `{ "merged": Interval[], "inputCount": uint, "keptCount": uint, "droppedCount": uint, "mergedCount": uint, "totalCovered": uint }`

## Rules

- **Rule 1 (Empty and inverted filtering):** An input interval `[start, stop)` is valid if and only if `start < stop`. Intervals with `stop <= start` are discarded. Output sets `inputCount = intervals.length`, `keptCount` to the count of valid input intervals, and `droppedCount` to the count of discarded intervals, satisfying `keptCount + droppedCount == inputCount`.
- **Rule 2 (Lexicographic sorting):** Valid intervals are sorted by ascending `start`, breaking ties by ascending `stop`.
- **Rule 3 (Overlap and adjacency coalescing):** Scanning the sorted valid intervals left to right, an active interval `[aStart, aStop)` merges with the next interval `[bStart, bStop)` into `[aStart, max(aStop, bStop))` whenever `bStart <= aStop`. Otherwise `[aStart, aStop)` is emitted and `[bStart, bStop)` becomes active.
- **Rule 4 (Strict disjointness and idempotence):** Every interval `[start, stop)` in `merged` satisfies `start < stop`, and every consecutive pair `a, b` in `merged` satisfies `a.stop < b.start`. Running `evaluate` on `{ intervals: merged }` produces the identical `merged` list.
- **Rule 5 (Point membership preservation):** For every unsigned integer `p`, `p` satisfies `iv.start <= p < iv.stop` for some `iv` in `merged` if and only if `p` satisfies that relation for some `iv` in `intervals`.
- **Rule 6 (Coverage and safe bounds):** Output sets `mergedCount = merged.length` and `totalCovered` to the sum of `iv.stop - iv.start` over `merged`. When all inputs lie in `0 .. 9007199254740991`, every output endpoint and `totalCovered` stay within `0 .. 9007199254740991`.

## Acceptance Scenarios

### Scenario 1: Unsorted overlaps, touching edges, and dropped invalid intervals

- **Given** `intervals = [{ start: 10, stop: 15 }, { start: 2, stop: 5 }, { start: 4, stop: 4 }, { start: 9, stop: 3 }, { start: 5, stop: 8 }, { start: 12, stop: 14 }]`.
- **Then** `[4, 4)` and `[9, 3)` are dropped, `[2, 5)` and `[5, 8)` coalesce to `[2, 8)`, and `[10, 15)` absorbs `[12, 14)`. Output yields `merged = [{ start: 2, stop: 8 }, { start: 10, stop: 15 }]`, `inputCount = 6`, `keptCount = 4`, `droppedCount = 2`, `mergedCount = 2`, and `totalCovered = 11`.

### Scenario 2: All empty or inverted inputs

- **Given** `intervals = [{ start: 0, stop: 0 }, { start: 7, stop: 7 }, { start: 12, stop: 5 }]`.
- **Then** output yields `merged = []`, `inputCount = 3`, `keptCount = 0`, `droppedCount = 3`, `mergedCount = 0`, and `totalCovered = 0`.

### Scenario 3: Full safe-integer span across touching endpoints

- **Given** `intervals = [{ start: 9007199254740985, stop: 9007199254740991 }, { start: 0, stop: 9007199254740985 }]`.
- **Then** sorting places `[0, 9007199254740985)` before `[9007199254740985, 9007199254740991)`, coalescing yields `merged = [{ start: 0, stop: 9007199254740991 }]`, `keptCount = 2`, `droppedCount = 0`, `mergedCount = 1`, and `totalCovered = 9007199254740991`.

### Scenario 4: Nested duplicate starts and separated point intervals

- **Given** `intervals = [{ start: 3, stop: 7 }, { start: 3, stop: 5 }, { start: 8, stop: 9 }, { start: 1, stop: 2 }]`.
- **Then** output yields `merged = [{ start: 1, stop: 2 }, { start: 3, stop: 7 }, { start: 8, stop: 9 }]`, `inputCount = 4`, `keptCount = 4`, `droppedCount = 0`, `mergedCount = 3`, and `totalCovered = 6`.
