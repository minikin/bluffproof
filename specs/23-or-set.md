# Spec 23: Add-Wins Observed-Remove Set CRDT

**Status:** Draft
**Target Languages:** Lean 4, Rust, TypeScript, Python
**Wire Contract:** NDJSON over UTF-8 with JSON safe integers (`0 .. 9007199254740991`)

## Context

An Add-Wins Observed-Remove Set (OR-Set) allows distributed replicas to insert and delete elements independently while converging to the same logical set under pairwise merges. Each insertion pairs an element with a globally fresh tag, and removal tombstones only the tags currently observed in local state. When one replica removes an element concurrently with another replica adding the same element under a new tag, merging retains the element.

## Wire Contract

All numeric fields are unsigned safe integers in `0 .. 9007199254740991` (`2^53 - 1`), and all JSON object keys use `camelCase`:

- `TagPair`: `{ "elem": uint, "tag": uint }`
- `OrSetOpKind`: `"add" | "remove" | "merge"`
- `OrSetOp`: `{ "kind": OrSetOpKind, "elem": uint, "peerLive": TagPair[], "peerTombstones": TagPair[] }`
- `OrSetState`: `{ "live": TagPair[], "tombstones": TagPair[] }`
- `StepOutcome`: `"applied" | "rejected"`
- `OrSetStep`: `{ "kind": OrSetOpKind, "outcome": StepOutcome, "elem": uint, "assignedTag": uint, "removedCount": uint, "elements": uint[], "liveCount": uint, "tombstoneCount": uint }`
- `SpecInput`: `{ "initial": OrSetState, "operations": OrSetOp[] }`
- `SpecOutput`: `{ "finalState": OrSetState, "finalElements": uint[], "steps": OrSetStep[], "appliedCount": uint, "rejectedCount": uint }`

## Rules

- **Rule 1 (Canonical pair order and initialization):** `TagPair` lists are ordered lexicographically by ascending `(elem, tag)` without duplicates. Initialization normalizes `tombstones` and strips any tombstoned pairs from `live` so `live` and `tombstones` remain disjoint.
- **Rule 2 (Fresh tag generation on add):** Let `maxTag` be the largest `tag` across `state.live` and `state.tombstones` (`0` if both lists are empty). On `"add"`, if `maxTag < 9007199254740991`, set `freshTag = maxTag + 1`, insert `{ elem: op.elem, tag: freshTag }` into `live`, and emit `outcome = "applied"` with `assignedTag = freshTag` and `removedCount = 0`. If `maxTag >= 9007199254740991`, leave `state` unchanged and emit `outcome = "rejected"` with `assignedTag = 0`.
- **Rule 3 (Observed-only removal):** On `"remove"`, collect all pairs in `state.live` whose `elem` equals `op.elem`. If that list is empty, leave `state` unchanged and emit `outcome = "rejected"` with `removedCount = 0`. Otherwise move all observed pairs from `live` into `tombstones` (keeping canonical order) and emit `outcome = "applied"` with `removedCount` equal to the number of moved pairs and `assignedTag = 0`.
- **Rule 4 (Tombstone-subtracting merge semilattice):** On `"merge"`, form `nextTombstones = union(state.tombstones, op.peerTombstones)` and `nextLive = diff(union(state.live, op.peerLive), nextTombstones)`, emitting `outcome = "applied"` with `assignedTag = 0` and `removedCount = 0`. Across normalized states, `merge` is commutative, associative, and idempotent.
- **Rule 5 (Add-wins concurrency retention):** Because `"remove"` only tombstones tags present in `state.live` at removal time, a concurrent `"add"` generates a tag absent from those tombstones, so merging the two branches in either order retains `elem` in `elements`.
- **Rule 6 (Trace parity and accounting):** Logical `elements` on each step and `finalElements` on `SpecOutput` list distinct `elem` values present in `live` in ascending order. For every input, `steps.length == operations.length` and `appliedCount + rejectedCount == operations.length`.

## Acceptance Scenarios

### Scenario 1: Concurrent add and remove retains the element while obsolete tags stay tombstoned

- **Given** `initial = { live: [{ elem: 10, tag: 1 }], tombstones: [] }` and `operations`:
  1. `{ kind: "add", elem: 20, peerLive: [], peerTombstones: [] }`
  2. `{ kind: "remove", elem: 10, peerLive: [], peerTombstones: [] }`
  3. `{ kind: "remove", elem: 99, peerLive: [], peerTombstones: [] }`
  4. `{ kind: "merge", elem: 0, peerLive: [{ elem: 10, tag: 3 }, { elem: 30, tag: 4 }], peerTombstones: [{ elem: 20, tag: 2 }] }`
- **Then** step 1 assigns tag `2` to element `20` (`elements = [10, 20]`), step 2 removes `{ elem: 10, tag: 1 }` (`removedCount = 1`, `elements = [20]`), step 3 rejects removing absent element `99`, and step 4 applies the merge: tag `2` on element `20` is tombstoned while fresh concurrent tag `3` keeps element `10` live alongside element `30`, yielding `finalElements = [10, 30]`, `appliedCount = 3`, and `rejectedCount = 1`.

### Scenario 2: Re-adding a previously removed element attaches a fresh tag

- **Given** `initial = { live: [], tombstones: [] }` and `operations`:
  1. `{ kind: "add", elem: 5, peerLive: [], peerTombstones: [] }`
  2. `{ kind: "remove", elem: 5, peerLive: [], peerTombstones: [] }`
  3. `{ kind: "add", elem: 5, peerLive: [], peerTombstones: [] }`
- **Then** step 1 assigns tag `1`, step 2 moves `(5, 1)` into `tombstones` (`elements = []`), and step 3 assigns tag `2`, leaving `finalElements = [5]`, `liveCount = 1`, and `tombstoneCount = 1`.

### Scenario 3: Tag ceiling rejection and duplicate normalization

- **Given** `initial = { live: [{ elem: 7, tag: 9007199254740991 }, { elem: 7, tag: 9007199254740991 }], tombstones: [{ elem: 8, tag: 4 }] }` and `operations`:
  1. `{ kind: "add", elem: 9, peerLive: [], peerTombstones: [] }`
  2. `{ kind: "merge", elem: 0, peerLive: [{ elem: 8, tag: 4 }], peerTombstones: [] }`
- **Then** initialization deduplicates `(7, 9007199254740991)`, step 1 emits `outcome = "rejected"` because `maxTag == 9007199254740991`, and step 2 rejects re-introducing tombstoned `(8, 4)` during merge so `finalElements = [7]`.
