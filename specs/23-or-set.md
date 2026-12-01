# Spec 23: Add-Wins Observed-Remove Set CRDT

**Status:** Implemented
**Module:** `formal/Specs/OrSet.lean`, `src/specs/or_set.rs`, `ts/specs/orSet.ts`, `py/bluffproof_specs/specs/or_set.py`.

## Context

An Add-Wins Observed-Remove Set (OR-Set) tags every insertion with a unique tag and moves only locally observed `(elem, tag)` pairs to `tombstones` on removal. Concurrent adds assign distinct higher tags that survive merging against a concurrent remove.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys.

- `TagPair`: `{ "elem": uint, "tag": uint }`
- `OrSetOpKind`: `"add" | "remove" | "merge"`
- `OrSetOp`: `{ "kind": OrSetOpKind, "elem": uint, "peerLive": TagPair[], "peerTombstones": TagPair[] }`
- `OrSetState`: `{ "live": TagPair[], "tombstones": TagPair[] }`
- `StepOutcome`: `"applied" | "rejected"`
- `OrSetStep`: `{ "kind": OrSetOpKind, "outcome": StepOutcome, "elem": uint, "assignedTag": uint, "removedCount": uint, "elements": uint[], "liveCount": uint, "tombstoneCount": uint }`
- `SpecInput`: `{ "initial": OrSetState, "operations": OrSetOp[] }`
- `SpecOutput`: `{ "finalState": OrSetState, "finalElements": uint[], "steps": OrSetStep[], "appliedCount": uint, "rejectedCount": uint }`

## Rules

- **Rule 1 (Canonical tag lists):** `TagPair` lists sort ascending by `(elem, tag)` with duplicates removed. Initialization canonicalizes `tombstones` and strips tombstoned pairs from `live` so the two lists stay disjoint.
- **Rule 2 (Fresh tag assignment):** Let `maxTag` be the maximum `tag` across `live` and `tombstones` (`0` when empty). On `"add"`, if `maxTag < 9007199254740991`, assign `freshTag = maxTag + 1`, insert `{ elem: op.elem, tag: freshTag }` into `live`, and emit `"applied"` with `assignedTag = freshTag` and `removedCount = 0`. If `maxTag >= 9007199254740991`, keep state unchanged and emit `"rejected"` with `assignedTag = 0`.
- **Rule 3 (Observed removal):** On `"remove"`, collect all pairs in `live` with `elem == op.elem`. If empty, leave state fixed and emit `"rejected"` with `removedCount = 0`. Otherwise move those pairs from `live` into `tombstones` and emit `"applied"` with `removedCount` set to the number moved and `assignedTag = 0`.
- **Rule 4 (Merge):** On `"merge"`, set `tombstones = union(state.tombstones, op.peerTombstones)` and `live = diff(union(state.live, op.peerLive), tombstones)`, emitting `"applied"` with `assignedTag = 0` and `removedCount = 0`. `merge` is commutative, associative, and idempotent.
- **Rule 5 (Projection and counts):** `elements` and `finalElements` list distinct `elem` values in `live` sorted ascending, `steps.length == operations.length`, and `appliedCount + rejectedCount == operations.length`.

## Acceptance tests

### Scenario: Concurrent add wins over observed remove during merge

```text
Given initial = { live: [{ elem: 10, tag: 1 }], tombstones: [] }
When  evaluating:
      1. { kind: "add", elem: 20, peerLive: [], peerTombstones: [] }
      2. { kind: "remove", elem: 10, peerLive: [], peerTombstones: [] }
      3. { kind: "remove", elem: 99, peerLive: [], peerTombstones: [] }
      4. { kind: "merge", elem: 0, peerLive: [{ elem: 10, tag: 3 }, { elem: 30, tag: 4 }], peerTombstones: [{ elem: 20, tag: 2 }] }
Then  step 1 assigns tag 2 to 20 (elements = [10, 20])
And   step 2 removes (10, 1) (removedCount = 1, elements = [20])
And   step 3 rejects absent elem 99
And   step 4 tombstones (20, 2) while concurrent (10, 3) and (30, 4) survive
And   finalElements = [10, 30], appliedCount = 3, rejectedCount = 1
```

### Scenario: Re-adding an element allocates a fresh tag

```text
Given initial = { live: [], tombstones: [] }
When  evaluating add(5), remove(5), add(5)
Then  step 1 assigns tag 1, step 2 tombstones (5, 1), step 3 assigns tag 2
And   finalElements = [5], liveCount = 1, tombstoneCount = 1
```

### Scenario: Tag ceiling rejection and initialization deduplication

```text
Given initial = { live: [{ elem: 7, tag: 9007199254740991 }, { elem: 7, tag: 9007199254740991 }], tombstones: [{ elem: 8, tag: 4 }] }
When  evaluating add(9) then merge(peerLive = [{ elem: 8, tag: 4 }], peerTombstones = [])
Then  init deduplicates (7, 9007199254740991)
And   step 1 rejects add(9) (maxTag == 9007199254740991)
And   step 2 excludes tombstoned (8, 4), leaving finalElements = [7]
```
