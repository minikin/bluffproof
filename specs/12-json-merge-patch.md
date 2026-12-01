# Spec 12: RFC 7396 JSON Merge Patch

**Status:** Implemented
**Module:** `formal/Specs/JsonMergePatch.lean`, `src/specs/json_merge_patch.rs`, `ts/specs/jsonMergePatch.ts`, `py/bluffproof_specs/specs/json_merge_patch.py`.

## Context

JSON Merge Patch (RFC 7396) inserts or overwrites keys with non-null values and removes keys whose patch entry is `null`. Canonicalizing target entries into sorted distinct Unicode code-point order makes `finalEntries` and add/update/delete counts identical across implementations.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys.

- `ValueKind`: `"uint" | "str" | "bool"`
- `MapEntry`: `{ "key": string, "kind": ValueKind, "uintVal": uint, "strVal": string, "boolVal": bool }`
- `PatchOp`: `"setUint" | "setStr" | "setBool" | "deleteNull"`
- `PatchEntry`: `{ "key": string, "op": PatchOp, "uintVal": uint, "strVal": string, "boolVal": bool }`
- `PatchOutcome`: `"added" | "updated" | "removed" | "noopDelete"`
- `PatchTrace`: `{ "key": string, "op": PatchOp, "outcome": PatchOutcome }`
- `SpecInput`: `{ "target": MapEntry[], "patch": PatchEntry[] }`
- `SpecOutput`: `{ "initialEntryCount": uint, "finalEntries": MapEntry[], "finalEntryCount": uint, "traces": PatchTrace[], "addedCount": uint, "updatedCount": uint, "removedCount": uint, "noopDeleteCount": uint }`

## Rules

- **Rule 1 (Scalar normalization):** Storing an entry keeps only the payload for `kind` (`uintVal`, `strVal`, or `boolVal`) and sets unused fields to `0`, `""`, and `false`.
- **Rule 2 (Initial map):** `initMap(target)` folds `target` in order using sorted upsert by Unicode code-point comparison (`<`). Later entries overwrite earlier duplicates. `initialEntryCount = initMap(target).length`.
- **Rule 3 (Strict sorted keys):** `initMap`, `step`, and `evaluate` maintain strictly ascending Unicode code-point keys with no duplicates.
- **Rule 4 (Upsert ops):** `setUint`, `setStr`, and `setBool` normalize the value per Rule 1 and insert at sorted position. Missing keys record `"added"`. Existing keys overwrite in place with `"updated"`.
- **Rule 5 (Null delete):** `deleteNull` removes an existing key with `"removed"`. Missing keys leave state unchanged with `"noopDelete"`.
- **Rule 6 (Counts and conservation):** `traces.length == patch.length`, `addedCount + updatedCount + removedCount + noopDeleteCount == patch.length`, `initialEntryCount + addedCount == finalEntryCount + removedCount`, and `finalEntryCount == finalEntries.length`.

## Acceptance tests

### Scenario: Add, overwrite, delete, and sorted order

```text
Given target = [{ key: "b", kind: "str", strVal: "old" }, { key: "a", kind: "uint", uintVal: 1 }]
When  applying patch:
      1. { key: "b", op: "setStr", strVal: "new" }
      2. { key: "a", op: "deleteNull" }
      3. { key: "c", op: "setBool", boolVal: true }
Then  initialEntryCount = 2
And   finalEntries = [("b", str "new"), ("c", bool true)], finalEntryCount = 2
And   addedCount = 1, updatedCount = 1, removedCount = 1, noopDeleteCount = 0
```

### Scenario: Missing null delete and duplicate key overwrite in init

```text
Given target = [{ key: "z", kind: "uint", uintVal: 7 }, { key: "z", kind: "uint", uintVal: 9 }]
When  applying patch:
      1. { key: "missing", op: "deleteNull" }
      2. { key: "a", op: "setUint", uintVal: 9007199254740991 }
      3. { key: "a", op: "deleteNull" }
Then  initialEntryCount = 1, finalEntries = [("z", uint 9)]
And   addedCount = 1, updatedCount = 0, removedCount = 1, noopDeleteCount = 1
```
