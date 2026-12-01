# Spec 12 - RFC 7396 JSON Merge Patch

**Status:** Draft.
**Target Languages:** Rust, TypeScript, Python, Lean 4.
**Wire Contract:** Strict JSON with unsigned safe integers (`0 .. 9007199254740991`).

## Context

JSON Merge Patch (RFC 7396) updates a target object map by adding new members, overwriting existing members, and removing members whose patch value is `null`. Implementations across Lean 4, Rust, TypeScript, and Python must normalize target entries into strictly sorted distinct keys, apply patch operations in sequence, and preserve key ordering and count conservation.

## Wire Contract

All wire numbers are unsigned integers in `0 .. 9007199254740991` (`2^53 - 1`). All JSON object keys use `camelCase` and reject unknown or missing fields.

- `ValueKind`: `"uint" | "str" | "bool"`
- `MapEntry`: `{ "key": string, "kind": ValueKind, "uintVal": uint, "strVal": string, "boolVal": bool }`
- `PatchOp`: `"setUint" | "setStr" | "setBool" | "deleteNull"`
- `PatchEntry`: `{ "key": string, "op": PatchOp, "uintVal": uint, "strVal": string, "boolVal": bool }`
- `PatchOutcome`: `"added" | "updated" | "removed" | "noopDelete"`
- `PatchTrace`: `{ "key": string, "op": PatchOp, "outcome": PatchOutcome }`
- `SpecInput`: `{ "target": MapEntry[], "patch": PatchEntry[] }`
- `SpecOutput`: `{ "initialEntryCount": uint, "finalEntries": MapEntry[], "finalEntryCount": uint, "traces": PatchTrace[], "addedCount": uint, "updatedCount": uint, "removedCount": uint, "noopDeleteCount": uint }`

## Rules

- **Rule 1 (Scalar payload normalization):** Storing an entry keeps only the payload matching `kind` (`uintVal`, `strVal`, or `boolVal`) and zeroes unused fields to `0`, `""`, and `false`.
- **Rule 2 (Initial map canonicalization):** `initMap(target)` folds `target` in order using sorted upsert with Unicode code-point comparison (`<`), keeping the latest value when `target` contains duplicate keys. `initialEntryCount` equals the length of `initMap(target)`.
- **Rule 3 (Sorted distinct keys invariant):** Every entry list produced by `initMap`, `step`, and `evaluate` has strictly increasing keys under Unicode code-point order, guaranteeing zero duplicate keys.
- **Rule 4 (Add and overwrite operations):** Applying `setUint`, `setStr`, or `setBool` converts the patch entry using Rule 1 and inserts it at its sorted position. If `key` was absent, the trace outcome is `"added"`. If `key` was present, its entry is overwritten and the trace outcome is `"updated"`.
- **Rule 5 (RFC 7396 null deletion):** Applying `deleteNull` removes `key` when present with outcome `"removed"`. When `key` is absent, the map stays unchanged and the trace outcome is `"noopDelete"`.
- **Rule 6 (Trace alignment and op conservation):** `traces` has one record per entry in `patch` in input order, and `addedCount + updatedCount + removedCount + noopDeleteCount == patch.length`.
- **Rule 7 (Cardinality conservation):** Across any evaluation, `initialEntryCount + addedCount == finalEntryCount + removedCount`, and `finalEntryCount == finalEntries.length`.

## Acceptance Scenarios

### Scenario 1: Add, overwrite, delete, and sorted ordering

- **Given** `target = [{ key: "b", kind: "str", strVal: "old" }, { key: "a", kind: "uint", uintVal: 1 }]`
- **When** applying `patch = [{ key: "b", op: "setStr", strVal: "new" }, { key: "a", op: "deleteNull" }, { key: "c", op: "setBool", boolVal: true }]`
- **Then** `initialEntryCount` is `2`, `finalEntries` is `[("b", str "new"), ("c", bool true)]`, `finalEntryCount` is `2`, `addedCount` is `1`, `updatedCount` is `1`, `removedCount` is `1`, and `noopDeleteCount` is `0`.

### Scenario 2: Missing-key null delete and duplicate key overwrite

- **Given** `target = [{ key: "z", kind: "uint", uintVal: 7 }, { key: "z", kind: "uint", uintVal: 9 }]`
- **When** applying `patch = [{ key: "missing", op: "deleteNull" }, { key: "a", op: "setUint", uintVal: 9007199254740991 }, { key: "a", op: "deleteNull" }]`
- **Then** `initialEntryCount` is `1`, `finalEntries` is `[("z", uint 9)]`, `addedCount` is `1`, `updatedCount` is `0`, `removedCount` is `1`, and `noopDeleteCount` is `1`.
