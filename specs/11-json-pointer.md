# Spec 11: RFC 6901 JSON Pointer Escape and Lookup

**Status:** Implemented
**Module:** `formal/Specs/JsonPointer.lean`, `src/specs/json_pointer.rs`, `ts/specs/jsonPointer.ts`, `py/bluffproof_specs/specs/json_pointer.py`.

## Context

JSON Pointer (RFC 6901) splits slash-delimited paths into reference tokens and indexes objects and arrays across a flat AST node table. Escaping and unescaping (`~0` for `~`, `~1` for `/`) must run in one pass so `~01` unescapes to `~1` rather than `/`, and array index parsing rejects leading zeros (`01`) and accepts only `0` or `[1-9][0-9]*` (returning `"notFound"` on `"-"`).

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys.

- `ValueKind`: `"null" | "bool" | "uint" | "str" | "arr" | "obj"`
- `ObjEntry`: `{ "key": string, "nodeIdx": uint }`
- `AstNode`: `{ "kind": ValueKind, "boolVal": bool, "uintVal": uint, "strVal": string, "arrElems": uint[], "objEntries": ObjEntry[] }`
- `SpecInput`: `{ "nodes": AstNode[], "rootIdx": uint, "pointer": string, "rawTokens": string[] }`
- `LookupStatus`: `"ok" | "invalidPointer" | "invalidEscape" | "danglingRef" | "notFound" | "invalidIndex" | "outOfBounds" | "typeMismatch"`
- `SpecOutput`: `{ "status": LookupStatus, "found": bool, "matchedNodeIdx": uint, "matchedKind": ValueKind, "matchedBoolVal": bool, "matchedUintVal": uint, "matchedStrVal": string, "parsedTokens": string[], "escapedPointer": string, "roundTripOk": bool }`

## Rules

- **Rule 1 (Single-pass escape):** Escaping turns `~` into `~0` and `/` into `~1` in one left-to-right pass. `formatPointer([])` emits `""`. Any non-empty list prefixes each escaped token with `"/"`.
- **Rule 2 (Single-pass unescape):** Unescaping scans left to right converting `~0` to `~` and `~1` to `/` (`~01` becomes `~1`, never `/`). Any other `~` sequence or trailing `~` fails with `"invalidEscape"`.
- **Rule 3 (Pointer syntax):** `pointer == ""` parses to `[]` selecting root. Any non-empty pointer not starting with `/` fails with `"invalidPointer"`. Splitting after the leading `/` yields the raw tokens passed to Rule 2.
- **Rule 4 (Round-trip parity):** `escapedPointer` formats `rawTokens` under Rule 1, and `roundTripOk` holds when parsing `escapedPointer` recovers `rawTokens` (always `true`).
- **Rule 5 (Reference bounds):** After pointer parsing, `curIdx < nodes.length` is checked at `rootIdx` and every edge. Out-of-range indices fail with `"danglingRef"`.
- **Rule 6 (Object lookup):** On `kind == "obj"`, lookup checks `objEntries` in order and follows the first entry where `entry.key == token`. Absent keys return `"notFound"`.
- **Rule 7 (Array indexing):** On `kind == "arr"`, token `"-"` fails with `"notFound"`. Only `"0"` or `[1-9][0-9]*` (ASCII digits) parses as an index. Leading zeros (`"00"`, `"01"`) and non-digit tokens fail with `"invalidIndex"`. Indices `>= arrElems.length` fail with `"outOfBounds"`.
- **Rule 8 (Scalar rejection):** Continuing past a non-empty token list into `"null"`, `"bool"`, `"uint"`, or `"str"` fails with `"typeMismatch"`.
- **Rule 9 (Failure projection):** When `status == "ok"`, `found = true` and only the field matching `matchedKind` carries its value (others stay `false`, `0`, `""`). When `status != "ok"`, `found = false`, `matchedNodeIdx = 0`, `matchedKind = "null"`, and scalar fields reset to `false`, `0`, `""`.

## Acceptance tests

### Scenario: Escaped object key and nested array lookup

```text
Given node 0 is obj { "a/b": 1, "m~n": 2 }, node 1 is arr [3], node 2 is str "tilde", node 3 is uint 42
When  evaluating pointer = "/a~1b/0", rawTokens = ["a/b", "m~n", "~1"], rootIdx = 0
Then  status = "ok", matchedNodeIdx = 3, matchedKind = "uint", matchedUintVal = 42
And   parsedTokens = ["a/b", "0"], escapedPointer = "/a~1b/m~0n/~01", roundTripOk = true
```

### Scenario: Tilde-one ordering and empty object key

```text
Given node 0 is obj { "~1": 1, "": 2 }, node 1 is bool true, node 2 is str "empty"
When  evaluating pointer = "/~01", rawTokens = [""], rootIdx = 0
Then  parsedTokens = ["~1"], status = "ok", matchedNodeIdx = 1, matchedKind = "bool", matchedBoolVal = true
And   escapedPointer = "/"
```

### Scenario: Invalid array index, append marker, and bad escape

```text
Given node 0 is arr [1], node 1 is str "item"
When  evaluating pointer = "/01"
Then  status = "invalidIndex", found = false, parsedTokens = ["01"]
When  evaluating pointer = "/-"
Then  status = "notFound", found = false
When  evaluating pointer = "/bad~2"
Then  status = "invalidEscape", found = false, parsedTokens = []
```
