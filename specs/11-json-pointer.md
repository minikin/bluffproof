# Spec 11: RFC 6901 JSON Pointer Escape and Lookup

**Status:** Draft
**Target Languages:** Rust, TypeScript, Python, Lean 4
**Wire Contract:** Strict JSON with unsigned safe integers (`0 .. 9007199254740991`)

## Context

JSON Pointer (RFC 6901) identifies a value inside a JSON document by splitting a slash-delimited string into unescaped reference tokens and traversing arrays and objects step by step. Implementations across Lean 4, Rust, TypeScript, and Python must handle `~0` and `~1` escaping in a single pass, enforce strict RFC 6901 array index grammar, and traverse a flat indexed AST node table with deterministic error statuses.

## Wire Contract

All wire numbers are unsigned integers in `0 .. 9007199254740991` (`2^53 - 1`). All JSON object keys use `camelCase` and reject unknown or missing fields.

- `ValueKind`: `"null" | "bool" | "uint" | "str" | "arr" | "obj"`
- `ObjEntry`: `{ "key": string, "nodeIdx": uint }`
- `AstNode`: `{ "kind": ValueKind, "boolVal": bool, "uintVal": uint, "strVal": string, "arrElems": uint[], "objEntries": ObjEntry[] }`
- `SpecInput`: `{ "nodes": AstNode[], "rootIdx": uint, "pointer": string, "rawTokens": string[] }`
- `LookupStatus`: `"ok" | "invalidPointer" | "invalidEscape" | "danglingRef" | "notFound" | "invalidIndex" | "outOfBounds" | "typeMismatch"`
- `SpecOutput`: `{ "status": LookupStatus, "found": bool, "matchedNodeIdx": uint, "matchedKind": ValueKind, "matchedBoolVal": bool, "matchedUintVal": uint, "matchedStrVal": string, "parsedTokens": string[], "escapedPointer": string, "roundTripOk": bool }`

## Rules

- **Rule 1 (Single-pass token escaping):** Escaping a reference token replaces `~` with `~0` and `/` with `~1` in one left-to-right pass. `formatPointer([])` returns `""`, and any non-empty token list joins `"/"` followed by escaped tokens separated by `"/"`.
- **Rule 2 (Single-pass unescaping and escape validation):** Unescaping scans left-to-right so `~0` becomes `~` and `~1` becomes `/`. Any `~` not immediately followed by `0` or `1` (including trailing `~`) fails with `invalidEscape`. In particular, `~01` unescapes to `~1`, not `/`.
- **Rule 3 (Pointer syntax):** An empty `pointer` (`""`) parses to `[]` and selects the root node. A non-empty `pointer` that does not begin with `/` fails with `invalidPointer`. Otherwise, splitting after the leading `/` on `/` produces the raw tokens for Rule 2.
- **Rule 4 (Round-trip parity):** `escapedPointer` formats `rawTokens` using Rule 1, and `roundTripOk` records whether parsing `escapedPointer` recovers `rawTokens`. For all `rawTokens`, `roundTripOk` is `true`.
- **Rule 5 (Root and reference bounds):** After pointer parsing succeeds, traversing `nodes` checks `curIdx < nodes.length` at the root and at every child edge. Any out-of-range node index fails with `danglingRef`.
- **Rule 6 (Object member lookup):** When a token targets a node with `kind == "obj"`, lookup scans `objEntries` in order and takes the first entry with `entry.key == token`. If no entry matches, lookup fails with `notFound`.
- **Rule 7 (Array index grammar and bounds):** When a token targets a node with `kind == "arr"`, the token `"-"` fails with `notFound`. Only `"0"` or a decimal string starting with `'1' .. '9'` followed by ASCII digits `'0' .. '9'` is valid. Leading zeros such as `"00"` or `"01"` and non-digit tokens fail with `invalidIndex`. Valid indices `>= arrElems.length` fail with `outOfBounds`.
- **Rule 8 (Scalar traversal rejection):** Attempting to traverse a non-empty token list into a scalar node (`null`, `bool`, `uint`, or `str`) fails with `typeMismatch`.
- **Rule 9 (Canonical failure and scalar output projection):** When `status == "ok"`, `found` is `true` and scalar output fields carry only the payload matching `matchedKind` (`false`, `0`, `""` for unused fields). When `status != "ok"`, `found` is `false`, `matchedNodeIdx` is `0`, `matchedKind` is `"null"`, and scalar payload fields are `false`, `0`, and `""`.

## Acceptance Scenarios

### Scenario 1: RFC 6901 escaped object key and nested array lookup

- **Given** node 0 is an object `{ "a/b": 1, "m~n": 2 }`, node 1 is an array `[3]`, node 2 is `str("tilde")`, and node 3 is `uint(42)`.
- **When** evaluating `pointer = "/a~1b/0"` with `rawTokens = ["a/b", "m~n", "~1"]` and `rootIdx = 0`.
- **Then** `status` is `"ok"`, `matchedNodeIdx` is `3`, `matchedKind` is `"uint"`, `matchedUintVal` is `42`, `parsedTokens` is `["a/b", "0"]`, `escapedPointer` is `"/a~1b/m~0n/~01"`, and `roundTripOk` is `true`.

### Scenario 2: Escaped tilde-one pitfall and empty key lookup

- **Given** node 0 is an object `{ "~1": 1, "": 2 }`, node 1 is `bool(true)`, and node 2 is `str("empty")`.
- **When** evaluating `pointer = "/~01"` with `rawTokens = [""]` and `rootIdx = 0`.
- **Then** `parsedTokens` is `["~1"]`, `status` is `"ok"`, `matchedNodeIdx` is `1`, `matchedKind` is `"bool"`, `matchedBoolVal` is `true`, and `escapedPointer` is `"/"`.

### Scenario 3: Leading-zero index, dash index, and invalid escape errors

- **Given** node 0 is an array `[1]` and node 1 is `str("item")`.
- **When** evaluating `pointer = "/01"`.
- **Then** `status` is `"invalidIndex"`, `found` is `false`, and `parsedTokens` is `["01"]`.
- **When** evaluating `pointer = "/-"`.
- **Then** `status` is `"notFound"` and `found` is `false`.
- **When** evaluating `pointer = "/bad~2"`.
- **Then** `status` is `"invalidEscape"`, `found` is `false`, and `parsedTokens` is `[]`.
