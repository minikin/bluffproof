# Spec 32: RFC 9110 Single Byte-Range Resolver

**Status:** Implemented
**Module:** `formal/Specs/HttpByteRange.lean`, `src/specs/http_byte_range.rs`, `ts/specs/httpByteRange.ts`, `py/bluffproof_specs/specs/http_byte_range.py`.

## Context

RFC 9110 Section 14.1.2 resolves single byte-range specifiers (`bounds`, `suffix`, `open`) against `entityLen` into inclusive intervals `[resolvedStart, resolvedEnd]`. Syntactic rejections (`invertedBounds`, `zeroSuffix`) take precedence over `emptyEntity` so a `0`-byte entity still surfaces invalid range requests explicitly.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys.

- `RangeKind`: `"bounds" | "suffix" | "open"`
- `SpecInput`: `{ "entityLen": uint, "kind": RangeKind, "start": uint, "end": uint }`
- `RangeStatus`: `"satisfiable" | "unsatisfiable"`
- `UnsatisfiableReason`: `"none" | "emptyEntity" | "invertedBounds" | "startOutOfRange" | "zeroSuffix"`
- `SpecOutput`: `{ "status": RangeStatus, "satisfiable": bool, "reason": UnsatisfiableReason, "resolvedStart": uint, "resolvedEnd": uint, "byteLength": uint }`

## Rules

- **Rule 1 (Inverted bounds):** When `kind == "bounds"` and `start > end`, return `status = "unsatisfiable"`, `satisfiable = false`, `reason = "invertedBounds"`, and zero `[resolvedStart, resolvedEnd, byteLength]`.
- **Rule 2 (Zero suffix):** When `kind == "suffix"`, `end` is the suffix byte length and `start` is ignored. When `end == 0`, return `"unsatisfiable"` with `reason = "zeroSuffix"`.
- **Rule 3 (Empty entity):** When neither Rule 1 nor Rule 2 fires and `entityLen == 0`, return `"unsatisfiable"` with `reason = "emptyEntity"`.
- **Rule 4 (Bounded range):** When `kind == "bounds"`, `start <= end`, and `entityLen > 0`, fail with `"startOutOfRange"` if `start >= entityLen`. Else return `"satisfiable"`, `reason = "none"`, `resolvedStart = start`, `resolvedEnd = min(end, entityLen - 1)`, and `byteLength = resolvedEnd - resolvedStart + 1`.
- **Rule 5 (Open range):** When `kind == "open"` and `entityLen > 0` (`end` ignored), fail with `"startOutOfRange"` if `start >= entityLen`. Else set `resolvedStart = start`, `resolvedEnd = entityLen - 1`, and `byteLength = entityLen - start`.
- **Rule 6 (Suffix range):** When `kind == "suffix"`, `end > 0`, and `entityLen > 0`, set `resolvedEnd = entityLen - 1` and `byteLength = min(end, entityLen)`. Set `resolvedStart = 0` when `end >= entityLen`, else `entityLen - end`.
- **Rule 7 (Bounds invariants):** Satisfiable replies satisfy `0 < entityLen`, `resolvedStart <= resolvedEnd < entityLen`, and `byteLength == resolvedEnd - resolvedStart + 1`. Unsatisfiable replies zero `resolvedStart`, `resolvedEnd`, and `byteLength`.

## Acceptance tests

### Scenario: Clamped bounded range past entity end

```text
Given { entityLen: 1000, kind: "bounds", start: 500, end: 1500 }
Then  status = "satisfiable", satisfiable = true, reason = "none"
And   resolvedStart = 500, resolvedEnd = 999, byteLength = 500
```

### Scenario: Suffix ranges inside and larger than entity

```text
Given a = { entityLen: 1000, kind: "suffix", start: 77, end: 250 }
And   b = { entityLen: 50, kind: "suffix", start: 0, end: 9007199254740991 }
Then  a resolves to [750, 999], byteLength = 250 (start = 77 ignored)
And   b resolves to [0, 49], byteLength = 50
```

### Scenario: Open range at ceiling, inverted bounds, and empty entity

```text
Given open_max = { entityLen: 9007199254740991, kind: "open", start: 9007199254740990, end: 123 }
And   inv = { entityLen: 10, kind: "bounds", start: 8, end: 3 }
And   empty = { entityLen: 0, kind: "open", start: 0, end: 0 }
Then  open_max resolves to [9007199254740990, 9007199254740990], byteLength = 1
And   inv fails with reason = "invertedBounds", empty fails with reason = "emptyEntity"
```
