# Spec 32: RFC 9110 Single Byte-Range Resolver

- **Status:** Draft
- **Target Languages:** Lean 4, Rust, TypeScript, Python
- **Wire Contract:** Unsigned safe integers (`0 .. 9007199254740991`) and `camelCase` JSON keys

## Context

HTTP range requests (RFC 9110 Section 14.1.2) select a contiguous byte slice from a representation of length `entityLen`. Implementations across Lean 4, Rust, TypeScript, and Python must resolve `bounds`, `suffix`, and `open` specs to identical inclusive intervals `[resolvedStart, resolvedEnd]` inside `0 .. entityLen - 1`, or report `unsatisfiable` with zeroed bounds.

## Wire Contract

All numeric wire values are unsigned integers in `0 .. 9007199254740991` (`2^53 - 1`). Keys use `camelCase`:

- `RangeKind`: `"bounds" | "suffix" | "open"`
- `SpecInput`: `{ "entityLen": uint, "kind": RangeKind, "start": uint, "end": uint }`
- `RangeStatus`: `"satisfiable" | "unsatisfiable"`
- `UnsatisfiableReason`: `"none" | "emptyEntity" | "invertedBounds" | "startOutOfRange" | "zeroSuffix"`
- `SpecOutput`: `{ "status": RangeStatus, "satisfiable": bool, "reason": UnsatisfiableReason, "resolvedStart": uint, "resolvedEnd": uint, "byteLength": uint }`

## Rules

- **Rule 1 (Inverted bounds rejection):** When `kind == "bounds"` and `start > end`, return `status = "unsatisfiable"`, `satisfiable = false`, `reason = "invertedBounds"`, and zeroed `[resolvedStart, resolvedEnd, byteLength]`.
- **Rule 2 (Zero suffix rejection):** When `kind == "suffix"`, `end` gives the suffix byte length and `start` is ignored. If `end == 0`, return `unsatisfiable` with `reason = "zeroSuffix"`.
- **Rule 3 (Empty representation):** If neither Rule 1 nor Rule 2 fails and `entityLen == 0`, return `unsatisfiable` with `reason = "emptyEntity"`.
- **Rule 4 (Bounded int-range clamping):** When `kind == "bounds"`, `start <= end`, and `entityLen > 0`, return `unsatisfiable` with `reason = "startOutOfRange"` if `start >= entityLen`. Otherwise return `satisfiable` with `reason = "none"`. Set `resolvedStart = start`, `resolvedEnd = min(end, entityLen - 1)`, and `byteLength = resolvedEnd - resolvedStart + 1`.
- **Rule 5 (Open int-range resolution):** When `kind == "open"` and `entityLen > 0`, `end` is ignored. If `start >= entityLen`, return `unsatisfiable` with `reason = "startOutOfRange"`. Otherwise return `satisfiable` with `resolvedStart = start`, `resolvedEnd = entityLen - 1`, and `byteLength = entityLen - start`.
- **Rule 6 (Suffix resolution and clamping):** When `kind == "suffix"`, `end > 0`, and `entityLen > 0`, return `satisfiable` with `resolvedEnd = entityLen - 1` and `byteLength = min(end, entityLen)`. Set `resolvedStart = 0` when `end >= entityLen`, or `entityLen - end` when `end < entityLen`.
- **Rule 7 (Bounds invariants):** Every satisfiable output satisfies `0 < entityLen`, `resolvedStart <= resolvedEnd < entityLen`, and `byteLength == resolvedEnd - resolvedStart + 1`. Every unsatisfiable output sets `resolvedStart = 0`, `resolvedEnd = 0`, and `byteLength = 0`.

## Acceptance Scenarios

### Scenario 1: Clamped bounded range beyond entity end

- **Given** `{ entityLen: 1000, kind: "bounds", start: 500, end: 1500 }`
- **When** resolving the range
- **Then** `status = "satisfiable"`, `satisfiable = true`, `reason = "none"`, `resolvedStart = 500`, `resolvedEnd = 999`, and `byteLength = 500`.

### Scenario 2: Suffix range within entity and clamped suffix over entity length

- **Given** `{ entityLen: 1000, kind: "suffix", start: 77, end: 250 }` and `{ entityLen: 50, kind: "suffix", start: 0, end: 9007199254740991 }`
- **When** resolving each range
- **Then** the first resolves to `[750, 999]` (`byteLength = 250`, ignoring `start = 77`), and the second clamps to `[0, 49]` (`byteLength = 50`).

### Scenario 3: Open range at maximum safe integer boundary and unsatisfiable rejections

- **Given** `{ entityLen: 9007199254740991, kind: "open", start: 9007199254740990, end: 123 }`, `{ entityLen: 10, kind: "bounds", start: 8, end: 3 }`, and `{ entityLen: 0, kind: "open", start: 0, end: 0 }`
- **When** resolving each range
- **Then** the open range resolves to `[9007199254740990, 9007199254740990]` (`byteLength = 1`), the inverted bounds return `reason = "invertedBounds"`, and the empty entity returns `reason = "emptyEntity"`.
