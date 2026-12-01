# Spec 10: RFC 3629 UTF-8 Validator and Codepoint Decoder

**Status:** Draft
**Target Languages:** Rust, TypeScript, Python
**Wire Contract:** NDJSON over UTF-8 with JSON safe integers (`0 .. 9007199254740991`)

## Context

Parsers and protocol decoders must validate UTF-8 octet sequences strictly according to RFC 3629 before admitting scalar codepoints. Every language implementation must classify malformed inputs identically across overlong encodings, UTF-16 surrogates, codepoints above `U+10FFFF`, truncated multi-byte sequences, and stray continuation octets.

## Wire Contract

All numeric fields are unsigned integers in `0 .. 9007199254740991` (`2^53 - 1`). Object keys use `camelCase`:

- `ValidationStatus`: `"valid" | "byteOutOfRange" | "unexpectedContinuation" | "invalidLeadByte" | "truncatedSequence" | "nonContinuationByte" | "overlongEncoding" | "surrogateCodepoint" | "codepointOutOfRange"`
- `SpecInput`: `{ "bytes": uint[] }`
- `SpecOutput`: `{ "valid": bool, "codepoints": uint[], "status": ValidationStatus, "consumedBytes": uint, "errorIndex": uint }`

## Rules

- **Rule 1 (Octet pre-validation):** Every element in `bytes` must lie in `0 .. 255`. If any element exceeds `255`, evaluation stops at the first such index with `status = "byteOutOfRange"`, `valid = false`, `codepoints = []`, `consumedBytes = 0`, and `errorIndex = index`.
- **Rule 2 (Sequence lengths and lead octets):** Lead bytes `0x00 .. 0x7F` decode 1-byte ASCII scalar values. Lead bytes `0x80 .. 0xBF` fail with `unexpectedContinuation`. Lead bytes `0xC0 .. 0xDF` expect 2 bytes. Lead bytes `0xE0 .. 0xEF` expect 3 bytes. Lead bytes `0xF0 .. 0xF7` expect 4 bytes. Lead bytes `0xF8 .. 0xFF` fail with `invalidLeadByte`.
- **Rule 3 (Continuation and truncation checks):** Each trailing byte in a 2-byte or 3-byte or 4-byte sequence must lie in `0x80 .. 0xBF`. If the sequence ends before all expected continuation bytes appear, evaluation fails at the lead byte index with `truncatedSequence`. If an available trailing byte falls outside `0x80 .. 0xBF`, evaluation fails at that trailing byte index with `nonContinuationByte`.
- **Rule 4 (Overlong rejection):** Every multi-byte sequence must use the shortest valid encoding. Decoded values below `0x80` in 2-byte sequences, below `0x800` in 3-byte sequences, or below `0x10000` in 4-byte sequences fail with `overlongEncoding` at the lead byte index.
- **Rule 5 (Surrogate and upper-bound rejection):** UTF-16 surrogate values `0xD800 .. 0xDFFF` fail with `surrogateCodepoint`. Values above `0x10FFFF` fail with `codepointOutOfRange`.
- **Rule 6 (Atomic output accounting):** Valid sequences (including empty input) emit `valid = true` and `status = "valid"`. They return all decoded scalar codepoints in order with `consumedBytes = bytes.length` and `errorIndex = 0`. Failed sequences emit `valid = false` with `codepoints = []`, and set `consumedBytes` to the start index of the failing codepoint sequence (or `0` for `byteOutOfRange`).

## Acceptance Scenarios

### Scenario 1: Mixed 1-byte through 4-byte scalar sequence

- **Given** `bytes = [65, 195, 169, 226, 130, 172, 240, 159, 152, 128]`.
- **When** evaluating `SpecInput`.
- **Then** `valid = true`, `codepoints = [65, 233, 8364, 128512]`, `status = "valid"`, `consumedBytes = 10`, and `errorIndex = 0`.

### Scenario 2: Overlong 2-byte encoding after ASCII prefix

- **Given** `bytes = [65, 192, 175]`.
- **When** evaluating `SpecInput`.
- **Then** `valid = false`, `codepoints = []`, `status = "overlongEncoding"`, `consumedBytes = 1`, and `errorIndex = 1`.

### Scenario 3: UTF-16 surrogate codepoint U+D800

- **Given** `bytes = [237, 160, 128]`.
- **When** evaluating `SpecInput`.
- **Then** `valid = false`, `codepoints = []`, `status = "surrogateCodepoint"`, `consumedBytes = 0`, and `errorIndex = 0`.

### Scenario 4: Codepoint above U+10FFFF and truncated sequence

- **Given** `bytes = [244, 144, 128, 128]`.
- **When** evaluating `SpecInput`.
- **Then** `valid = false`, `codepoints = []`, `status = "codepointOutOfRange"`, `consumedBytes = 0`, and `errorIndex = 0`.
