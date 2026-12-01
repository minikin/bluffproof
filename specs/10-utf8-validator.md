# Spec 10: RFC 3629 UTF-8 Validator and Codepoint Decoder

**Status:** Implemented
**Module:** `formal/Specs/Utf8Validator.lean`, `src/specs/utf8_validator.rs`, `ts/specs/utf8Validator.ts`, `py/bluffproof_specs/specs/utf8_validator.py`.

## Context

Protocol decoders validate byte sequences strictly against RFC 3629 before admitting scalar Unicode values. Failing fast on overlong forms, UTF-16 surrogates (`0xD800 .. 0xDFFF`), codepoints above `U+10FFFF`, truncated multi-byte sequences, and stray continuation bytes pins down exact `errorIndex` and `consumedBytes` behavior across parsers.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys.

- `ValidationStatus`: `"valid" | "byteOutOfRange" | "unexpectedContinuation" | "invalidLeadByte" | "truncatedSequence" | "nonContinuationByte" | "overlongEncoding" | "surrogateCodepoint" | "codepointOutOfRange"`
- `SpecInput`: `{ "bytes": uint[] }`
- `SpecOutput`: `{ "valid": bool, "codepoints": uint[], "status": ValidationStatus, "consumedBytes": uint, "errorIndex": uint }`

## Rules

- **Rule 1 (Octet range):** Every byte in `bytes` must lie in `0 .. 255`. Any element above `255` stops at its first index with `status = "byteOutOfRange"`, `valid = false`, `codepoints = []`, `consumedBytes = 0`, and `errorIndex = index`.
- **Rule 2 (Lead byte dispatch):** Bytes `0x00 .. 0x7F` decode 1-byte ASCII scalars. Bytes `0x80 .. 0xBF` fail with `"unexpectedContinuation"`. `0xC0 .. 0xDF` takes 2 bytes, `0xE0 .. 0xEF` takes 3 bytes, `0xF0 .. 0xF7` takes 4 bytes, and `0xF8 .. 0xFF` fails with `"invalidLeadByte"`.
- **Rule 3 (Continuations and truncation):** Each trailing byte in a 2-, 3-, or 4-byte sequence must stay in `0x80 .. 0xBF`. Ending early fails at the lead byte index with `"truncatedSequence"`. A trailing byte outside `0x80 .. 0xBF` fails at that trailing byte index with `"nonContinuationByte"`.
- **Rule 4 (Shortest form):** Decoded values below `0x80` in 2-byte form, below `0x800` in 3-byte form, or below `0x10000` in 4-byte form fail with `"overlongEncoding"` at the lead byte index.
- **Rule 5 (Surrogates and ceiling):** Values in `0xD800 .. 0xDFFF` fail with `"surrogateCodepoint"`. Values above `0x10FFFF` fail with `"codepointOutOfRange"`.
- **Rule 6 (Atomic accounting):** Valid inputs (including `[]`) set `valid = true` and `status = "valid"`. They return decoded scalars in order with `consumedBytes = bytes.length` and `errorIndex = 0`. Failed runs set `valid = false`, `codepoints = []`, and `consumedBytes` to the failing sequence's start index (`0` for `"byteOutOfRange"`).

## Acceptance tests

### Scenario: Valid 1-byte through 4-byte scalar sequence

```text
Given bytes = [65, 195, 169, 226, 130, 172, 240, 159, 152, 128]
When  evaluating SpecInput
Then  valid = true, codepoints = [65, 233, 8364, 128512]
And   status = "valid", consumedBytes = 10, errorIndex = 0
```

### Scenario: Overlong 2-byte sequence after ASCII prefix

```text
Given bytes = [65, 192, 175]
When  evaluating SpecInput
Then  valid = false, codepoints = []
And   status = "overlongEncoding", consumedBytes = 1, errorIndex = 1
```

### Scenario: UTF-16 surrogate U+D800

```text
Given bytes = [237, 160, 128]
When  evaluating SpecInput
Then  valid = false, codepoints = []
And   status = "surrogateCodepoint", consumedBytes = 0, errorIndex = 0
```

### Scenario: Codepoint above U+10FFFF

```text
Given bytes = [244, 144, 128, 128]
When  evaluating SpecInput
Then  valid = false, codepoints = []
And   status = "codepointOutOfRange", consumedBytes = 0, errorIndex = 0
```
