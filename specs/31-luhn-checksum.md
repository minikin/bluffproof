# Spec 31: ISO/IEC 7812 Luhn Mod-10 Check-Digit Codec

**Status:** Implemented
**Module:** `formal/Specs/LuhnChecksum.lean`, `src/specs/luhn_checksum.rs`, `ts/specs/luhnChecksum.ts`, `py/bluffproof_specs/specs/luhn_checksum.py`.

## Context

ISO/IEC 7812 computes a mod-10 check digit over decimal digit arrays (`0 .. 9`), doubling every odd zero-based offset counting right-to-left (subtracting `9` when doubled above `9`). Empty payloads carry check digit `0`, while candidate validation rejects both empty arrays (`"emptyInput"`) and elements above `9` (`"digitOutOfRange"`).

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys.

- `LuhnStatus`: `"ok" | "emptyInput" | "digitOutOfRange" | "checksumMismatch"`
- `SpecInput`: `{ "payload": uint[], "candidate": uint[] }`
- `SpecOutput`: `{ "payloadStatus": LuhnStatus, "checkDigit": uint, "withCheckDigit": uint[], "withCheckDigitValid": bool, "candidateStatus": LuhnStatus, "candidateValid": bool, "candidateSumMod10": uint }`

## Rules

- **Rule 1 (Digit domain):** Valid inputs contain only integers in `0 .. 9`. Any element `> 9` fails with `"digitOutOfRange"` and valid flag `false`.
- **Rule 2 (Right-to-left weighting):** Counting offsets from the rightmost position (offset `0`), even offsets keep value `d` and odd offsets add `2 * d > 9 ? 2 * d - 9 : 2 * d`.
- **Rule 3 (Check-digit computation):** For a valid `payload` (including `[]`), sum digits right-to-left starting with doubling at `payload`'s rightmost digit (`s`). Set `checkDigit = (10 - (s % 10)) % 10`, which lies in `0 .. 9` and is the unique check digit making `isValidLuhn(payload ++ [checkDigit])` true.
- **Rule 4 (Candidate checks):** `isValidLuhn(candidate)` holds iff `candidate` is non-empty, all entries are in `0 .. 9`, and `luhnSum(candidate) % 10 == 0`. Empty arrays fail with `"emptyInput"`. Invalid checksums fail with `"checksumMismatch"` and set `candidateSumMod10 = luhnSum(candidate) % 10`.

## Acceptance tests

### Scenario: Valid account payload and candidate

```text
Given payload = [7, 9, 9, 2, 7, 3, 9, 8, 7, 1]
And   candidate = [7, 9, 9, 2, 7, 3, 9, 8, 7, 1, 3]
Then  checkDigit = 3, withCheckDigitValid = true
And   candidateStatus = "ok", candidateValid = true, candidateSumMod10 = 0
```

### Scenario: Empty payload and empty candidate

```text
Given payload = [], candidate = []
Then  payloadStatus = "ok", checkDigit = 0, withCheckDigit = [0], withCheckDigitValid = true
And   candidateStatus = "emptyInput", candidateValid = false, candidateSumMod10 = 0
```

### Scenario: Checksum mismatch remainder

```text
Given payload = [4, 9, 9, 2, 7, 3, 9, 8, 7, 1]
And   candidate = [4, 9, 9, 2, 7, 3, 9, 8, 7, 1, 7]
Then  checkDigit = 6, withCheckDigitValid = true
And   candidateStatus = "checksumMismatch", candidateValid = false, candidateSumMod10 = 1
```

### Scenario: Non-decimal element rejection

```text
Given payload = [1, 10, 3], candidate = [9007199254740991]
Then  payloadStatus = "digitOutOfRange", checkDigit = 0, withCheckDigit = [], withCheckDigitValid = false
And   candidateStatus = "digitOutOfRange", candidateValid = false, candidateSumMod10 = 0
```
