# Spec 31: ISO/IEC 7812 Luhn Mod-10 Check-Digit Codec

**Status:** Draft
**Target Languages:** Rust, TypeScript, Python
**Wire Contract:** NDJSON over UTF-8 with JSON safe integers (`0 .. 9007199254740991`)

## Context

ISO/IEC 7812 defines the Luhn mod-10 checksum algorithm for validating identification numbers and computing trailing check digits. Starting from the rightmost check digit and moving left, digits at even zero-based offsets from the right keep their value while digits at odd offsets are doubled, subtracting `9` whenever the doubled value exceeds `9`. Every language implementation must compute the exact check digit for a digit payload (`0 .. 9`) and classify empty, out-of-range, valid, and mismatched candidate arrays identically.

## Wire Contract

All numeric fields and digit array entries are unsigned integers in `0 .. 9007199254740991` (`2^53 - 1`). Field names use `camelCase` in JSON:

- `LuhnStatus`: `"ok" | "emptyInput" | "digitOutOfRange" | "checksumMismatch"`
- `SpecInput`: `{ "payload": uint[], "candidate": uint[] }`
- `SpecOutput`: `{ "payloadStatus": LuhnStatus, "checkDigit": uint, "withCheckDigit": uint[], "withCheckDigitValid": bool, "candidateStatus": LuhnStatus, "candidateValid": bool, "candidateSumMod10": uint }`

## Rules

- **Rule 1 (Base-10 digit domain):** Valid payload and candidate arrays contain only digits in `0 .. 9`. If any element exceeds `9`, `payloadStatus` or `candidateStatus` reports `"digitOutOfRange"` and validity is `false`.
- **Rule 2 (Right-to-left Luhn weighting):** For a digit array reversed to run right-to-left, offset `0` (check digit position) has weight `1`, offset `1` is transformed by `doubleDigit(d) = 2 * d > 9 ? 2 * d - 9 : 2 * d`, and offsets alternate for all remaining digits.
- **Rule 3 (Check-digit computation):** Given a valid `payload` of digits in `0 .. 9` (including empty `[]`), let `s` be its right-to-left Luhn sum starting with doubling at `payload`'s rightmost digit. The check digit is `(10 - (s % 10)) % 10`, which always lies in `0 .. 9`.
- **Rule 4 (Generator-validator round trip):** Appending `computeCheckDigit(payload)` to any valid `payload` produces `withCheckDigit` that passes `isValidLuhn`, and `computeCheckDigit(payload)` is the unique digit in `0 .. 9` that satisfies `isValidLuhn(payload ++ [c])`.
- **Rule 5 (Candidate classification):** `isValidLuhn(candidate)` is `true` if and only if `candidate` is non-empty, all entries are in `0 .. 9`, and `luhnSum(candidate) % 10 == 0`. Empty arrays report `"emptyInput"` and mismatched valid-digit arrays report `"checksumMismatch"` along with `candidateSumMod10 = luhnSum(candidate) % 10`.

## Acceptance Scenarios

### Scenario 1: Classic ISO/IEC 7812 account number and valid check digit

- **Given** `payload = [7, 9, 9, 2, 7, 3, 9, 8, 7, 1]` and `candidate = [7, 9, 9, 2, 7, 3, 9, 8, 7, 1, 3]`:
- **Then** `checkDigit = 3`, `withCheckDigit = [7, 9, 9, 2, 7, 3, 9, 8, 7, 1, 3]`, `withCheckDigitValid = true`, `candidateStatus = "ok"`, `candidateValid = true`, and `candidateSumMod10 = 0`.

### Scenario 2: Empty payload and empty candidate

- **Given** `payload = []` and `candidate = []`:
- **Then** `payloadStatus = "ok"`, `checkDigit = 0`, `withCheckDigit = [0]`, `withCheckDigitValid = true`, `candidateStatus = "emptyInput"`, `candidateValid = false`, and `candidateSumMod10 = 0`.

### Scenario 3: Corrupted check digit yields mismatch remainder

- **Given** `payload = [4, 9, 9, 2, 7, 3, 9, 8, 7, 1]` and `candidate = [4, 9, 9, 2, 7, 3, 9, 8, 7, 1, 7]`:
- **Then** `checkDigit = 6`, `withCheckDigitValid = true`, `candidateStatus = "checksumMismatch"`, `candidateValid = false`, and `candidateSumMod10 = 1`.

### Scenario 4: Digit exceeding nine is rejected as out of range

- **Given** `payload = [1, 10, 3]` and `candidate = [9007199254740991]`:
- **Then** `payloadStatus = "digitOutOfRange"`, `checkDigit = 0`, `withCheckDigit = []`, `withCheckDigitValid = false`, `candidateStatus = "digitOutOfRange"`, `candidateValid = false`, and `candidateSumMod10 = 0`.
