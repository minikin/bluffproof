//! ISO/IEC 7812 Luhn mod-10 check-digit generator and validator matching `specs/31-luhn-checksum.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{
    MAX_SAFE_INT, WireError, deserialize_safe_u64, deserialize_safe_u64_vec, from_json_strict,
};

/// Canonical kebab-case specification identifier.
pub const SPEC_SLUG: &str = "luhn-checksum";

/// Classification of Luhn digit-array validation or payload check-digit generation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum LuhnStatus {
    /// Digits are in `0 ..= 9` and validation succeeded (or check digit computed).
    Ok,
    /// Candidate array was empty.
    EmptyInput,
    /// At least one element exceeded `9`.
    DigitOutOfRange,
    /// Non-empty valid-digit candidate failed `luhn_sum % 10 == 0`.
    ChecksumMismatch,
}

/// Top-level input payload containing a payload for generation and a candidate for validation.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    /// Base digits (`0 ..= 9`) for check-digit generation.
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub payload: Vec<u64>,
    /// Candidate full digit sequence (`0 ..= 9`) to validate with `isValidLuhn`.
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub candidate: Vec<u64>,
}

/// Top-level output emitted by [`evaluate`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    /// Status of validating `input.payload` digits in `0 ..= 9`.
    pub payload_status: LuhnStatus,
    /// Computed check digit in `0 ..= 9` when `payload_status == Ok`, otherwise `0`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub check_digit: u64,
    /// `payload ++ [check_digit]` when `payload_status == Ok`, otherwise `[]`.
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub with_check_digit: Vec<u64>,
    /// Whether `with_check_digit` passes [`is_valid_luhn`].
    pub with_check_digit_valid: bool,
    /// Classification of `input.candidate`.
    pub candidate_status: LuhnStatus,
    /// Whether `input.candidate` passes [`is_valid_luhn`].
    pub candidate_valid: bool,
    /// `luhn_sum(candidate) % 10` for non-empty in-range candidates, otherwise `0`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub candidate_sum_mod10: u64,
}

fn check_safe_slice(ctx: &str, values: &[u64]) -> Result<(), WireError> {
    for (idx, &val) in values.iter().enumerate() {
        if val > MAX_SAFE_INT {
            return Err(WireError::Range(format!(
                "field '{ctx}[{idx}]' value {val} exceeds MAX_SAFE_INT ({MAX_SAFE_INT})"
            )));
        }
    }
    Ok(())
}

fn all_digits(digits: &[u64]) -> bool {
    digits.iter().all(|&d| d <= 9)
}

const fn double_digit(d: u64) -> u64 {
    let twice = 2 * d;
    if twice > 9 { twice - 9 } else { twice }
}

fn luhn_sum_rev(digits: &[u64], start_double: bool) -> u128 {
    let mut double_next = start_double;
    let mut total = 0_u128;
    for &d in digits.iter().rev() {
        let weighted = if double_next { double_digit(d) } else { d };
        total += u128::from(weighted);
        double_next = !double_next;
    }
    total
}

/// Computes the ISO/IEC 7812 Luhn weighted sum from right to left.
#[must_use]
pub fn luhn_sum(digits: &[u64]) -> u128 {
    luhn_sum_rev(digits, false)
}

/// Computes the Luhn mod-10 check digit (`0 ..= 9`) to append to `payload`.
#[must_use]
pub fn compute_check_digit(payload: &[u64]) -> u64 {
    let rem = u64::try_from(luhn_sum_rev(payload, true) % 10).unwrap_or(0);
    (10 - rem) % 10
}

/// Returns `true` iff `digits` is non-empty, contains only `0 ..= 9`, and passes mod-10 Luhn.
#[must_use]
pub fn is_valid_luhn(digits: &[u64]) -> bool {
    !digits.is_empty() && all_digits(digits) && luhn_sum(digits).is_multiple_of(10)
}

/// Evaluates Luhn check-digit generation and candidate validation after checking safe-integer bounds.
///
/// # Errors
///
/// Returns an error string if any element of `payload` or `candidate` exceeds [`MAX_SAFE_INT`].
pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    check_safe_slice("payload", &input.payload)?;
    check_safe_slice("candidate", &input.candidate)?;

    let (payload_status, check_digit, with_check_digit, with_check_digit_valid) =
        if all_digits(&input.payload) {
            let cd = compute_check_digit(&input.payload);
            let mut full = Vec::with_capacity(input.payload.len() + 1);
            full.extend_from_slice(&input.payload);
            full.push(cd);
            let valid = is_valid_luhn(&full);
            (LuhnStatus::Ok, cd, full, valid)
        } else {
            (LuhnStatus::DigitOutOfRange, 0, Vec::new(), false)
        };

    let (candidate_status, candidate_valid, candidate_sum_mod10) = if input.candidate.is_empty() {
        (LuhnStatus::EmptyInput, false, 0)
    } else if !all_digits(&input.candidate) {
        (LuhnStatus::DigitOutOfRange, false, 0)
    } else {
        let rem = u64::try_from(luhn_sum(&input.candidate) % 10).unwrap_or(0);
        if rem == 0 {
            (LuhnStatus::Ok, true, 0)
        } else {
            (LuhnStatus::ChecksumMismatch, false, rem)
        }
    };

    Ok(SpecOutput {
        payload_status,
        check_digit,
        with_check_digit,
        with_check_digit_valid,
        candidate_status,
        candidate_valid,
        candidate_sum_mod10,
    })
}

/// Parses raw JSON strictly (canonical unsigned integers, exact keys) and evaluates it.
///
/// # Errors
///
/// Returns an error string if raw JSON uses non-canonical integer tokens, unknown or missing keys,
/// or out-of-range integer values above [`MAX_SAFE_INT`].
pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
