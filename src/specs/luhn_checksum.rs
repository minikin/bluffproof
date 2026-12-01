//! ISO/IEC 7812 Luhn mod-10 check-digit generator and validator matching `specs/31-luhn-checksum.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{
    MAX_SAFE_INT, WireError, deserialize_safe_u64, deserialize_safe_u64_vec, from_json_strict,
};

pub const SPEC_SLUG: &str = "luhn-checksum";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum LuhnStatus {
    Ok,
    EmptyInput,
    DigitOutOfRange,
    ChecksumMismatch,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub payload: Vec<u64>,
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub candidate: Vec<u64>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    pub payload_status: LuhnStatus,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub check_digit: u64,
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub with_check_digit: Vec<u64>,
    pub with_check_digit_valid: bool,
    pub candidate_status: LuhnStatus,
    pub candidate_valid: bool,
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

#[must_use]
pub fn luhn_sum(digits: &[u64]) -> u128 {
    luhn_sum_rev(digits, false)
}

#[must_use]
pub fn compute_check_digit(payload: &[u64]) -> u64 {
    let rem = u64::try_from(luhn_sum_rev(payload, true) % 10).unwrap_or(0);
    (10 - rem) % 10
}

#[must_use]
pub fn is_valid_luhn(digits: &[u64]) -> bool {
    !digits.is_empty() && all_digits(digits) && luhn_sum(digits).is_multiple_of(10)
}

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

pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
