//! RFC 3629 UTF-8 validator and scalar codepoint decoder matching `specs/10-utf8-validator.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{
    MAX_SAFE_INT, WireError, deserialize_safe_u64, deserialize_safe_u64_vec, from_json_strict,
};

pub const SPEC_SLUG: &str = "utf8-validator";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum ValidationStatus {
    Valid,
    ByteOutOfRange,
    UnexpectedContinuation,
    InvalidLeadByte,
    TruncatedSequence,
    NonContinuationByte,
    OverlongEncoding,
    SurrogateCodepoint,
    CodepointOutOfRange,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub bytes: Vec<u64>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    pub valid: bool,
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub codepoints: Vec<u64>,
    pub status: ValidationStatus,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub consumed_bytes: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub error_index: u64,
}

const fn is_continuation(byte: u64) -> bool {
    byte >= 0x80 && byte <= 0xBF
}

const fn fail_at(status: ValidationStatus, consumed: usize, err_idx: usize) -> SpecOutput {
    SpecOutput {
        valid: false,
        codepoints: Vec::new(),
        status,
        consumed_bytes: consumed as u64,
        error_index: err_idx as u64,
    }
}

fn decode_two_byte(bytes: &[u64], idx: usize, b0: u64) -> Result<u64, SpecOutput> {
    let Some(&b1) = bytes.get(idx + 1) else {
        return Err(fail_at(ValidationStatus::TruncatedSequence, idx, idx));
    };
    if !is_continuation(b1) {
        return Err(fail_at(ValidationStatus::NonContinuationByte, idx, idx + 1));
    }
    let cp = (b0 - 0xC0) * 64 + (b1 - 0x80);
    if cp < 0x80 {
        return Err(fail_at(ValidationStatus::OverlongEncoding, idx, idx));
    }
    Ok(cp)
}

fn decode_three_byte(bytes: &[u64], idx: usize, b0: u64) -> Result<u64, SpecOutput> {
    let Some(&b1) = bytes.get(idx + 1) else {
        return Err(fail_at(ValidationStatus::TruncatedSequence, idx, idx));
    };
    if !is_continuation(b1) {
        return Err(fail_at(ValidationStatus::NonContinuationByte, idx, idx + 1));
    }
    let Some(&b2) = bytes.get(idx + 2) else {
        return Err(fail_at(ValidationStatus::TruncatedSequence, idx, idx));
    };
    if !is_continuation(b2) {
        return Err(fail_at(ValidationStatus::NonContinuationByte, idx, idx + 2));
    }
    let cp = (b0 - 0xE0) * 4_096 + (b1 - 0x80) * 64 + (b2 - 0x80);
    if cp < 0x800 {
        return Err(fail_at(ValidationStatus::OverlongEncoding, idx, idx));
    }
    if (0xD800..=0xDFFF).contains(&cp) {
        return Err(fail_at(ValidationStatus::SurrogateCodepoint, idx, idx));
    }
    Ok(cp)
}

fn decode_four_byte(bytes: &[u64], idx: usize, b0: u64) -> Result<u64, SpecOutput> {
    let Some(&b1) = bytes.get(idx + 1) else {
        return Err(fail_at(ValidationStatus::TruncatedSequence, idx, idx));
    };
    if !is_continuation(b1) {
        return Err(fail_at(ValidationStatus::NonContinuationByte, idx, idx + 1));
    }
    let Some(&b2) = bytes.get(idx + 2) else {
        return Err(fail_at(ValidationStatus::TruncatedSequence, idx, idx));
    };
    if !is_continuation(b2) {
        return Err(fail_at(ValidationStatus::NonContinuationByte, idx, idx + 2));
    }
    let Some(&b3) = bytes.get(idx + 3) else {
        return Err(fail_at(ValidationStatus::TruncatedSequence, idx, idx));
    };
    if !is_continuation(b3) {
        return Err(fail_at(ValidationStatus::NonContinuationByte, idx, idx + 3));
    }
    let cp = (b0 - 0xF0) * 262_144 + (b1 - 0x80) * 4_096 + (b2 - 0x80) * 64 + (b3 - 0x80);
    if cp < 0x10_000 {
        return Err(fail_at(ValidationStatus::OverlongEncoding, idx, idx));
    }
    if cp > 0x10_FFFF {
        return Err(fail_at(ValidationStatus::CodepointOutOfRange, idx, idx));
    }
    Ok(cp)
}

#[must_use]
pub fn validate_utf8_bytes(bytes: &[u64]) -> SpecOutput {
    for (idx, &byte) in bytes.iter().enumerate() {
        if byte > 255 {
            return fail_at(ValidationStatus::ByteOutOfRange, 0, idx);
        }
    }

    let mut codepoints = Vec::with_capacity(bytes.len());
    let mut idx = 0_usize;
    while let Some(&b0) = bytes.get(idx) {
        if b0 <= 0x7F {
            codepoints.push(b0);
            idx += 1;
        } else if b0 <= 0xBF {
            return fail_at(ValidationStatus::UnexpectedContinuation, idx, idx);
        } else if b0 <= 0xDF {
            match decode_two_byte(bytes, idx, b0) {
                Ok(cp) => {
                    codepoints.push(cp);
                    idx += 2;
                }
                Err(failure) => return failure,
            }
        } else if b0 <= 0xEF {
            match decode_three_byte(bytes, idx, b0) {
                Ok(cp) => {
                    codepoints.push(cp);
                    idx += 3;
                }
                Err(failure) => return failure,
            }
        } else if b0 <= 0xF7 {
            match decode_four_byte(bytes, idx, b0) {
                Ok(cp) => {
                    codepoints.push(cp);
                    idx += 4;
                }
                Err(failure) => return failure,
            }
        } else {
            return fail_at(ValidationStatus::InvalidLeadByte, idx, idx);
        }
    }

    SpecOutput {
        valid: true,
        codepoints,
        status: ValidationStatus::Valid,
        consumed_bytes: bytes.len() as u64,
        error_index: 0,
    }
}

pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    for (idx, &byte) in input.bytes.iter().enumerate() {
        if byte > MAX_SAFE_INT {
            return Err(WireError::Range(format!(
                "field 'bytes[{idx}]' value {byte} exceeds MAX_SAFE_INT ({MAX_SAFE_INT})"
            )));
        }
    }
    Ok(validate_utf8_bytes(&input.bytes))
}

pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
