//! RFC 3629 UTF-8 validator and scalar codepoint decoder matching `specs/10-utf8-validator.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{
    MAX_SAFE_INT, WireError, deserialize_safe_u64, deserialize_safe_u64_vec, from_json_strict,
};

/// Canonical kebab-case specification identifier.
pub const SPEC_SLUG: &str = "utf8-validator";

/// Classification of RFC 3629 UTF-8 validation outcomes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum ValidationStatus {
    /// Entire byte sequence is valid UTF-8.
    Valid,
    /// At least one input value exceeded `255`.
    ByteOutOfRange,
    /// Continuation byte (`0x80 ..= 0xBF`) appeared where a lead byte was expected.
    UnexpectedContinuation,
    /// Lead byte fell in `0xF8 ..= 0xFF`.
    InvalidLeadByte,
    /// Input ended before all continuation bytes of a multi-byte sequence arrived.
    TruncatedSequence,
    /// Continuation position contained a byte outside `0x80 ..= 0xBF`.
    NonContinuationByte,
    /// Multi-byte encoding did not use the minimal RFC 3629 representation.
    OverlongEncoding,
    /// Three-byte sequence decoded into UTF-16 surrogate range `U+D800 ..= U+DFFF`.
    SurrogateCodepoint,
    /// Four-byte sequence decoded above `U+10FFFF`.
    CodepointOutOfRange,
}

/// Wire input payload holding an array of candidate octets.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    /// Candidate byte sequence encoded as safe unsigned integers.
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub bytes: Vec<u64>,
}

/// Wire output payload returned by [`evaluate`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    /// Whether `input.bytes` is valid RFC 3629 UTF-8.
    pub valid: bool,
    /// Decoded scalar Unicode codepoints when `valid` is `true`, otherwise empty.
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub codepoints: Vec<u64>,
    /// Detailed validation status.
    pub status: ValidationStatus,
    /// Total bytes consumed before termination or failure.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub consumed_bytes: u64,
    /// Zero-based index of the offending byte on failure, or `0` when valid.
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

/// Validates and decodes an RFC 3629 UTF-8 octet slice into Unicode scalar codepoints.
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

/// Evaluates a [`SpecInput`] after checking all byte elements satisfy [`MAX_SAFE_INT`].
///
/// # Errors
///
/// Returns an explanatory string if any element of `input.bytes` exceeds [`MAX_SAFE_INT`].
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

/// Parses raw strict unsigned JSON, evaluates [`SpecInput`], and returns serialized JSON output.
///
/// # Errors
///
/// Returns an error string if the raw JSON violates strict unsigned integer syntax, uses
/// unknown or missing keys, or contains values exceeding [`MAX_SAFE_INT`].
pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
