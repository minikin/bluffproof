//! DWARF canonical unsigned LEB128 codec matching `specs/09-leb128.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{
    MAX_SAFE_INT, WireError, deserialize_safe_u64, deserialize_safe_u64_vec, from_json_strict,
};

/// Canonical kebab-case specification identifier.
pub const SPEC_SLUG: &str = "leb128";

/// Classification of canonical ULEB128 decoding outcomes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum DecodeStatus {
    /// Canonical encoding decoded within `0 ..= MAX_SAFE_INT`.
    Ok,
    /// Input byte array was empty.
    EmptyInput,
    /// At least one element exceeded `255`.
    ByteOutOfRange,
    /// Sequence ended while the continuation bit was set.
    Truncated,
    /// Extra elements appeared after the first terminating octet.
    TrailingBytes,
    /// Multi-byte sequence ended with a zero payload terminator.
    OverlongEncoding,
    /// Canonical sequence decoded to a value above [`MAX_SAFE_INT`].
    ValueOverflow,
}

/// Wire input payload containing an integer to encode and a byte array to decode.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    /// Safe unsigned integer to encode and round-trip.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub value: u64,
    /// Candidate octet list to validate and decode.
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub bytes: Vec<u64>,
}

/// Wire output payload returned by [`evaluate`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    /// Canonical unsigned LEB128 octets for `input.value`.
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub encoded_bytes: Vec<u64>,
    /// Whether `input.bytes` formed a canonical safe-integer ULEB128 sequence.
    pub decoded_valid: bool,
    /// Decoded value when `decoded_valid` is `true`, otherwise `0`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub decoded_value: u64,
    /// Exact decode classification for `input.bytes`.
    pub decode_status: DecodeStatus,
    /// Value decoded back from `encoded_bytes`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub round_trip_value: u64,
    /// Whether `decode(encode(input.value))` succeeded and matched `input.value`.
    pub round_trip_ok: bool,
}

/// Internal result returned by [`decode_bytes`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DecodeResult {
    /// Whether decoding succeeded.
    pub valid: bool,
    /// Decoded safe integer on success, or `0` on failure.
    pub value: u64,
    /// Detailed decode status.
    pub status: DecodeStatus,
}

/// Encodes a safe unsigned integer into canonical ULEB128 octets (`0 ..= 255`).
#[must_use]
pub fn encode_u64(mut value: u64) -> Vec<u64> {
    let mut out = Vec::with_capacity(8);
    loop {
        if value < 128 {
            out.push(value);
            break;
        }
        out.push((value % 128) + 128);
        value /= 128;
    }
    out
}

fn check_structure(bytes: &[u64]) -> DecodeStatus {
    let mut prev_has_cont = false;
    for (idx, &byte) in bytes.iter().enumerate() {
        if byte < 128 {
            if idx + 1 < bytes.len() {
                return DecodeStatus::TrailingBytes;
            }
            if prev_has_cont && byte == 0 {
                return DecodeStatus::OverlongEncoding;
            }
            return DecodeStatus::Ok;
        }
        prev_has_cont = true;
    }
    DecodeStatus::Truncated
}

/// Validates and decodes a canonical ULEB128 octet sequence bounded by [`MAX_SAFE_INT`].
#[must_use]
pub fn decode_bytes(bytes: &[u64]) -> DecodeResult {
    if bytes.is_empty() {
        return DecodeResult {
            valid: false,
            value: 0,
            status: DecodeStatus::EmptyInput,
        };
    }
    if bytes.iter().any(|&b| b > 255) {
        return DecodeResult {
            valid: false,
            value: 0,
            status: DecodeStatus::ByteOutOfRange,
        };
    }
    let status = check_structure(bytes);
    if status != DecodeStatus::Ok {
        return DecodeResult {
            valid: false,
            value: 0,
            status,
        };
    }
    if bytes.len() > 8 {
        return DecodeResult {
            valid: false,
            value: 0,
            status: DecodeStatus::ValueOverflow,
        };
    }

    let mut pow = 1_u128;
    let mut acc = 0_u128;
    for &byte in bytes {
        acc += u128::from(byte % 128) * pow;
        pow *= 128;
    }
    match u64::try_from(acc) {
        Ok(val) if val <= MAX_SAFE_INT => DecodeResult {
            valid: true,
            value: val,
            status: DecodeStatus::Ok,
        },
        _ => DecodeResult {
            valid: false,
            value: 0,
            status: DecodeStatus::ValueOverflow,
        },
    }
}

/// Evaluates a [`SpecInput`] after checking all integers satisfy [`MAX_SAFE_INT`].
///
/// # Errors
///
/// Returns an explanatory string if `input.value` or any element of `input.bytes` exceeds
/// [`MAX_SAFE_INT`].
pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    if input.value > MAX_SAFE_INT {
        return Err(WireError::Range(format!(
            "field 'value' value {} exceeds MAX_SAFE_INT ({MAX_SAFE_INT})",
            input.value
        )));
    }
    for (idx, &byte) in input.bytes.iter().enumerate() {
        if byte > MAX_SAFE_INT {
            return Err(WireError::Range(format!(
                "field 'bytes[{idx}]' value {byte} exceeds MAX_SAFE_INT ({MAX_SAFE_INT})"
            )));
        }
    }

    let encoded_bytes = encode_u64(input.value);
    let dec = decode_bytes(&input.bytes);
    let rt = decode_bytes(&encoded_bytes);
    Ok(SpecOutput {
        encoded_bytes,
        decoded_valid: dec.valid,
        decoded_value: dec.value,
        decode_status: dec.status,
        round_trip_value: rt.value,
        round_trip_ok: rt.valid && rt.value == input.value,
    })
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
