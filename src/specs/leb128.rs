//! DWARF canonical unsigned LEB128 codec matching `specs/09-leb128.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{
    MAX_SAFE_INT, WireError, deserialize_safe_u64, deserialize_safe_u64_vec, from_json_strict,
};

pub const SPEC_SLUG: &str = "leb128";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum DecodeStatus {
    Ok,
    EmptyInput,
    ByteOutOfRange,
    Truncated,
    TrailingBytes,
    OverlongEncoding,
    ValueOverflow,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub value: u64,
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub bytes: Vec<u64>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub encoded_bytes: Vec<u64>,
    pub decoded_valid: bool,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub decoded_value: u64,
    pub decode_status: DecodeStatus,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub round_trip_value: u64,
    pub round_trip_ok: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DecodeResult {
    pub valid: bool,
    pub value: u64,
    pub status: DecodeStatus,
}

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

pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
