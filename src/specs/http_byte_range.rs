//! RFC 9110 single byte-range parser and resolver matching `specs/32-http-byte-range.md` and `Specs.HttpByteRange`.

use serde::{Deserialize, Serialize};

use crate::wire::{MAX_SAFE_INT, WireError, deserialize_safe_u64, from_json_strict};

pub const SPEC_SLUG: &str = "http-byte-range";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum RangeKind {
    Bounds,
    Suffix,
    Open,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub entity_len: u64,
    pub kind: RangeKind,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub start: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub end: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum RangeStatus {
    Satisfiable,
    Unsatisfiable,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum UnsatisfiableReason {
    None,
    EmptyEntity,
    InvertedBounds,
    StartOutOfRange,
    ZeroSuffix,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    pub status: RangeStatus,
    pub satisfiable: bool,
    pub reason: UnsatisfiableReason,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub resolved_start: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub resolved_end: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub byte_length: u64,
}

fn check_safe_u64(field: &str, value: u64) -> Result<(), WireError> {
    if value > MAX_SAFE_INT {
        return Err(WireError::Range(format!(
            "field '{field}' value {value} exceeds MAX_SAFE_INT ({MAX_SAFE_INT})"
        )));
    }
    Ok(())
}

const fn mk_unsatisfiable(reason: UnsatisfiableReason) -> SpecOutput {
    SpecOutput {
        status: RangeStatus::Unsatisfiable,
        satisfiable: false,
        reason,
        resolved_start: 0,
        resolved_end: 0,
        byte_length: 0,
    }
}

const fn mk_satisfiable(resolved_start: u64, resolved_end: u64) -> SpecOutput {
    SpecOutput {
        status: RangeStatus::Satisfiable,
        satisfiable: true,
        reason: UnsatisfiableReason::None,
        resolved_start,
        resolved_end,
        byte_length: resolved_end - resolved_start + 1,
    }
}

pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    check_safe_u64("payload.entityLen", input.entity_len)?;
    check_safe_u64("payload.start", input.start)?;
    check_safe_u64("payload.end", input.end)?;

    let out = match input.kind {
        RangeKind::Bounds => {
            if input.end < input.start {
                mk_unsatisfiable(UnsatisfiableReason::InvertedBounds)
            } else if input.entity_len == 0 {
                mk_unsatisfiable(UnsatisfiableReason::EmptyEntity)
            } else if input.start >= input.entity_len {
                mk_unsatisfiable(UnsatisfiableReason::StartOutOfRange)
            } else {
                mk_satisfiable(input.start, input.end.min(input.entity_len - 1))
            }
        }
        RangeKind::Suffix => {
            if input.end == 0 {
                mk_unsatisfiable(UnsatisfiableReason::ZeroSuffix)
            } else if input.entity_len == 0 {
                mk_unsatisfiable(UnsatisfiableReason::EmptyEntity)
            } else {
                let resolved_start = input.entity_len.saturating_sub(input.end);
                mk_satisfiable(resolved_start, input.entity_len - 1)
            }
        }
        RangeKind::Open => {
            if input.entity_len == 0 {
                mk_unsatisfiable(UnsatisfiableReason::EmptyEntity)
            } else if input.start >= input.entity_len {
                mk_unsatisfiable(UnsatisfiableReason::StartOutOfRange)
            } else {
                mk_satisfiable(input.start, input.entity_len - 1)
            }
        }
    };
    Ok(out)
}

pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
