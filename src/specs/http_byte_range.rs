//! RFC 9110 single byte-range parser and resolver matching `specs/32-http-byte-range.md` and `Specs.HttpByteRange`.

use serde::{Deserialize, Serialize};

use crate::wire::{MAX_SAFE_INT, WireError, deserialize_safe_u64, from_json_strict};

/// Canonical specification slug.
pub const SPEC_SLUG: &str = "http-byte-range";

/// Syntactic form of an RFC 9110 single byte-range specifier.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum RangeKind {
    /// Explicit inclusive byte bounds `start-end`.
    Bounds,
    /// Suffix byte count `-end` (`start` is ignored).
    Suffix,
    /// Open-ended range `start-` (`end` is ignored).
    Open,
}

/// Input parameters for single byte-range resolution.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    /// Total length of the selected representation in bytes.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub entity_len: u64,
    /// Syntactic kind of byte-range specifier.
    pub kind: RangeKind,
    /// First byte position for `bounds` and `open` ranges.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub start: u64,
    /// Inclusive last byte position for `bounds`, or suffix byte count for `suffix`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub end: u64,
}

/// Resolution status of a single byte-range specifier.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum RangeStatus {
    /// The range resolved to a non-empty inclusive byte slice within `0 .. entityLen - 1`.
    Satisfiable,
    /// The range could not be satisfied against the representation.
    Unsatisfiable,
}

/// Detailed cause when [`RangeStatus::Unsatisfiable`] is returned.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum UnsatisfiableReason {
    /// The range was satisfiable.
    None,
    /// The representation is empty (`entityLen == 0`).
    EmptyEntity,
    /// Explicit `bounds` had `start > end`.
    InvertedBounds,
    /// `start` met or exceeded `entityLen`.
    StartOutOfRange,
    /// Suffix length `end` was `0`.
    ZeroSuffix,
}

/// Resolved byte-range bounds and metadata.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    /// Overall satisfiability status.
    pub status: RangeStatus,
    /// Boolean mirror of `status == RangeStatus::Satisfiable`.
    pub satisfiable: bool,
    /// Failure classification, or `UnsatisfiableReason::None` when satisfiable.
    pub reason: UnsatisfiableReason,
    /// Inclusive zero-based start offset when satisfiable, otherwise `0`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub resolved_start: u64,
    /// Inclusive zero-based end offset when satisfiable, otherwise `0`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub resolved_end: u64,
    /// Resolved byte count `resolved_end - resolved_start + 1` when satisfiable, otherwise `0`.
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

/// Resolves a single RFC 9110 byte-range specifier after validating safe-integer bounds.
///
/// # Errors
///
/// Returns an explanatory message if any numeric field in `input` exceeds [`MAX_SAFE_INT`].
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

/// Validates strict unsigned JSON tokens, parses [`SpecInput`], and evaluates it to JSON.
///
/// # Errors
///
/// Returns an explanatory message on non-canonical numbers, unknown or missing keys, type
/// mismatches, or integers exceeding [`MAX_SAFE_INT`].
pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
