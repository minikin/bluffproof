//! Half-open interval normalizer and coalescer matching `specs/36-interval-merge.md` and `Specs.IntervalMerge`.

use serde::{Deserialize, Serialize};

use crate::wire::{MAX_SAFE_INT, WireError, deserialize_safe_u64, from_json_strict};

/// Canonical specification slug.
pub const SPEC_SLUG: &str = "interval-merge";

/// Half-open integer interval `[start, stop)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Interval {
    /// Inclusive lower bound.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub start: u64,
    /// Exclusive upper bound.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub stop: u64,
}

/// Top-level input for half-open interval normalization and merging.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    /// Unsorted, possibly empty or overlapping input intervals.
    pub intervals: Vec<Interval>,
}

/// Top-level output emitted by [`evaluate`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    /// Strictly disjoint sorted intervals covering the exact input union.
    pub merged: Vec<Interval>,
    /// Number of input intervals.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub input_count: u64,
    /// Number of non-empty valid input intervals (`start < stop`).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub kept_count: u64,
    /// Number of discarded empty or inverted intervals (`stop <= start`).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub dropped_count: u64,
    /// Number of output intervals (`merged.len()`).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub merged_count: u64,
    /// Sum of `stop - start` across all `merged` intervals.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub total_covered: u64,
}

fn check_safe_u64(field: &str, value: u64) -> Result<(), WireError> {
    if value > MAX_SAFE_INT {
        return Err(WireError::Range(format!(
            "field '{field}' value {value} exceeds MAX_SAFE_INT ({MAX_SAFE_INT})"
        )));
    }
    Ok(())
}

fn validate_input(input: &SpecInput) -> Result<(), WireError> {
    let len_u64 = u64::try_from(input.intervals.len())
        .map_err(|_| WireError::Range(String::from("intervals length exceeds u64")))?;
    check_safe_u64("inputCount", len_u64)?;
    for (idx, iv) in input.intervals.iter().enumerate() {
        check_safe_u64(&format!("intervals[{idx}].start"), iv.start)?;
        check_safe_u64(&format!("intervals[{idx}].stop"), iv.stop)?;
    }
    Ok(())
}

/// Filters valid intervals (`start < stop`), sorts by `(start, stop)`, and coalesces overlaps or adjacency.
#[must_use]
pub fn normalize_intervals(intervals: &[Interval]) -> (Vec<Interval>, usize) {
    let mut valid: Vec<Interval> = intervals
        .iter()
        .copied()
        .filter(|iv| iv.start < iv.stop)
        .collect();
    let kept = valid.len();
    valid.sort_unstable_by_key(|iv| (iv.start, iv.stop));

    let mut merged: Vec<Interval> = Vec::with_capacity(valid.len());
    for iv in valid {
        if let Some(last) = merged.last_mut()
            && iv.start <= last.stop
        {
            last.stop = last.stop.max(iv.stop);
        } else {
            merged.push(iv);
        }
    }
    (merged, kept)
}

/// Evaluates a [`SpecInput`] interval collection after validating safe-integer bounds.
///
/// # Errors
///
/// Returns an error message if any interval endpoint or count exceeds [`MAX_SAFE_INT`].
pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    validate_input(input)?;
    let input_count = u64::try_from(input.intervals.len())
        .map_err(|_| WireError::Range(String::from("inputCount exceeds u64")))?;
    let (merged, kept) = normalize_intervals(&input.intervals);
    let kept_count =
        u64::try_from(kept).map_err(|_| WireError::Range(String::from("keptCount exceeds u64")))?;
    let dropped_count = input_count - kept_count;
    let merged_count = u64::try_from(merged.len())
        .map_err(|_| WireError::Range(String::from("mergedCount exceeds u64")))?;

    let mut total = 0_u128;
    for iv in &merged {
        total += u128::from(iv.stop - iv.start);
    }
    let total_covered = u64::try_from(total)
        .map_err(|_| WireError::Range(String::from("totalCovered exceeds u64")))?;
    check_safe_u64("totalCovered", total_covered)?;

    Ok(SpecOutput {
        merged,
        input_count,
        kept_count,
        dropped_count,
        merged_count,
        total_covered,
    })
}

/// Validates strict unsigned JSON tokens, parses [`SpecInput`], and evaluates it to JSON.
///
/// # Errors
///
/// Returns an error message on non-canonical numeric tokens, unknown or missing keys, type
/// mismatches, or integers exceeding [`MAX_SAFE_INT`].
pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
