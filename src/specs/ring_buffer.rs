//! Bounded FIFO ring buffer matching `specs/30-ring-buffer.md`.

use std::collections::VecDeque;

use serde::{Deserialize, Serialize};

use crate::wire::{
    MAX_SAFE_INT, WireError, deserialize_safe_u64, deserialize_safe_u64_vec, from_json_strict,
};

/// Canonical kebab-case specification identifier.
pub const SPEC_SLUG: &str = "ring-buffer";

/// Operation kind applied to the bounded FIFO ring buffer.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum OpKind {
    /// Append `value` if `len < capacity`; otherwise reject as full.
    Push,
    /// Append `value`, dropping the oldest item if full when `capacity > 0`.
    PushOverwrite,
    /// Remove and return the oldest item in FIFO order.
    Pop,
}

/// Single operation submitted to the ring buffer.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct RingOp {
    /// Operation variant.
    pub kind: OpKind,
    /// Element value for `Push` and `PushOverwrite` (ignored by `Pop`).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub value: u64,
}

/// Outcome recorded for each simulated [`RingOp`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum StepOutcome {
    /// Element appended without eviction.
    Pushed,
    /// Oldest element was evicted to admit the new element.
    Overwritten,
    /// Oldest element was removed and returned by `Pop`.
    Popped,
    /// Write rejected because the buffer was full (or `capacity == 0`).
    RejectedFull,
    /// `Pop` rejected because the buffer was empty.
    RejectedEmpty,
}

/// Per-operation evaluation trace record.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct StepRecord {
    /// Input operation kind.
    pub kind: OpKind,
    /// Resulting step outcome.
    pub outcome: StepOutcome,
    /// Whether `value` carries a popped or evicted element (`true` for `Popped` and `Overwritten`).
    pub has_value: bool,
    /// Popped or evicted value when `has_value` is `true`, otherwise `0`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub value: u64,
    /// Buffer length immediately after executing this operation.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub len: u64,
}

/// Top-level input payload accepted by [`evaluate`] and [`evaluate_wire`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    /// Maximum number of elements retained in the buffer.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub capacity: u64,
    /// Ordered sequence of operations to evaluate.
    pub ops: Vec<RingOp>,
}

/// Top-level output emitted by [`evaluate`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    /// Final buffered elements in FIFO order (oldest first).
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub final_items: Vec<u64>,
    /// Final element count (`final_items.len()`).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub final_len: u64,
    /// Values removed by successful `Pop` operations in chronological order.
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub popped_values: Vec<u64>,
    /// Oldest values evicted by `PushOverwrite` when full, in chronological order.
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub dropped_values: Vec<u64>,
    /// Per-operation step trace in input order.
    pub steps: Vec<StepRecord>,
    /// Number of operations ending with [`StepOutcome::Pushed`].
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub pushed_count: u64,
    /// Number of operations ending with [`StepOutcome::Overwritten`].
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub overwritten_count: u64,
    /// Number of operations ending with [`StepOutcome::Popped`].
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub popped_count: u64,
    /// Number of operations ending with `RejectedFull` or `RejectedEmpty`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub rejected_count: u64,
}

fn check_safe_field(field: &str, value: u64) -> Result<(), WireError> {
    if value > MAX_SAFE_INT {
        return Err(WireError::Range(format!(
            "field '{field}' value {value} exceeds MAX_SAFE_INT ({MAX_SAFE_INT})"
        )));
    }
    Ok(())
}

fn make_record(
    kind: OpKind,
    outcome: StepOutcome,
    has_value: bool,
    value: u64,
    len: usize,
) -> StepRecord {
    StepRecord {
        kind,
        outcome,
        has_value,
        value,
        len: u64::try_from(len).unwrap_or(MAX_SAFE_INT),
    }
}

fn step_op(
    capacity: u64,
    queue: &mut VecDeque<u64>,
    op: RingOp,
    popped_values: &mut Vec<u64>,
    dropped_values: &mut Vec<u64>,
) -> StepRecord {
    let cur_len = u64::try_from(queue.len()).unwrap_or(u64::MAX);
    match op.kind {
        OpKind::Push => {
            if cur_len < capacity {
                queue.push_back(op.value);
                make_record(op.kind, StepOutcome::Pushed, false, 0, queue.len())
            } else {
                make_record(op.kind, StepOutcome::RejectedFull, false, 0, queue.len())
            }
        }
        OpKind::PushOverwrite => {
            if capacity == 0 {
                make_record(op.kind, StepOutcome::RejectedFull, false, 0, queue.len())
            } else if cur_len < capacity {
                queue.push_back(op.value);
                make_record(op.kind, StepOutcome::Pushed, false, 0, queue.len())
            } else if let Some(oldest) = queue.pop_front() {
                queue.push_back(op.value);
                dropped_values.push(oldest);
                make_record(op.kind, StepOutcome::Overwritten, true, oldest, queue.len())
            } else {
                make_record(op.kind, StepOutcome::RejectedFull, false, 0, 0)
            }
        }
        OpKind::Pop => {
            if let Some(oldest) = queue.pop_front() {
                popped_values.push(oldest);
                make_record(op.kind, StepOutcome::Popped, true, oldest, queue.len())
            } else {
                make_record(op.kind, StepOutcome::RejectedEmpty, false, 0, 0)
            }
        }
    }
}

/// Evaluates a bounded FIFO ring buffer operation sequence after validating safe-integer bounds.
///
/// # Errors
///
/// Returns an error string if `capacity` or any operation `value` exceeds [`MAX_SAFE_INT`].
pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    check_safe_field("payload.capacity", input.capacity)?;
    for (idx, op) in input.ops.iter().enumerate() {
        check_safe_field(&format!("ops[{idx}].value"), op.value)?;
    }

    let mut queue: VecDeque<u64> = VecDeque::new();
    let mut popped_values: Vec<u64> = Vec::new();
    let mut dropped_values: Vec<u64> = Vec::new();
    let mut steps: Vec<StepRecord> = Vec::with_capacity(input.ops.len());
    let mut pushed_count = 0_u64;
    let mut overwritten_count = 0_u64;
    let mut popped_count = 0_u64;
    let mut rejected_count = 0_u64;

    for &op in &input.ops {
        let record = step_op(
            input.capacity,
            &mut queue,
            op,
            &mut popped_values,
            &mut dropped_values,
        );
        match record.outcome {
            StepOutcome::Pushed => pushed_count += 1,
            StepOutcome::Overwritten => overwritten_count += 1,
            StepOutcome::Popped => popped_count += 1,
            StepOutcome::RejectedFull | StepOutcome::RejectedEmpty => rejected_count += 1,
        }
        steps.push(record);
    }

    let final_items: Vec<u64> = queue.into_iter().collect();
    let final_len = u64::try_from(final_items.len()).unwrap_or(MAX_SAFE_INT);

    Ok(SpecOutput {
        final_items,
        final_len,
        popped_values,
        dropped_values,
        steps,
        pushed_count,
        overwritten_count,
        popped_count,
        rejected_count,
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
