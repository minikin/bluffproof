//! Bounded FIFO ring buffer matching `specs/30-ring-buffer.md`.

use std::collections::VecDeque;

use serde::{Deserialize, Serialize};

use crate::wire::{
    MAX_SAFE_INT, WireError, deserialize_safe_u64, deserialize_safe_u64_vec, from_json_strict,
};

pub const SPEC_SLUG: &str = "ring-buffer";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum OpKind {
    Push,
    PushOverwrite,
    Pop,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct RingOp {
    pub kind: OpKind,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub value: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum StepOutcome {
    Pushed,
    Overwritten,
    Popped,
    RejectedFull,
    RejectedEmpty,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct StepRecord {
    pub kind: OpKind,
    pub outcome: StepOutcome,
    pub has_value: bool,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub value: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub len: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub capacity: u64,
    pub ops: Vec<RingOp>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub final_items: Vec<u64>,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub final_len: u64,
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub popped_values: Vec<u64>,
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub dropped_values: Vec<u64>,
    pub steps: Vec<StepRecord>,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub pushed_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub overwritten_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub popped_count: u64,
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

pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
