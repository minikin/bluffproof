//! Last-Writer-Wins Register CRDT matching `specs/21-lww-register.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{MAX_SAFE_INT, WireError, deserialize_safe_u64, from_json_strict};

pub const SPEC_SLUG: &str = "lww-register";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum LwwOpKind {
    Write,
    Merge,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct RegisterState {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub value: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub timestamp: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub node_id: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct LwwOp {
    pub op: LwwOpKind,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub value: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub timestamp: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub node_id: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum StepOutcome {
    Applied,
    Ignored,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct LwwStep {
    pub op: LwwOpKind,
    pub outcome: StepOutcome,
    pub state: RegisterState,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    pub initial: RegisterState,
    pub operations: Vec<LwwOp>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    pub final_state: RegisterState,
    pub steps: Vec<LwwStep>,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub applied_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub ignored_count: u64,
}

fn check_safe_field(field: &str, val: u64) -> Result<(), WireError> {
    if val > MAX_SAFE_INT {
        return Err(WireError::Range(format!(
            "field '{field}' value {val} exceeds MAX_SAFE_INT ({MAX_SAFE_INT})"
        )));
    }
    Ok(())
}

fn check_safe_state(ctx: &str, state: RegisterState) -> Result<(), WireError> {
    check_safe_field(&format!("{ctx}.value"), state.value)?;
    check_safe_field(&format!("{ctx}.timestamp"), state.timestamp)?;
    check_safe_field(&format!("{ctx}.nodeId"), state.node_id)?;
    Ok(())
}

#[must_use]
pub const fn rank_gt(a: RegisterState, b: RegisterState) -> bool {
    a.timestamp > b.timestamp
        || (a.timestamp == b.timestamp
            && (a.node_id > b.node_id || (a.node_id == b.node_id && a.value > b.value)))
}

#[must_use]
pub const fn merge(a: RegisterState, b: RegisterState) -> RegisterState {
    if rank_gt(b, a) { b } else { a }
}

#[must_use]
pub const fn step(state: RegisterState, op: LwwOp) -> (RegisterState, LwwStep) {
    let candidate = RegisterState {
        value: op.value,
        timestamp: op.timestamp,
        node_id: op.node_id,
    };
    if rank_gt(candidate, state) {
        (
            candidate,
            LwwStep {
                op: op.op,
                outcome: StepOutcome::Applied,
                state: candidate,
            },
        )
    } else {
        (
            state,
            LwwStep {
                op: op.op,
                outcome: StepOutcome::Ignored,
                state,
            },
        )
    }
}

pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    check_safe_state("initial", input.initial)?;
    for (idx, op) in input.operations.iter().enumerate() {
        check_safe_field(&format!("operations[{idx}].value"), op.value)?;
        check_safe_field(&format!("operations[{idx}].timestamp"), op.timestamp)?;
        check_safe_field(&format!("operations[{idx}].nodeId"), op.node_id)?;
    }

    let mut state = input.initial;
    let mut steps = Vec::with_capacity(input.operations.len());
    let mut applied_count = 0_u64;
    let mut ignored_count = 0_u64;

    for &op in &input.operations {
        let (next_state, record) = step(state, op);
        state = next_state;
        match record.outcome {
            StepOutcome::Applied => applied_count += 1,
            StepOutcome::Ignored => ignored_count += 1,
        }
        steps.push(record);
    }

    Ok(SpecOutput {
        final_state: state,
        steps,
        applied_count,
        ignored_count,
    })
}

pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
