//! State-based Grow-Only Counter CRDT matching `specs/19-g-counter.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{
    MAX_SAFE_INT, WireError, deserialize_safe_u64, deserialize_safe_u64_vec, from_json_strict,
};

pub const SPEC_SLUG: &str = "g-counter";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum CounterOpKind {
    Increment,
    Merge,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct CounterOp {
    pub op: CounterOpKind,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub replica: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub delta: u64,
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub peer: Vec<u64>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum StepOutcome {
    Applied,
    Rejected,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct CounterStep {
    pub op: CounterOpKind,
    pub outcome: StepOutcome,
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub state: Vec<u64>,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub value: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub initial: Vec<u64>,
    pub operations: Vec<CounterOp>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub final_state: Vec<u64>,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub final_value: u64,
    pub steps: Vec<CounterStep>,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub applied_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub rejected_count: u64,
}

fn check_safe_slice(ctx: &str, values: &[u64]) -> Result<(), WireError> {
    for (idx, &val) in values.iter().enumerate() {
        if val > MAX_SAFE_INT {
            return Err(WireError::Range(format!(
                "field '{ctx}[{idx}]' value {val} exceeds MAX_SAFE_INT ({MAX_SAFE_INT})"
            )));
        }
    }
    Ok(())
}

fn check_safe_field(field: &str, val: u64) -> Result<(), WireError> {
    if val > MAX_SAFE_INT {
        return Err(WireError::Range(format!(
            "field '{field}' value {val} exceeds MAX_SAFE_INT ({MAX_SAFE_INT})"
        )));
    }
    Ok(())
}

#[must_use]
pub fn merge(a: &[u64], b: &[u64]) -> Vec<u64> {
    let len = a.len().max(b.len());
    let mut out = Vec::with_capacity(len);
    for i in 0..len {
        let va = a.get(i).copied().unwrap_or(0);
        let vb = b.get(i).copied().unwrap_or(0);
        out.push(va.max(vb));
    }
    out
}

#[must_use]
pub fn value(state: &[u64]) -> u64 {
    let mut total = 0_u128;
    let cap = u128::from(MAX_SAFE_INT);
    for &entry in state {
        total = total.saturating_add(u128::from(entry));
        if total >= cap {
            return MAX_SAFE_INT;
        }
    }
    u64::try_from(total).unwrap_or(MAX_SAFE_INT)
}

#[must_use]
pub fn step(mut state: Vec<u64>, op: &CounterOp) -> (Vec<u64>, CounterStep) {
    match op.op {
        CounterOpKind::Increment => {
            if let Ok(idx) = usize::try_from(op.replica)
                && let Some(slot) = state.get_mut(idx)
            {
                let sum = u128::from(*slot) + u128::from(op.delta);
                let cap = u128::from(MAX_SAFE_INT);
                *slot = u64::try_from(sum.min(cap)).unwrap_or(MAX_SAFE_INT);
                let val = value(&state);
                let record = CounterStep {
                    op: op.op,
                    outcome: StepOutcome::Applied,
                    state: state.clone(),
                    value: val,
                };
                (state, record)
            } else {
                let val = value(&state);
                let record = CounterStep {
                    op: op.op,
                    outcome: StepOutcome::Rejected,
                    state: state.clone(),
                    value: val,
                };
                (state, record)
            }
        }
        CounterOpKind::Merge => {
            let next_state = merge(&state, &op.peer);
            let val = value(&next_state);
            let record = CounterStep {
                op: op.op,
                outcome: StepOutcome::Applied,
                state: next_state.clone(),
                value: val,
            };
            (next_state, record)
        }
    }
}

pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    check_safe_slice("initial", &input.initial)?;
    for (idx, op) in input.operations.iter().enumerate() {
        check_safe_field(&format!("operations[{idx}].replica"), op.replica)?;
        check_safe_field(&format!("operations[{idx}].delta"), op.delta)?;
        check_safe_slice(&format!("operations[{idx}].peer"), &op.peer)?;
    }

    let mut state = input.initial.clone();
    let mut steps = Vec::with_capacity(input.operations.len());
    let mut applied_count = 0_u64;
    let mut rejected_count = 0_u64;

    for op in &input.operations {
        let (next_state, record) = step(state, op);
        state = next_state;
        match record.outcome {
            StepOutcome::Applied => applied_count += 1,
            StepOutcome::Rejected => rejected_count += 1,
        }
        steps.push(record);
    }

    let final_value = value(&state);
    Ok(SpecOutput {
        final_state: state,
        final_value,
        steps,
        applied_count,
        rejected_count,
    })
}

pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
