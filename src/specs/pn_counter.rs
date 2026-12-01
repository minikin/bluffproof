//! State-based Positive-Negative Counter CRDT matching `specs/20-pn-counter.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{
    MAX_SAFE_INT, WireError, deserialize_safe_u64, deserialize_safe_u64_vec, from_json_strict,
};

pub const SPEC_SLUG: &str = "pn-counter";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum PnOpKind {
    Increment,
    Decrement,
    Merge,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct PnState {
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub p: Vec<u64>,
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub n: Vec<u64>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct PnOp {
    pub op: PnOpKind,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub replica: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub delta: u64,
    pub peer: PnState,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum StepOutcome {
    Applied,
    Rejected,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct PnStep {
    pub op: PnOpKind,
    pub outcome: StepOutcome,
    pub state: PnState,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub pos_sum: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub neg_sum: u64,
    pub is_negative: bool,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub magnitude: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    pub initial: PnState,
    pub operations: Vec<PnOp>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    pub final_state: PnState,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub pos_sum: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub neg_sum: u64,
    pub is_negative: bool,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub magnitude: u64,
    pub steps: Vec<PnStep>,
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

fn check_safe_state(ctx: &str, state: &PnState) -> Result<(), WireError> {
    check_safe_slice(&format!("{ctx}.p"), &state.p)?;
    check_safe_slice(&format!("{ctx}.n"), &state.n)?;
    Ok(())
}

#[must_use]
pub fn merge_vec(a: &[u64], b: &[u64]) -> Vec<u64> {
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
pub fn merge_state(a: &PnState, b: &PnState) -> PnState {
    PnState {
        p: merge_vec(&a.p, &b.p),
        n: merge_vec(&a.n, &b.n),
    }
}

#[must_use]
pub fn clamped_sum(vec: &[u64]) -> u64 {
    let mut total = 0_u128;
    let cap = u128::from(MAX_SAFE_INT);
    for &entry in vec {
        total = total.saturating_add(u128::from(entry));
        if total >= cap {
            return MAX_SAFE_INT;
        }
    }
    u64::try_from(total).unwrap_or(MAX_SAFE_INT)
}

fn view_state(state: &PnState) -> (u64, u64, bool, u64) {
    let pos_sum = clamped_sum(&state.p);
    let neg_sum = clamped_sum(&state.n);
    if neg_sum > pos_sum {
        (pos_sum, neg_sum, true, neg_sum - pos_sum)
    } else {
        (pos_sum, neg_sum, false, pos_sum - neg_sum)
    }
}

fn increment_slot(vec: &mut [u64], replica: u64, delta: u64) -> bool {
    if let Ok(idx) = usize::try_from(replica)
        && let Some(slot) = vec.get_mut(idx)
    {
        let sum = u128::from(*slot) + u128::from(delta);
        let cap = u128::from(MAX_SAFE_INT);
        *slot = u64::try_from(sum.min(cap)).unwrap_or(MAX_SAFE_INT);
        true
    } else {
        false
    }
}

fn make_step(op: PnOpKind, outcome: StepOutcome, state: PnState) -> PnStep {
    let (pos_sum, neg_sum, is_negative, magnitude) = view_state(&state);
    PnStep {
        op,
        outcome,
        state,
        pos_sum,
        neg_sum,
        is_negative,
        magnitude,
    }
}

#[must_use]
pub fn step(mut state: PnState, op: &PnOp) -> (PnState, PnStep) {
    match op.op {
        PnOpKind::Increment => {
            let outcome = if increment_slot(&mut state.p, op.replica, op.delta) {
                StepOutcome::Applied
            } else {
                StepOutcome::Rejected
            };
            let record = make_step(op.op, outcome, state.clone());
            (state, record)
        }
        PnOpKind::Decrement => {
            let outcome = if increment_slot(&mut state.n, op.replica, op.delta) {
                StepOutcome::Applied
            } else {
                StepOutcome::Rejected
            };
            let record = make_step(op.op, outcome, state.clone());
            (state, record)
        }
        PnOpKind::Merge => {
            let next_state = merge_state(&state, &op.peer);
            let record = make_step(op.op, StepOutcome::Applied, next_state.clone());
            (next_state, record)
        }
    }
}

pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    check_safe_state("initial", &input.initial)?;
    for (idx, op) in input.operations.iter().enumerate() {
        check_safe_field(&format!("operations[{idx}].replica"), op.replica)?;
        check_safe_field(&format!("operations[{idx}].delta"), op.delta)?;
        check_safe_state(&format!("operations[{idx}].peer"), &op.peer)?;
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

    let (pos_sum, neg_sum, is_negative, magnitude) = view_state(&state);
    Ok(SpecOutput {
        final_state: state,
        pos_sum,
        neg_sum,
        is_negative,
        magnitude,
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
