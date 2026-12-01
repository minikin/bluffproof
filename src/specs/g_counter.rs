//! State-based Grow-Only Counter CRDT matching `specs/19-g-counter.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{
    MAX_SAFE_INT, WireError, deserialize_safe_u64, deserialize_safe_u64_vec, from_json_strict,
};

/// Specification slug for the state-based G-Counter CRDT.
pub const SPEC_SLUG: &str = "g-counter";

/// Operation kind applied to a G-Counter replica vector.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum CounterOpKind {
    /// Increment a single replica slot by `delta` (clamped at [`MAX_SAFE_INT`]).
    Increment,
    /// Pointwise-maximum merge with a remote `peer` state vector.
    Merge,
}

/// Single G-Counter operation input record.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct CounterOp {
    /// Operation variant.
    pub op: CounterOpKind,
    /// Target replica index for `Increment`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub replica: u64,
    /// Non-negative increment amount for `Increment`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub delta: u64,
    /// Remote replica vector for `Merge`.
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub peer: Vec<u64>,
}

/// Evaluation outcome for a single G-Counter operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum StepOutcome {
    /// Operation updated or converged the counter state.
    Applied,
    /// Increment targeted an out-of-range replica index.
    Rejected,
}

/// Per-operation evaluation trace record.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct CounterStep {
    /// Input operation kind.
    pub op: CounterOpKind,
    /// Resulting step outcome.
    pub outcome: StepOutcome,
    /// Post-step replica vector.
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub state: Vec<u64>,
    /// Post-step clamped counter value.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub value: u64,
}

/// Top-level input batch for the G-Counter CRDT.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    /// Initial replica vector.
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub initial: Vec<u64>,
    /// Ordered sequence of operations to evaluate.
    pub operations: Vec<CounterOp>,
}

/// Top-level output emitted by [`evaluate`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    /// Final replica vector after all operations.
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub final_state: Vec<u64>,
    /// Final clamped counter sum.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub final_value: u64,
    /// Per-operation step records in input order.
    pub steps: Vec<CounterStep>,
    /// Number of `StepOutcome::Applied` operations.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub applied_count: u64,
    /// Number of `StepOutcome::Rejected` operations.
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

/// Computes the pointwise maximum of two replica vectors, padding the shorter with `0`.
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

/// Computes the clamped logical counter sum over `state` using `u128` addition.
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

/// Applies one [`CounterOp`] to `state`, returning the updated vector and step trace.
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

/// Evaluates a [`SpecInput`] trace after validating all safe-integer bounds.
///
/// # Errors
///
/// Returns an error string if any initial, operation, or peer value exceeds [`MAX_SAFE_INT`].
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

/// Parses raw JSON strictly (canonical unsigned integers, exact keys) and evaluates it.
///
/// # Errors
///
/// Returns an error string if raw JSON violates integer token rules, contains unknown or missing
/// keys, or has values above [`MAX_SAFE_INT`].
pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
