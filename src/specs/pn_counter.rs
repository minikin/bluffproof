//! State-based Positive-Negative Counter CRDT matching `specs/20-pn-counter.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{
    MAX_SAFE_INT, WireError, deserialize_safe_u64, deserialize_safe_u64_vec, from_json_strict,
};

/// Specification slug for the state-based PN-Counter CRDT.
pub const SPEC_SLUG: &str = "pn-counter";

/// Operation kind applied to a PN-Counter replica pair.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum PnOpKind {
    /// Increment a positive replica slot `p[replica]` by `delta` (clamped at [`MAX_SAFE_INT`]).
    Increment,
    /// Increment a negative replica slot `n[replica]` by `delta` (clamped at [`MAX_SAFE_INT`]).
    Decrement,
    /// Pointwise-maximum merge with a remote `peer` state.
    Merge,
}

/// Pair of unsigned G-Counter vectors backing a PN-Counter.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct PnState {
    /// Per-replica positive increments.
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub p: Vec<u64>,
    /// Per-replica negative increments.
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub n: Vec<u64>,
}

/// Single PN-Counter operation input record.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct PnOp {
    /// Operation variant.
    pub op: PnOpKind,
    /// Target replica index for `Increment` or `Decrement`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub replica: u64,
    /// Non-negative increment amount for `Increment` or `Decrement`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub delta: u64,
    /// Remote PN-Counter state for `Merge`.
    pub peer: PnState,
}

/// Evaluation outcome for a single PN-Counter operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum StepOutcome {
    /// Operation updated or merged counter state.
    Applied,
    /// Operation targeted an out-of-range replica index.
    Rejected,
}

/// Per-operation evaluation trace record.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct PnStep {
    /// Input operation kind.
    pub op: PnOpKind,
    /// Resulting step outcome.
    pub outcome: StepOutcome,
    /// Post-step state vectors.
    pub state: PnState,
    /// Post-step clamped positive sum.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub pos_sum: u64,
    /// Post-step clamped negative sum.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub neg_sum: u64,
    /// Whether `neg_sum > pos_sum`.
    pub is_negative: bool,
    /// Absolute difference `|pos_sum - neg_sum|`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub magnitude: u64,
}

/// Top-level input batch for the PN-Counter CRDT.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    /// Initial replica vectors.
    pub initial: PnState,
    /// Ordered sequence of operations to evaluate.
    pub operations: Vec<PnOp>,
}

/// Top-level output emitted by [`evaluate`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    /// Final PN-Counter vectors after all operations.
    pub final_state: PnState,
    /// Final clamped positive sum.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub pos_sum: u64,
    /// Final clamped negative sum.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub neg_sum: u64,
    /// Whether `neg_sum > pos_sum`.
    pub is_negative: bool,
    /// Final absolute value `|pos_sum - neg_sum|`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub magnitude: u64,
    /// Per-operation step records in input order.
    pub steps: Vec<PnStep>,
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

fn check_safe_state(ctx: &str, state: &PnState) -> Result<(), WireError> {
    check_safe_slice(&format!("{ctx}.p"), &state.p)?;
    check_safe_slice(&format!("{ctx}.n"), &state.n)?;
    Ok(())
}

/// Computes the pointwise maximum of two replica vectors, padding the shorter with `0`.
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

/// Merges two PN-Counter states pointwise across `p` and `n`.
#[must_use]
pub fn merge_state(a: &PnState, b: &PnState) -> PnState {
    PnState {
        p: merge_vec(&a.p, &b.p),
        n: merge_vec(&a.n, &b.n),
    }
}

/// Computes the clamped vector sum using `u128` addition.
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

/// Applies one [`PnOp`] to `state`, returning the updated state and step trace.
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

/// Evaluates a [`SpecInput`] trace after validating all safe-integer bounds.
///
/// # Errors
///
/// Returns an error string if any initial, operation, or peer value exceeds [`MAX_SAFE_INT`].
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
