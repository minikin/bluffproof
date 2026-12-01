//! Last-Writer-Wins Register CRDT matching `specs/21-lww-register.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{MAX_SAFE_INT, WireError, deserialize_safe_u64, from_json_strict};

/// Specification slug for the LWW-Register CRDT.
pub const SPEC_SLUG: &str = "lww-register";

/// Operation kind applied to a Last-Writer-Wins register.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum LwwOpKind {
    /// Local write candidate `(value, timestamp, nodeId)`.
    Write,
    /// Remote replica state merge `(value, timestamp, nodeId)`.
    Merge,
}

/// Register snapshot carrying a value and `(timestamp, nodeId)` version tag.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct RegisterState {
    /// Stored unsigned integer value.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub value: u64,
    /// Logical or physical timestamp.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub timestamp: u64,
    /// Tie-breaking replica node identifier.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub node_id: u64,
}

/// Single LWW-Register operation input record.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct LwwOp {
    /// Operation variant.
    pub op: LwwOpKind,
    /// Candidate value.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub value: u64,
    /// Candidate timestamp.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub timestamp: u64,
    /// Candidate node identifier.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub node_id: u64,
}

/// Evaluation outcome for a single LWW-Register operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum StepOutcome {
    /// Candidate outranked current state and replaced it.
    Applied,
    /// Existing state outranked or equaled the candidate.
    Ignored,
}

/// Per-operation evaluation trace record.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct LwwStep {
    /// Input operation kind.
    pub op: LwwOpKind,
    /// Resulting step outcome.
    pub outcome: StepOutcome,
    /// Post-step register state.
    pub state: RegisterState,
}

/// Top-level input batch for the LWW-Register CRDT.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    /// Initial register state.
    pub initial: RegisterState,
    /// Ordered sequence of operations to evaluate.
    pub operations: Vec<LwwOp>,
}

/// Top-level output emitted by [`evaluate`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    /// Final register state after all operations.
    pub final_state: RegisterState,
    /// Per-operation step records in input order.
    pub steps: Vec<LwwStep>,
    /// Number of `StepOutcome::Applied` operations.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub applied_count: u64,
    /// Number of `StepOutcome::Ignored` operations.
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

/// Returns `true` iff `a` strictly outranks `b` under `(timestamp, nodeId, value)`.
#[must_use]
pub const fn rank_gt(a: RegisterState, b: RegisterState) -> bool {
    a.timestamp > b.timestamp
        || (a.timestamp == b.timestamp
            && (a.node_id > b.node_id || (a.node_id == b.node_id && a.value > b.value)))
}

/// Join-semilattice merge picking the higher-ranked state under `(timestamp, nodeId, value)`.
#[must_use]
pub const fn merge(a: RegisterState, b: RegisterState) -> RegisterState {
    if rank_gt(b, a) { b } else { a }
}

/// Applies one [`LwwOp`] to `state`, returning the updated state and step trace.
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

/// Evaluates a [`SpecInput`] trace after validating all safe-integer bounds.
///
/// # Errors
///
/// Returns an error string if any initial or operation integer exceeds [`MAX_SAFE_INT`].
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
