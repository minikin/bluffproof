//! Two-Phase Set CRDT matching `specs/22-two-phase-set.md`.

use std::collections::BTreeSet;

use serde::{Deserialize, Serialize};

use crate::wire::{
    MAX_SAFE_INT, WireError, deserialize_safe_u64, deserialize_safe_u64_vec, from_json_strict,
};

/// Specification slug for the 2P-Set CRDT.
pub const SPEC_SLUG: &str = "two-phase-set";

/// Operation kind applied to a Two-Phase Set.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum SetOpKind {
    /// Insert `element` into `addSet`.
    Add,
    /// Tombstone `element` inside `removeSet`.
    Remove,
    /// Query whether `element` is live (`in addSet && not in removeSet`).
    Lookup,
    /// Merge remote `peer` sets via sorted set union.
    Merge,
}

/// Pair of add and tombstone sets backed by unsigned element IDs.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct TwoPhaseState {
    /// Elements ever added.
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub add_set: Vec<u64>,
    /// Elements permanently tombstoned.
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub remove_set: Vec<u64>,
}

/// Single 2P-Set operation input record.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SetOp {
    /// Operation variant.
    pub op: SetOpKind,
    /// Element ID used by `Add`, `Remove`, `Lookup`, and step-level lookup check.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub element: u64,
    /// Remote 2P-Set state for `Merge`.
    pub peer: TwoPhaseState,
}

/// Per-operation evaluation trace record.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SetStep {
    /// Input operation kind.
    pub op: SetOpKind,
    /// Target element ID from the operation.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub element: u64,
    /// Post-step membership status `lookup(state, element)`.
    pub present: bool,
    /// Number of active elements (`addSet \ removeSet`) after the step.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub active_count: u64,
    /// Post-step normalized 2P-Set state.
    pub state: TwoPhaseState,
}

/// Top-level input batch for the 2P-Set CRDT.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    /// Initial add and tombstone sets (normalized before evaluation).
    pub initial: TwoPhaseState,
    /// Ordered sequence of operations to evaluate.
    pub operations: Vec<SetOp>,
}

/// Top-level output emitted by [`evaluate`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    /// Final normalized 2P-Set state after all operations.
    pub final_state: TwoPhaseState,
    /// Sorted active elements (`addSet \ removeSet`).
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub elements: Vec<u64>,
    /// Number of active elements (`elements.len()`).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub size: u64,
    /// Per-operation step records in input order.
    pub steps: Vec<SetStep>,
    /// Number of `SetOpKind::Add` operations.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub add_count: u64,
    /// Number of `SetOpKind::Remove` operations.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub remove_count: u64,
    /// Number of `SetOpKind::Lookup` operations that returned `true`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub lookup_true_count: u64,
    /// Number of `SetOpKind::Lookup` operations that returned `false`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub lookup_false_count: u64,
    /// Number of `SetOpKind::Merge` operations.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub merge_count: u64,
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

fn check_safe_state(ctx: &str, state: &TwoPhaseState) -> Result<(), WireError> {
    check_safe_slice(&format!("{ctx}.addSet"), &state.add_set)?;
    check_safe_slice(&format!("{ctx}.removeSet"), &state.remove_set)?;
    Ok(())
}

/// Normalizes a slice into a strictly ascending deduplicated vector.
#[must_use]
pub fn normalize_set(values: &[u64]) -> Vec<u64> {
    let mut out = values.to_vec();
    out.sort_unstable();
    out.dedup();
    out
}

/// Normalizes both `add_set` and `remove_set` in a [`TwoPhaseState`].
#[must_use]
pub fn normalize_state(state: &TwoPhaseState) -> TwoPhaseState {
    TwoPhaseState {
        add_set: normalize_set(&state.add_set),
        remove_set: normalize_set(&state.remove_set),
    }
}

/// Returns the sorted deduplicated union of two element slices.
#[must_use]
pub fn union_set(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut set = BTreeSet::new();
    set.extend(a.iter().copied());
    set.extend(b.iter().copied());
    set.into_iter().collect()
}

/// Merges two [`TwoPhaseState`] values via sorted union of `add_set` and `remove_set`.
#[must_use]
pub fn merge_state(a: &TwoPhaseState, b: &TwoPhaseState) -> TwoPhaseState {
    TwoPhaseState {
        add_set: union_set(&a.add_set, &b.add_set),
        remove_set: union_set(&a.remove_set, &b.remove_set),
    }
}

/// Returns `true` iff `element` is present in `add_set` and absent from `remove_set`.
#[must_use]
pub fn lookup(state: &TwoPhaseState, element: u64) -> bool {
    state.add_set.contains(&element) && !state.remove_set.contains(&element)
}

/// Returns the sorted active elements (`add_set \ remove_set`).
#[must_use]
pub fn visible_elements(state: &TwoPhaseState) -> Vec<u64> {
    normalize_set(&state.add_set)
        .into_iter()
        .filter(|elem| !state.remove_set.contains(elem))
        .collect()
}

fn insert_sorted(vec: &mut Vec<u64>, elem: u64) {
    if let Err(pos) = vec.binary_search(&elem) {
        vec.insert(pos, elem);
    }
}

fn make_step(op: SetOpKind, element: u64, state: TwoPhaseState) -> SetStep {
    let present = lookup(&state, element);
    let active_count = u64::try_from(visible_elements(&state).len()).unwrap_or(MAX_SAFE_INT);
    SetStep {
        op,
        element,
        present,
        active_count,
        state,
    }
}

/// Applies one [`SetOp`] to `state`, returning the updated state and step trace.
#[must_use]
pub fn step(mut state: TwoPhaseState, op: &SetOp) -> (TwoPhaseState, SetStep) {
    match op.op {
        SetOpKind::Add => {
            insert_sorted(&mut state.add_set, op.element);
            let record = make_step(op.op, op.element, state.clone());
            (state, record)
        }
        SetOpKind::Remove => {
            insert_sorted(&mut state.remove_set, op.element);
            let record = make_step(op.op, op.element, state.clone());
            (state, record)
        }
        SetOpKind::Lookup => {
            let record = make_step(op.op, op.element, state.clone());
            (state, record)
        }
        SetOpKind::Merge => {
            let next_state = merge_state(&state, &op.peer);
            let record = make_step(op.op, op.element, next_state.clone());
            (next_state, record)
        }
    }
}

/// Evaluates a [`SpecInput`] trace after validating all safe-integer bounds.
///
/// # Errors
///
/// Returns an error string if any initial, element, or peer value exceeds [`MAX_SAFE_INT`].
pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    check_safe_state("initial", &input.initial)?;
    for (idx, op) in input.operations.iter().enumerate() {
        check_safe_field(&format!("operations[{idx}].element"), op.element)?;
        check_safe_state(&format!("operations[{idx}].peer"), &op.peer)?;
    }

    let mut state = normalize_state(&input.initial);
    let mut steps = Vec::with_capacity(input.operations.len());
    let mut add_count = 0_u64;
    let mut remove_count = 0_u64;
    let mut lookup_true_count = 0_u64;
    let mut lookup_false_count = 0_u64;
    let mut merge_count = 0_u64;

    for op in &input.operations {
        let (next_state, record) = step(state, op);
        state = next_state;
        match record.op {
            SetOpKind::Add => add_count += 1,
            SetOpKind::Remove => remove_count += 1,
            SetOpKind::Lookup => {
                if record.present {
                    lookup_true_count += 1;
                } else {
                    lookup_false_count += 1;
                }
            }
            SetOpKind::Merge => merge_count += 1,
        }
        steps.push(record);
    }

    let elements = visible_elements(&state);
    let size = u64::try_from(elements.len()).unwrap_or(MAX_SAFE_INT);
    Ok(SpecOutput {
        final_state: state,
        elements,
        size,
        steps,
        add_count,
        remove_count,
        lookup_true_count,
        lookup_false_count,
        merge_count,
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
