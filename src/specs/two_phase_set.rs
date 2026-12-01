//! Two-Phase Set CRDT matching `specs/22-two-phase-set.md`.

use std::collections::BTreeSet;

use serde::{Deserialize, Serialize};

use crate::wire::{
    MAX_SAFE_INT, WireError, deserialize_safe_u64, deserialize_safe_u64_vec, from_json_strict,
};

pub const SPEC_SLUG: &str = "two-phase-set";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum SetOpKind {
    Add,
    Remove,
    Lookup,
    Merge,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct TwoPhaseState {
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub add_set: Vec<u64>,
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub remove_set: Vec<u64>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SetOp {
    pub op: SetOpKind,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub element: u64,
    pub peer: TwoPhaseState,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SetStep {
    pub op: SetOpKind,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub element: u64,
    pub present: bool,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub active_count: u64,
    pub state: TwoPhaseState,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    pub initial: TwoPhaseState,
    pub operations: Vec<SetOp>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    pub final_state: TwoPhaseState,
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub elements: Vec<u64>,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub size: u64,
    pub steps: Vec<SetStep>,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub add_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub remove_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub lookup_true_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub lookup_false_count: u64,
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

#[must_use]
pub fn normalize_set(values: &[u64]) -> Vec<u64> {
    let mut out = values.to_vec();
    out.sort_unstable();
    out.dedup();
    out
}

#[must_use]
pub fn normalize_state(state: &TwoPhaseState) -> TwoPhaseState {
    TwoPhaseState {
        add_set: normalize_set(&state.add_set),
        remove_set: normalize_set(&state.remove_set),
    }
}

#[must_use]
pub fn union_set(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut set = BTreeSet::new();
    set.extend(a.iter().copied());
    set.extend(b.iter().copied());
    set.into_iter().collect()
}

#[must_use]
pub fn merge_state(a: &TwoPhaseState, b: &TwoPhaseState) -> TwoPhaseState {
    TwoPhaseState {
        add_set: union_set(&a.add_set, &b.add_set),
        remove_set: union_set(&a.remove_set, &b.remove_set),
    }
}

#[must_use]
pub fn lookup(state: &TwoPhaseState, element: u64) -> bool {
    state.add_set.contains(&element) && !state.remove_set.contains(&element)
}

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

pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
