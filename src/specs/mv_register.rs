//! Multi-Value Register CRDT matching `specs/24-mv-register.md`.

use std::cmp::Ordering;

use serde::{Deserialize, Serialize};

use crate::wire::{
    MAX_SAFE_INT, WireError, deserialize_safe_u64, deserialize_safe_u64_vec, from_json_strict,
};

pub const SPEC_SLUG: &str = "mv-register";

pub const MAX_REPLICAS: u64 = 32;

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Sibling {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub value: u64,
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub version_clock: Vec<u64>,
}

impl Ord for Sibling {
    fn cmp(&self, other: &Self) -> Ordering {
        self.value
            .cmp(&other.value)
            .then_with(|| self.version_clock.cmp(&other.version_clock))
    }
}

impl PartialOrd for Sibling {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum RegisterOpKind {
    Write,
    Merge,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct RegisterOp {
    pub kind: RegisterOpKind,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub replica: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub value: u64,
    pub peer: Vec<Sibling>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum StepOutcome {
    Applied,
    Rejected,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct RegisterStep {
    pub kind: RegisterOpKind,
    pub outcome: StepOutcome,
    pub siblings: Vec<Sibling>,
    pub values: Vec<u64>,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub sibling_count: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub node_count: u64,
    pub initial: Vec<Sibling>,
    pub operations: Vec<RegisterOp>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub effective_node_count: u64,
    pub final_siblings: Vec<Sibling>,
    pub final_values: Vec<u64>,
    pub steps: Vec<RegisterStep>,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub applied_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub rejected_count: u64,
}

fn check_safe_field(field: &str, val: u64) -> Result<(), WireError> {
    if val > MAX_SAFE_INT {
        return Err(WireError::Range(format!(
            "field '{field}' value {val} exceeds MAX_SAFE_INT ({MAX_SAFE_INT})"
        )));
    }
    Ok(())
}

fn check_safe_siblings(ctx: &str, siblings: &[Sibling]) -> Result<(), WireError> {
    for (idx, sibling) in siblings.iter().enumerate() {
        check_safe_field(&format!("{ctx}[{idx}].value"), sibling.value)?;
        for (c_idx, &coord) in sibling.version_clock.iter().enumerate() {
            check_safe_field(&format!("{ctx}[{idx}].versionClock[{c_idx}]"), coord)?;
        }
    }
    Ok(())
}

#[must_use]
pub fn normalize_clock(node_count: usize, clock: &[u64]) -> Vec<u64> {
    let mut out = vec![0_u64; node_count];
    let copy_len = node_count.min(clock.len());
    out[..copy_len].copy_from_slice(&clock[..copy_len]);
    out
}

#[must_use]
pub fn clock_le(a: &[u64], b: &[u64]) -> bool {
    a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x <= y)
}

#[must_use]
pub fn clock_lt(a: &[u64], b: &[u64]) -> bool {
    clock_le(a, b) && !clock_le(b, a)
}

#[must_use]
pub fn prune_siblings(node_count: usize, siblings: &[Sibling]) -> Vec<Sibling> {
    let normalized: Vec<Sibling> = siblings
        .iter()
        .map(|s| Sibling {
            value: s.value,
            version_clock: normalize_clock(node_count, &s.version_clock),
        })
        .collect();
    let mut survivors: Vec<Sibling> = normalized
        .iter()
        .filter(|a| {
            !normalized
                .iter()
                .any(|b| clock_lt(&a.version_clock, &b.version_clock))
        })
        .cloned()
        .collect();
    survivors.sort_unstable();
    survivors.dedup();
    survivors
}

#[must_use]
pub fn merge_siblings(node_count: usize, a: &[Sibling], b: &[Sibling]) -> Vec<Sibling> {
    let mut combined = Vec::with_capacity(a.len() + b.len());
    combined.extend_from_slice(a);
    combined.extend_from_slice(b);
    prune_siblings(node_count, &combined)
}

#[must_use]
pub fn values_of(siblings: &[Sibling]) -> Vec<u64> {
    let mut out: Vec<u64> = siblings.iter().map(|s| s.value).collect();
    out.sort_unstable();
    out.dedup();
    out
}

fn merge_all_clocks(node_count: usize, siblings: &[Sibling]) -> Vec<u64> {
    let mut acc = vec![0_u64; node_count];
    for sib in siblings {
        let norm = normalize_clock(node_count, &sib.version_clock);
        for (slot, val) in acc.iter_mut().zip(norm) {
            *slot = (*slot).max(val);
        }
    }
    acc
}

fn len_as_u64(len: usize) -> u64 {
    u64::try_from(len).unwrap_or(MAX_SAFE_INT)
}

#[must_use]
pub fn step(
    eff_nodes: usize,
    siblings: Vec<Sibling>,
    op: &RegisterOp,
) -> (Vec<Sibling>, RegisterStep) {
    match op.kind {
        RegisterOpKind::Write => {
            if let Ok(idx) = usize::try_from(op.replica)
                && idx < eff_nodes
            {
                let mut base_clock = merge_all_clocks(eff_nodes, &siblings);
                if base_clock[idx] < MAX_SAFE_INT {
                    base_clock[idx] += 1;
                    let next_siblings = vec![Sibling {
                        value: op.value,
                        version_clock: base_clock,
                    }];
                    let rec = RegisterStep {
                        kind: RegisterOpKind::Write,
                        outcome: StepOutcome::Applied,
                        siblings: next_siblings.clone(),
                        values: vec![op.value],
                        sibling_count: 1,
                    };
                    return (next_siblings, rec);
                }
            }
            let values = values_of(&siblings);
            let sibling_count = len_as_u64(siblings.len());
            let rec = RegisterStep {
                kind: RegisterOpKind::Write,
                outcome: StepOutcome::Rejected,
                siblings: siblings.clone(),
                values,
                sibling_count,
            };
            (siblings, rec)
        }
        RegisterOpKind::Merge => {
            let next_siblings = merge_siblings(eff_nodes, &siblings, &op.peer);
            let values = values_of(&next_siblings);
            let sibling_count = len_as_u64(next_siblings.len());
            let rec = RegisterStep {
                kind: RegisterOpKind::Merge,
                outcome: StepOutcome::Applied,
                siblings: next_siblings.clone(),
                values,
                sibling_count,
            };
            (next_siblings, rec)
        }
    }
}

pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    check_safe_field("nodeCount", input.node_count)?;
    check_safe_siblings("initial", &input.initial)?;
    for (idx, op) in input.operations.iter().enumerate() {
        check_safe_field(&format!("operations[{idx}].replica"), op.replica)?;
        check_safe_field(&format!("operations[{idx}].value"), op.value)?;
        check_safe_siblings(&format!("operations[{idx}].peer"), &op.peer)?;
    }

    let eff_u64 = input.node_count.min(MAX_REPLICAS);
    let eff_nodes = usize::try_from(eff_u64).unwrap_or(32);
    let mut siblings = prune_siblings(eff_nodes, &input.initial);
    let mut steps = Vec::with_capacity(input.operations.len());
    let mut applied_count = 0_u64;
    let mut rejected_count = 0_u64;

    for op in &input.operations {
        let (next_siblings, rec) = step(eff_nodes, siblings, op);
        siblings = next_siblings;
        match rec.outcome {
            StepOutcome::Applied => applied_count += 1,
            StepOutcome::Rejected => rejected_count += 1,
        }
        steps.push(rec);
    }

    let final_values = values_of(&siblings);
    Ok(SpecOutput {
        effective_node_count: eff_u64,
        final_siblings: siblings,
        final_values,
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
