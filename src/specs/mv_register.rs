//! Multi-Value Register CRDT matching `specs/24-mv-register.md`.

use std::cmp::Ordering;

use serde::{Deserialize, Serialize};

use crate::wire::{
    MAX_SAFE_INT, WireError, deserialize_safe_u64, deserialize_safe_u64_vec, from_json_strict,
};

/// Specification slug for the Multi-Value Register CRDT.
pub const SPEC_SLUG: &str = "mv-register";

/// Upper bound applied to `SpecInput::node_count` so clock vectors stay bounded.
pub const MAX_REPLICAS: u64 = 32;

/// Single `(value, versionClock)` sibling retained in a Multi-Value Register.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Sibling {
    /// Register payload value.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub value: u64,
    /// Vector clock coordinates for this sibling.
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

/// Operation variant applied to the MV-Register.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum RegisterOpKind {
    /// Locally overwrite all active siblings using a replica-bumped version clock.
    Write,
    /// Merge remote peer siblings, pruning strictly dominated clocks.
    Merge,
}

/// Single MV-Register operation input record.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct RegisterOp {
    /// Operation kind.
    pub kind: RegisterOpKind,
    /// Target replica index for `Write`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub replica: u64,
    /// Value written by `Write`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub value: u64,
    /// Remote siblings merged on `Merge`.
    pub peer: Vec<Sibling>,
}

/// Step execution status for an MV-Register operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum StepOutcome {
    /// Operation succeeded and updated or merged register siblings.
    Applied,
    /// `Write` failed replica bounds or safe-integer clock increment ceiling.
    Rejected,
}

/// Per-operation trace record emitted during evaluation.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct RegisterStep {
    /// Executed operation kind.
    pub kind: RegisterOpKind,
    /// Step outcome.
    pub outcome: StepOutcome,
    /// Post-step canonical list of active siblings.
    pub siblings: Vec<Sibling>,
    /// Sorted unique values across `siblings`.
    pub values: Vec<u64>,
    /// Number of active siblings after the step.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub sibling_count: u64,
}

/// Top-level input payload for [`evaluate`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    /// Requested replica count, clamped to [`MAX_REPLICAS`].
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub node_count: u64,
    /// Starting sibling entries normalized at initialization.
    pub initial: Vec<Sibling>,
    /// Ordered sequence of operations to evaluate.
    pub operations: Vec<RegisterOp>,
}

/// Top-level output emitted by [`evaluate`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    /// Effective replica vector length (`min(MAX_REPLICAS, node_count)`).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub effective_node_count: u64,
    /// Final pruned and canonically sorted siblings.
    pub final_siblings: Vec<Sibling>,
    /// Sorted unique values across `final_siblings`.
    pub final_values: Vec<u64>,
    /// Per-operation evaluation trace in input order.
    pub steps: Vec<RegisterStep>,
    /// Number of `StepOutcome::Applied` operations.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub applied_count: u64,
    /// Number of `StepOutcome::Rejected` operations.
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

/// Normalizes a vector clock to `node_count` coordinates by truncating or zero-padding.
#[must_use]
pub fn normalize_clock(node_count: usize, clock: &[u64]) -> Vec<u64> {
    let mut out = vec![0_u64; node_count];
    let copy_len = node_count.min(clock.len());
    out[..copy_len].copy_from_slice(&clock[..copy_len]);
    out
}

/// Returns `true` when `a` and `b` have equal length and `a[i] <= b[i]` for every coordinate.
#[must_use]
pub fn clock_le(a: &[u64], b: &[u64]) -> bool {
    a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x <= y)
}

/// Returns `true` when clock `b` strictly dominates `a` (`a <= b` and `!(b <= a)`).
#[must_use]
pub fn clock_lt(a: &[u64], b: &[u64]) -> bool {
    clock_le(a, b) && !clock_le(b, a)
}

/// Normalizes all clocks to `node_count`, prunes strictly dominated siblings, deduplicates, and sorts.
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

/// Merges two sibling collections, keeping mutually concurrent entries and pruning dominated ones.
#[must_use]
pub fn merge_siblings(node_count: usize, a: &[Sibling], b: &[Sibling]) -> Vec<Sibling> {
    let mut combined = Vec::with_capacity(a.len() + b.len());
    combined.extend_from_slice(a);
    combined.extend_from_slice(b);
    prune_siblings(node_count, &combined)
}

/// Extracts sorted unique values from a list of siblings.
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

/// Applies one [`RegisterOp`] to the current active siblings under `eff_nodes` coordinates.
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

/// Evaluates a [`SpecInput`] MV-Register trace after validating all safe-integer bounds.
///
/// # Errors
///
/// Returns an error string if `node_count`, any sibling value or clock entry, or any operation field
/// exceeds [`MAX_SAFE_INT`].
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

/// Parses raw JSON strictly (canonical unsigned integers, exact keys) and evaluates it.
///
/// # Errors
///
/// Returns an error string if raw JSON fails token validation, has unknown or missing keys, or
/// violates [`MAX_SAFE_INT`] bounds.
pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
