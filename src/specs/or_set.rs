//! Add-Wins Observed-Remove Set CRDT matching `specs/23-or-set.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{MAX_SAFE_INT, WireError, deserialize_safe_u64, from_json_strict};

/// Specification slug for the Add-Wins Observed-Remove Set CRDT.
pub const SPEC_SLUG: &str = "or-set";

/// Unique `(elem, tag)` pair tracked by an OR-Set replica.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct TagPair {
    /// Element value in the logical set.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub elem: u64,
    /// Globally unique tag attached to this element instance.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub tag: u64,
}

/// Operation variant supported by the OR-Set state machine.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum OrSetOpKind {
    /// Insert `elem` paired with a strictly fresh tag.
    Add,
    /// Move all currently observed live pairs for `elem` into `tombstones`.
    Remove,
    /// Merge remote `peer_live` and `peer_tombstones` into local state.
    Merge,
}

/// Single OR-Set operation input record.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct OrSetOp {
    /// Operation kind to execute.
    pub kind: OrSetOpKind,
    /// Target element for `Add` or `Remove`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub elem: u64,
    /// Remote live pairs supplied for `Merge`.
    pub peer_live: Vec<TagPair>,
    /// Remote tombstone pairs supplied for `Merge`.
    pub peer_tombstones: Vec<TagPair>,
}

/// Canonical OR-Set state holding disjoint live and tombstoned `(elem, tag)` pairs.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct OrSetState {
    /// Sorted unique active `(elem, tag)` pairs.
    pub live: Vec<TagPair>,
    /// Sorted unique removed `(elem, tag)` pairs.
    pub tombstones: Vec<TagPair>,
}

/// Execution outcome for an OR-Set operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum StepOutcome {
    /// Operation succeeded and updated or merged state.
    Applied,
    /// Operation had no effect (`Add` tag overflow or `Remove` on absent element).
    Rejected,
}

/// Per-operation evaluation trace record.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct OrSetStep {
    /// Input operation variant.
    pub kind: OrSetOpKind,
    /// Step outcome.
    pub outcome: StepOutcome,
    /// Echoed element field from the input operation.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub elem: u64,
    /// Fresh tag allocated by an applied `Add` (`0` otherwise).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub assigned_tag: u64,
    /// Number of observed pairs tombstoned by an applied `Remove` (`0` otherwise).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub removed_count: u64,
    /// Sorted unique logical elements present after this step.
    pub elements: Vec<u64>,
    /// Number of live `(elem, tag)` pairs after this step.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub live_count: u64,
    /// Number of tombstoned `(elem, tag)` pairs after this step.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub tombstone_count: u64,
}

/// Top-level input payload for [`evaluate`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    /// Starting OR-Set state before executing `operations`.
    pub initial: OrSetState,
    /// Ordered sequence of operations to evaluate.
    pub operations: Vec<OrSetOp>,
}

/// Top-level output returned by [`evaluate`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    /// Final canonical OR-Set state.
    pub final_state: OrSetState,
    /// Sorted unique elements remaining in `final_state.live`.
    pub final_elements: Vec<u64>,
    /// Per-operation trace records in input order.
    pub steps: Vec<OrSetStep>,
    /// Count of `StepOutcome::Applied` operations.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub applied_count: u64,
    /// Count of `StepOutcome::Rejected` operations.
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

fn check_safe_pairs(ctx: &str, pairs: &[TagPair]) -> Result<(), WireError> {
    for (idx, pair) in pairs.iter().enumerate() {
        check_safe_field(&format!("{ctx}[{idx}].elem"), pair.elem)?;
        check_safe_field(&format!("{ctx}[{idx}].tag"), pair.tag)?;
    }
    Ok(())
}

/// Returns `pairs` sorted lexicographically by `(elem, tag)` with duplicates removed.
#[must_use]
pub fn normalize_pairs(pairs: &[TagPair]) -> Vec<TagPair> {
    let mut out = pairs.to_vec();
    out.sort_unstable();
    out.dedup();
    out
}

/// Returns the sorted deduplicated union of two `TagPair` slices.
#[must_use]
pub fn union_pairs(a: &[TagPair], b: &[TagPair]) -> Vec<TagPair> {
    let mut combined = Vec::with_capacity(a.len() + b.len());
    combined.extend_from_slice(a);
    combined.extend_from_slice(b);
    combined.sort_unstable();
    combined.dedup();
    combined
}

/// Removes any pair appearing in `tombstones` from `live` while preserving order.
#[must_use]
pub fn diff_pairs(live: &[TagPair], tombstones: &[TagPair]) -> Vec<TagPair> {
    live.iter()
        .copied()
        .filter(|pair| !tombstones.contains(pair))
        .collect()
}

/// Extracts sorted unique logical elements from `live`.
#[must_use]
pub fn elements_of(live: &[TagPair]) -> Vec<u64> {
    let mut elems: Vec<u64> = live.iter().map(|pair| pair.elem).collect();
    elems.sort_unstable();
    elems.dedup();
    elems
}

/// Computes the maximum `tag` present across `live` and `tombstones` (`0` when empty).
#[must_use]
pub fn max_tag(state: &OrSetState) -> u64 {
    let max_live = state.live.iter().map(|p| p.tag).max().unwrap_or(0);
    let max_tomb = state.tombstones.iter().map(|p| p.tag).max().unwrap_or(0);
    max_live.max(max_tomb)
}

/// Joins two OR-Set states by unioning tombstones and subtracting them from unioned live pairs.
#[must_use]
pub fn merge_states(a: &OrSetState, b: &OrSetState) -> OrSetState {
    let tombstones = union_pairs(&a.tombstones, &b.tombstones);
    let live = diff_pairs(&union_pairs(&a.live, &b.live), &tombstones);
    OrSetState { live, tombstones }
}

/// Normalizes an arbitrary starting state so `live` and `tombstones` are sorted and disjoint.
#[must_use]
pub fn init_state(initial: &OrSetState) -> OrSetState {
    let empty = OrSetState {
        live: Vec::new(),
        tombstones: Vec::new(),
    };
    merge_states(initial, &empty)
}

fn len_as_u64(len: usize) -> u64 {
    u64::try_from(len).unwrap_or(MAX_SAFE_INT)
}

fn apply_add(state: OrSetState, elem: u64) -> (OrSetState, OrSetStep) {
    let current_max = max_tag(&state);
    if current_max < MAX_SAFE_INT {
        let fresh_tag = current_max + 1;
        let next_live = union_pairs(
            &state.live,
            &[TagPair {
                elem,
                tag: fresh_tag,
            }],
        );
        let elements = elements_of(&next_live);
        let live_count = len_as_u64(next_live.len());
        let tombstone_count = len_as_u64(state.tombstones.len());
        let next_state = OrSetState {
            live: next_live,
            tombstones: state.tombstones,
        };
        let step_rec = OrSetStep {
            kind: OrSetOpKind::Add,
            outcome: StepOutcome::Applied,
            elem,
            assigned_tag: fresh_tag,
            removed_count: 0,
            elements,
            live_count,
            tombstone_count,
        };
        (next_state, step_rec)
    } else {
        let elements = elements_of(&state.live);
        let live_count = len_as_u64(state.live.len());
        let tombstone_count = len_as_u64(state.tombstones.len());
        let step_rec = OrSetStep {
            kind: OrSetOpKind::Add,
            outcome: StepOutcome::Rejected,
            elem,
            assigned_tag: 0,
            removed_count: 0,
            elements,
            live_count,
            tombstone_count,
        };
        (state, step_rec)
    }
}

fn apply_remove(state: OrSetState, elem: u64) -> (OrSetState, OrSetStep) {
    let observed: Vec<TagPair> = state
        .live
        .iter()
        .copied()
        .filter(|pair| pair.elem == elem)
        .collect();
    if observed.is_empty() {
        let elements = elements_of(&state.live);
        let live_count = len_as_u64(state.live.len());
        let tombstone_count = len_as_u64(state.tombstones.len());
        let step_rec = OrSetStep {
            kind: OrSetOpKind::Remove,
            outcome: StepOutcome::Rejected,
            elem,
            assigned_tag: 0,
            removed_count: 0,
            elements,
            live_count,
            tombstone_count,
        };
        (state, step_rec)
    } else {
        let next_live: Vec<TagPair> = state
            .live
            .iter()
            .copied()
            .filter(|pair| pair.elem != elem)
            .collect();
        let next_tombstones = union_pairs(&state.tombstones, &observed);
        let elements = elements_of(&next_live);
        let live_count = len_as_u64(next_live.len());
        let tombstone_count = len_as_u64(next_tombstones.len());
        let next_state = OrSetState {
            live: next_live,
            tombstones: next_tombstones,
        };
        let step_rec = OrSetStep {
            kind: OrSetOpKind::Remove,
            outcome: StepOutcome::Applied,
            elem,
            assigned_tag: 0,
            removed_count: len_as_u64(observed.len()),
            elements,
            live_count,
            tombstone_count,
        };
        (next_state, step_rec)
    }
}

/// Applies one [`OrSetOp`] to `state`, returning the updated state and trace step.
#[must_use]
pub fn step(state: OrSetState, op: &OrSetOp) -> (OrSetState, OrSetStep) {
    match op.kind {
        OrSetOpKind::Add => apply_add(state, op.elem),
        OrSetOpKind::Remove => apply_remove(state, op.elem),
        OrSetOpKind::Merge => {
            let peer = OrSetState {
                live: op.peer_live.clone(),
                tombstones: op.peer_tombstones.clone(),
            };
            let next_state = merge_states(&state, &peer);
            let elements = elements_of(&next_state.live);
            let live_count = len_as_u64(next_state.live.len());
            let tombstone_count = len_as_u64(next_state.tombstones.len());
            let step_rec = OrSetStep {
                kind: OrSetOpKind::Merge,
                outcome: StepOutcome::Applied,
                elem: op.elem,
                assigned_tag: 0,
                removed_count: 0,
                elements,
                live_count,
                tombstone_count,
            };
            (next_state, step_rec)
        }
    }
}

/// Evaluates a [`SpecInput`] trace after verifying all integer fields satisfy `<= MAX_SAFE_INT`.
///
/// # Errors
///
/// Returns an error string if any element or tag in `initial` or `operations` exceeds [`MAX_SAFE_INT`].
pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    check_safe_pairs("initial.live", &input.initial.live)?;
    check_safe_pairs("initial.tombstones", &input.initial.tombstones)?;
    for (idx, op) in input.operations.iter().enumerate() {
        check_safe_field(&format!("operations[{idx}].elem"), op.elem)?;
        check_safe_pairs(&format!("operations[{idx}].peerLive"), &op.peer_live)?;
        check_safe_pairs(
            &format!("operations[{idx}].peerTombstones"),
            &op.peer_tombstones,
        )?;
    }

    let mut state = init_state(&input.initial);
    let mut steps = Vec::with_capacity(input.operations.len());
    let mut applied_count = 0_u64;
    let mut rejected_count = 0_u64;

    for op in &input.operations {
        let (next_state, rec) = step(state, op);
        state = next_state;
        match rec.outcome {
            StepOutcome::Applied => applied_count += 1,
            StepOutcome::Rejected => rejected_count += 1,
        }
        steps.push(rec);
    }

    let final_elements = elements_of(&state.live);
    Ok(SpecOutput {
        final_state: state,
        final_elements,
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
