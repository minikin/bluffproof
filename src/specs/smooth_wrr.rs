//! Nginx Smooth Weighted Round-Robin scheduler matching `specs/27-smooth-wrr.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{MAX_SAFE_INT, WireError, deserialize_safe_u64, from_json_strict};

/// Specification slug for the Nginx Smooth Weighted Round-Robin scheduler.
pub const SPEC_SLUG: &str = "smooth-wrr";

/// Weighted backend node configuration entry.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct NodeWeight {
    /// Logical node identifier.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub node_id: u64,
    /// Configured static scheduling weight (`> 0` for valid configurations).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub weight: u64,
}

/// Incoming routing request identifier.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct RouteRequest {
    /// Request sequence or correlation identifier.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub request_id: u64,
}

/// Configuration validation status for Smooth WRR.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum ConfigStatus {
    /// All nodes have positive weights and scheduling executed.
    Valid,
    /// Node list was empty.
    EmptyNodes,
    /// At least one node specified a zero weight.
    ZeroWeight,
}

/// Sign tag for serialized signed dynamic weights.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum WeightSign {
    /// Weight is greater than or equal to zero.
    NonNegative,
    /// Weight is strictly negative.
    Negative,
}

/// Wire-safe encoding of a signed dynamic node weight.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SignedWeight {
    /// Sign of the dynamic weight (`nonNegative` for `0`).
    pub sign: WeightSign,
    /// Absolute value clamped to [`MAX_SAFE_INT`].
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub magnitude_capped: u64,
    /// Whether the exact magnitude exceeded [`MAX_SAFE_INT`].
    pub overflowed: bool,
}

/// Per-request Smooth WRR selection record.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct WrrStep {
    /// Echoed request identifier.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub request_id: u64,
    /// Zero-based index of the selected node (`< nodes.len()`).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub selected_index: u64,
    /// Node ID of the selected node.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub selected_node_id: u64,
    /// Post-step `currentWeight` vector encoded as [`SignedWeight`]s.
    pub current_weights: Vec<SignedWeight>,
}

/// Top-level input batch for the Smooth WRR scheduler.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    /// Backend node weight configuration.
    pub nodes: Vec<NodeWeight>,
    /// Ordered sequence of routing requests.
    pub requests: Vec<RouteRequest>,
}

/// Top-level output emitted by [`evaluate`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    /// Configuration validation status.
    pub status: ConfigStatus,
    /// Sum of node weights clamped to [`MAX_SAFE_INT`].
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub total_weight_capped: u64,
    /// Whether the exact sum of weights exceeded [`MAX_SAFE_INT`].
    pub total_weight_overflowed: bool,
    /// Selected `nodeId` sequence in request order.
    #[serde(deserialize_with = "deserialize_safe_u64_vec_import_free")]
    pub selected_node_ids: Vec<u64>,
    /// Final `currentWeight` vector encoded as [`SignedWeight`]s.
    pub final_weights: Vec<SignedWeight>,
    /// Detailed per-request trace records.
    pub steps: Vec<WrrStep>,
    /// Whether the exact final `currentWeight` vector sums to zero.
    pub zero_sum_invariant: bool,
}

fn deserialize_safe_u64_vec_import_free<'de, D>(deserializer: D) -> Result<Vec<u64>, D::Error>
where
    D: serde::Deserializer<'de>,
{
    crate::wire::deserialize_safe_u64_vec(deserializer)
}

fn check_safe_field(field: &str, value: u64) -> Result<(), WireError> {
    if value > MAX_SAFE_INT {
        return Err(WireError::Range(format!(
            "field '{field}' value {value} exceeds MAX_SAFE_INT ({MAX_SAFE_INT})"
        )));
    }
    Ok(())
}

/// Encodes an exact `i128` dynamic weight into a wire-safe [`SignedWeight`].
#[must_use]
pub fn to_signed_weight(value: i128) -> SignedWeight {
    let mag = value.unsigned_abs();
    let cap = u128::from(MAX_SAFE_INT);
    let sign = if value < 0 {
        WeightSign::Negative
    } else {
        WeightSign::NonNegative
    };
    SignedWeight {
        sign,
        magnitude_capped: u64::try_from(mag.min(cap)).unwrap_or(MAX_SAFE_INT),
        overflowed: mag > cap,
    }
}

fn step_weights(
    nodes: &[NodeWeight],
    total_weight: i128,
    cw: &mut [i128],
) -> Result<usize, WireError> {
    for (slot, node) in cw.iter_mut().zip(nodes.iter()) {
        *slot = slot.checked_add(i128::from(node.weight)).ok_or_else(|| {
            WireError::Range(String::from(
                "smooth-wrr weight accumulation overflowed i128",
            ))
        })?;
    }

    let mut best_idx = 0_usize;
    let mut best_val = *cw
        .first()
        .ok_or_else(|| WireError::Range(String::from("smooth-wrr node list cannot be empty")))?;
    for (idx, &val) in cw.iter().enumerate().skip(1) {
        if val > best_val {
            best_idx = idx;
            best_val = val;
        }
    }

    let winner = cw
        .get_mut(best_idx)
        .ok_or_else(|| WireError::Range(String::from("smooth-wrr selected index out of range")))?;
    *winner = winner
        .checked_sub(total_weight)
        .ok_or_else(|| WireError::Range(String::from("smooth-wrr subtraction overflowed i128")))?;
    Ok(best_idx)
}

fn empty_output(status: ConfigStatus) -> SpecOutput {
    SpecOutput {
        status,
        total_weight_capped: 0,
        total_weight_overflowed: false,
        selected_node_ids: Vec::new(),
        final_weights: Vec::new(),
        steps: Vec::new(),
        zero_sum_invariant: true,
    }
}

/// Evaluates a [`SpecInput`] Smooth WRR schedule after validating all safe-integer bounds.
///
/// # Errors
///
/// Returns an error string if any node or request integer exceeds [`MAX_SAFE_INT`] or if weight
/// arithmetic exceeds `i128` range.
pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    for (idx, node) in input.nodes.iter().enumerate() {
        check_safe_field(&format!("nodes[{idx}].nodeId"), node.node_id)?;
        check_safe_field(&format!("nodes[{idx}].weight"), node.weight)?;
    }
    for (idx, req) in input.requests.iter().enumerate() {
        check_safe_field(&format!("requests[{idx}].requestId"), req.request_id)?;
    }

    if input.nodes.is_empty() {
        return Ok(empty_output(ConfigStatus::EmptyNodes));
    }
    if input.nodes.iter().any(|n| n.weight == 0) {
        return Ok(empty_output(ConfigStatus::ZeroWeight));
    }

    let mut total_weight_u128 = 0_u128;
    for node in &input.nodes {
        total_weight_u128 = total_weight_u128
            .checked_add(u128::from(node.weight))
            .ok_or_else(|| {
                WireError::Range(String::from("smooth-wrr totalWeight overflowed u128"))
            })?;
    }
    let total_weight = i128::try_from(total_weight_u128)
        .map_err(|_| WireError::Range(String::from("smooth-wrr totalWeight overflowed i128")))?;
    let cap = u128::from(MAX_SAFE_INT);
    let total_weight_capped = u64::try_from(total_weight_u128.min(cap)).unwrap_or(MAX_SAFE_INT);
    let total_weight_overflowed = total_weight_u128 > cap;

    let mut cw = vec![0_i128; input.nodes.len()];
    let mut selected_node_ids = Vec::with_capacity(input.requests.len());
    let mut steps = Vec::with_capacity(input.requests.len());

    for req in &input.requests {
        let best_idx = step_weights(&input.nodes, total_weight, &mut cw)?;
        let node_id = input.nodes[best_idx].node_id;
        let selected_index = u64::try_from(best_idx).map_err(|_| {
            WireError::Range(String::from("smooth-wrr selected index overflowed u64"))
        })?;
        selected_node_ids.push(node_id);
        steps.push(WrrStep {
            request_id: req.request_id,
            selected_index,
            selected_node_id: node_id,
            current_weights: cw.iter().copied().map(to_signed_weight).collect(),
        });
    }

    let zero_sum_invariant = cw.iter().copied().sum::<i128>() == 0;
    let final_weights = cw.iter().copied().map(to_signed_weight).collect();

    Ok(SpecOutput {
        status: ConfigStatus::Valid,
        total_weight_capped,
        total_weight_overflowed,
        selected_node_ids,
        final_weights,
        steps,
        zero_sum_invariant,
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
