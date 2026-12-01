//! Nginx Smooth Weighted Round-Robin scheduler matching `specs/27-smooth-wrr.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{MAX_SAFE_INT, WireError, deserialize_safe_u64, from_json_strict};

pub const SPEC_SLUG: &str = "smooth-wrr";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct NodeWeight {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub node_id: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub weight: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct RouteRequest {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub request_id: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum ConfigStatus {
    Valid,
    EmptyNodes,
    ZeroWeight,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum WeightSign {
    NonNegative,
    Negative,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SignedWeight {
    pub sign: WeightSign,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub magnitude_capped: u64,
    pub overflowed: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct WrrStep {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub request_id: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub selected_index: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub selected_node_id: u64,
    pub current_weights: Vec<SignedWeight>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    pub nodes: Vec<NodeWeight>,
    pub requests: Vec<RouteRequest>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    pub status: ConfigStatus,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub total_weight_capped: u64,
    pub total_weight_overflowed: bool,
    #[serde(deserialize_with = "deserialize_safe_u64_vec_import_free")]
    pub selected_node_ids: Vec<u64>,
    pub final_weights: Vec<SignedWeight>,
    pub steps: Vec<WrrStep>,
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

pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
