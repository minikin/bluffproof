//! Consistent hash ring lookup matching `specs/29-consistent-hash.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{
    MAX_SAFE_INT, WireError, deserialize_safe_u64, deserialize_safe_u64_vec, from_json_strict,
};

/// Canonical kebab-case specification identifier.
pub const SPEC_SLUG: &str = "consistent-hash";

/// Virtual node placement on the consistent hash ring.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct VNode {
    /// Position of this virtual node on the ring.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub hash: u64,
    /// Physical node identifier associated with this virtual node.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub node_id: u64,
}

/// Top-level input payload for consistent hash ring lookup.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    /// Virtual nodes forming the hash ring.
    pub vnodes: Vec<VNode>,
    /// Hash value of the key being routed.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub key_hash: u64,
    /// Maximum number of distinct physical nodes to select.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub replication_factor: u64,
}

/// Deterministic lookup result returned by [`evaluate`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    /// Ordered distinct physical `nodeId`s selected clockwise around the ring.
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub replicas: Vec<u64>,
    /// Number of distinct physical `nodeId`s across all input vnodes.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub distinct_node_count: u64,
    /// Number of replicas returned (`replicas.len()`).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub returned_count: u64,
    /// Starting index in the sorted ring (`0` if empty or wrapped past the highest vnode hash).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub start_index: u64,
    /// Whether `keyHash` exceeded every vnode hash and wrapped around to index `0`.
    pub wrapped_start: bool,
}

fn check_safe_field(field: &str, value: u64) -> Result<(), WireError> {
    if value > MAX_SAFE_INT {
        return Err(WireError::Range(format!(
            "field '{field}' value {value} exceeds MAX_SAFE_INT ({MAX_SAFE_INT})"
        )));
    }
    Ok(())
}

fn find_start(key_hash: u64, ring: &[VNode]) -> (usize, bool) {
    if ring.is_empty() {
        return (0, false);
    }
    for (idx, vnode) in ring.iter().enumerate() {
        if key_hash <= vnode.hash {
            return (idx, false);
        }
    }
    (0, true)
}

fn count_distinct_nodes(ring: &[VNode]) -> usize {
    let mut seen: Vec<u64> = Vec::new();
    for vnode in ring {
        if !seen.contains(&vnode.node_id) {
            seen.push(vnode.node_id);
        }
    }
    seen.len()
}

/// Evaluates consistent hash ring lookup after validating safe-integer bounds.
///
/// # Errors
///
/// Returns an error string if any vnode hash, node ID, key hash, or replication factor exceeds
/// [`MAX_SAFE_INT`].
pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    for (idx, vnode) in input.vnodes.iter().enumerate() {
        check_safe_field(&format!("vnodes[{idx}].hash"), vnode.hash)?;
        check_safe_field(&format!("vnodes[{idx}].nodeId"), vnode.node_id)?;
    }
    check_safe_field("payload.keyHash", input.key_hash)?;
    check_safe_field("payload.replicationFactor", input.replication_factor)?;

    let mut ring = input.vnodes.clone();
    ring.sort_by_key(|vnode| vnode.hash);

    let (start_idx, wrapped_start) = find_start(input.key_hash, &ring);
    let distinct_count = count_distinct_nodes(&ring);
    let limit = usize::try_from(input.replication_factor)
        .unwrap_or(usize::MAX)
        .min(distinct_count);

    let mut replicas = Vec::with_capacity(limit);
    if limit > 0 && !ring.is_empty() {
        let rotated = ring[start_idx..].iter().chain(ring[..start_idx].iter());
        for vnode in rotated {
            if replicas.len() >= limit {
                break;
            }
            if !replicas.contains(&vnode.node_id) {
                replicas.push(vnode.node_id);
            }
        }
    }

    let returned_count = u64::try_from(replicas.len()).unwrap_or(MAX_SAFE_INT);
    let distinct_node_count = u64::try_from(distinct_count).unwrap_or(MAX_SAFE_INT);
    let start_index = u64::try_from(start_idx).unwrap_or(MAX_SAFE_INT);

    Ok(SpecOutput {
        replicas,
        distinct_node_count,
        returned_count,
        start_index,
        wrapped_start,
    })
}

/// Parses raw JSON strictly (canonical unsigned integers, exact keys) and evaluates it.
///
/// # Errors
///
/// Returns an error string if raw JSON uses non-canonical integer tokens, unknown or missing keys,
/// or out-of-range integer values above [`MAX_SAFE_INT`].
pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
