//! RFC 7396 JSON Merge Patch over sorted key-value maps matching `specs/12-json-merge-patch.md`.

use std::cmp::Ordering;

use serde::{Deserialize, Serialize};

use crate::wire::{MAX_SAFE_INT, WireError, deserialize_safe_u64, from_json_strict};

pub const SPEC_SLUG: &str = "json-merge-patch";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum ValueKind {
    Uint,
    Str,
    Bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct MapEntry {
    pub key: String,
    pub kind: ValueKind,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub uint_val: u64,
    pub str_val: String,
    pub bool_val: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum PatchOp {
    SetUint,
    SetStr,
    SetBool,
    DeleteNull,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct PatchEntry {
    pub key: String,
    pub op: PatchOp,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub uint_val: u64,
    pub str_val: String,
    pub bool_val: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum PatchOutcome {
    Added,
    Updated,
    Removed,
    NoopDelete,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct PatchTrace {
    pub key: String,
    pub op: PatchOp,
    pub outcome: PatchOutcome,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    pub target: Vec<MapEntry>,
    pub patch: Vec<PatchEntry>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub initial_entry_count: u64,
    pub final_entries: Vec<MapEntry>,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub final_entry_count: u64,
    pub traces: Vec<PatchTrace>,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub added_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub updated_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub removed_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub noop_delete_count: u64,
}

fn check_safe_u64(field: &str, value: u64) -> Result<(), WireError> {
    if value > MAX_SAFE_INT {
        return Err(WireError::Range(format!(
            "field '{field}' value {value} exceeds MAX_SAFE_INT ({MAX_SAFE_INT})"
        )));
    }
    Ok(())
}

fn validate_input(input: &SpecInput) -> Result<(), WireError> {
    for (idx, entry) in input.target.iter().enumerate() {
        check_safe_u64(&format!("target[{idx}].uintVal"), entry.uint_val)?;
    }
    for (idx, entry) in input.patch.iter().enumerate() {
        check_safe_u64(&format!("patch[{idx}].uintVal"), entry.uint_val)?;
    }
    Ok(())
}

fn normalize_entry(entry: &MapEntry) -> MapEntry {
    match entry.kind {
        ValueKind::Uint => MapEntry {
            key: entry.key.clone(),
            kind: ValueKind::Uint,
            uint_val: entry.uint_val,
            str_val: String::new(),
            bool_val: false,
        },
        ValueKind::Str => MapEntry {
            key: entry.key.clone(),
            kind: ValueKind::Str,
            uint_val: 0,
            str_val: entry.str_val.clone(),
            bool_val: false,
        },
        ValueKind::Bool => MapEntry {
            key: entry.key.clone(),
            kind: ValueKind::Bool,
            uint_val: 0,
            str_val: String::new(),
            bool_val: entry.bool_val,
        },
    }
}

fn patch_to_entry(patch: &PatchEntry) -> MapEntry {
    match patch.op {
        PatchOp::SetUint | PatchOp::DeleteNull => MapEntry {
            key: patch.key.clone(),
            kind: ValueKind::Uint,
            uint_val: if patch.op == PatchOp::SetUint {
                patch.uint_val
            } else {
                0
            },
            str_val: String::new(),
            bool_val: false,
        },
        PatchOp::SetStr => MapEntry {
            key: patch.key.clone(),
            kind: ValueKind::Str,
            uint_val: 0,
            str_val: patch.str_val.clone(),
            bool_val: false,
        },
        PatchOp::SetBool => MapEntry {
            key: patch.key.clone(),
            kind: ValueKind::Bool,
            uint_val: 0,
            str_val: String::new(),
            bool_val: patch.bool_val,
        },
    }
}

fn upsert_sorted(entries: &mut Vec<MapEntry>, entry: MapEntry) -> bool {
    let mut insert_at = entries.len();
    for (idx, existing) in entries.iter().enumerate() {
        match entry.key.cmp(&existing.key) {
            Ordering::Less => {
                insert_at = idx;
                break;
            }
            Ordering::Equal => {
                entries[idx] = entry;
                return false;
            }
            Ordering::Greater => {}
        }
    }
    entries.insert(insert_at, entry);
    true
}

fn delete_sorted(entries: &mut Vec<MapEntry>, key: &str) -> bool {
    for (idx, existing) in entries.iter().enumerate() {
        match key.cmp(&existing.key) {
            Ordering::Less => return false,
            Ordering::Equal => {
                entries.remove(idx);
                return true;
            }
            Ordering::Greater => {}
        }
    }
    false
}

pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    validate_input(input)?;
    let mut map: Vec<MapEntry> = Vec::with_capacity(input.target.len());
    for entry in &input.target {
        let _ = upsert_sorted(&mut map, normalize_entry(entry));
    }
    let initial_entry_count = u64::try_from(map.len()).unwrap_or(MAX_SAFE_INT);

    let mut traces = Vec::with_capacity(input.patch.len());
    let mut added_count: u64 = 0;
    let mut updated_count: u64 = 0;
    let mut removed_count: u64 = 0;
    let mut noop_delete_count: u64 = 0;

    for patch in &input.patch {
        let outcome = match patch.op {
            PatchOp::DeleteNull => {
                if delete_sorted(&mut map, &patch.key) {
                    removed_count += 1;
                    PatchOutcome::Removed
                } else {
                    noop_delete_count += 1;
                    PatchOutcome::NoopDelete
                }
            }
            PatchOp::SetUint | PatchOp::SetStr | PatchOp::SetBool => {
                if upsert_sorted(&mut map, patch_to_entry(patch)) {
                    added_count += 1;
                    PatchOutcome::Added
                } else {
                    updated_count += 1;
                    PatchOutcome::Updated
                }
            }
        };
        traces.push(PatchTrace {
            key: patch.key.clone(),
            op: patch.op,
            outcome,
        });
    }

    let final_entry_count = u64::try_from(map.len()).unwrap_or(MAX_SAFE_INT);
    Ok(SpecOutput {
        initial_entry_count,
        final_entries: map,
        final_entry_count,
        traces,
        added_count,
        updated_count,
        removed_count,
        noop_delete_count,
    })
}

pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
