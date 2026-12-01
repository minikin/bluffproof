//! Bounded LRU cache matching `specs/25-lru-cache.md`.

use serde::{Deserialize, Deserializer, Serialize};

use crate::wire::{MAX_SAFE_INT, WireError, deserialize_safe_u64, from_json_strict};

pub const SPEC_SLUG: &str = "lru-cache";

fn deserialize_safe_opt_u64<'de, D>(deserializer: D) -> Result<Option<u64>, D::Error>
where
    D: Deserializer<'de>,
{
    let value = Option::<u64>::deserialize(deserializer)?;
    if let Some(v) = value
        && v > MAX_SAFE_INT
    {
        return Err(serde::de::Error::custom(format!(
            "integer value {v} exceeds MAX_SAFE_INT ({MAX_SAFE_INT})"
        )));
    }
    Ok(value)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum CacheOpKind {
    Get,
    Put,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct CacheOp {
    pub kind: CacheOpKind,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub key: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub value: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct CacheEntry {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub key: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub value: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum StepOutcome {
    Hit,
    Miss,
    Inserted,
    Updated,
    Evicted,
    Ignored,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct CacheStep {
    pub kind: CacheOpKind,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub key: u64,
    pub outcome: StepOutcome,
    #[serde(deserialize_with = "deserialize_safe_opt_u64")]
    pub found_value: Option<u64>,
    #[serde(deserialize_with = "deserialize_safe_opt_u64")]
    pub evicted_key: Option<u64>,
    pub order_keys: Vec<u64>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub capacity: u64,
    pub ops: Vec<CacheOp>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub capacity: u64,
    pub entries: Vec<CacheEntry>,
    pub order_keys: Vec<u64>,
    pub steps: Vec<CacheStep>,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub hit_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub miss_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub eviction_count: u64,
}

fn check_safe_field(field: &str, val: u64) -> Result<(), WireError> {
    if val > MAX_SAFE_INT {
        return Err(WireError::Range(format!(
            "field '{field}' value {val} exceeds MAX_SAFE_INT ({MAX_SAFE_INT})"
        )));
    }
    Ok(())
}

fn keys_of(entries: &[CacheEntry]) -> Vec<u64> {
    entries.iter().map(|entry| entry.key).collect()
}

fn apply_get(entries: &mut Vec<CacheEntry>, key: u64) -> CacheStep {
    if let Some(pos) = entries.iter().position(|entry| entry.key == key) {
        let found = entries.remove(pos);
        entries.insert(0, found);
        CacheStep {
            kind: CacheOpKind::Get,
            key,
            outcome: StepOutcome::Hit,
            found_value: Some(found.value),
            evicted_key: None,
            order_keys: keys_of(entries),
        }
    } else {
        CacheStep {
            kind: CacheOpKind::Get,
            key,
            outcome: StepOutcome::Miss,
            found_value: None,
            evicted_key: None,
            order_keys: keys_of(entries),
        }
    }
}

fn apply_put(capacity: u64, entries: &mut Vec<CacheEntry>, key: u64, value: u64) -> CacheStep {
    if capacity == 0 {
        return CacheStep {
            kind: CacheOpKind::Put,
            key,
            outcome: StepOutcome::Ignored,
            found_value: None,
            evicted_key: None,
            order_keys: keys_of(entries),
        };
    }

    if let Some(pos) = entries.iter().position(|entry| entry.key == key) {
        entries.remove(pos);
        entries.insert(0, CacheEntry { key, value });
        return CacheStep {
            kind: CacheOpKind::Put,
            key,
            outcome: StepOutcome::Updated,
            found_value: None,
            evicted_key: None,
            order_keys: keys_of(entries),
        };
    }

    let current_len = u64::try_from(entries.len()).unwrap_or(u64::MAX);
    if current_len < capacity {
        entries.insert(0, CacheEntry { key, value });
        return CacheStep {
            kind: CacheOpKind::Put,
            key,
            outcome: StepOutcome::Inserted,
            found_value: None,
            evicted_key: None,
            order_keys: keys_of(entries),
        };
    }

    let evicted_key = entries.pop().map(|entry| entry.key);
    entries.insert(0, CacheEntry { key, value });
    CacheStep {
        kind: CacheOpKind::Put,
        key,
        outcome: StepOutcome::Evicted,
        found_value: None,
        evicted_key,
        order_keys: keys_of(entries),
    }
}

#[must_use]
pub fn step(
    capacity: u64,
    mut entries: Vec<CacheEntry>,
    op: CacheOp,
) -> (Vec<CacheEntry>, CacheStep) {
    let rec = match op.kind {
        CacheOpKind::Get => apply_get(&mut entries, op.key),
        CacheOpKind::Put => apply_put(capacity, &mut entries, op.key, op.value),
    };
    (entries, rec)
}

pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    check_safe_field("capacity", input.capacity)?;
    for (idx, op) in input.ops.iter().enumerate() {
        check_safe_field(&format!("ops[{idx}].key"), op.key)?;
        check_safe_field(&format!("ops[{idx}].value"), op.value)?;
    }

    let mut entries = Vec::new();
    let mut steps = Vec::with_capacity(input.ops.len());
    let mut hit_count = 0_u64;
    let mut miss_count = 0_u64;
    let mut eviction_count = 0_u64;

    for &op in &input.ops {
        let (next_entries, rec) = step(input.capacity, entries, op);
        entries = next_entries;
        match rec.outcome {
            StepOutcome::Hit => hit_count += 1,
            StepOutcome::Miss => miss_count += 1,
            StepOutcome::Evicted => eviction_count += 1,
            StepOutcome::Inserted | StepOutcome::Updated | StepOutcome::Ignored => {}
        }
        steps.push(rec);
    }

    let order_keys = keys_of(&entries);
    Ok(SpecOutput {
        capacity: input.capacity,
        entries,
        order_keys,
        steps,
        hit_count,
        miss_count,
        eviction_count,
    })
}

pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
