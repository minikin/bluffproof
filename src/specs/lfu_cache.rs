//! Bounded LFU cache with LRU recency tie-breaking matching `specs/26-lfu-cache.md`.

use serde::{Deserialize, Deserializer, Serialize};

use crate::wire::{MAX_SAFE_INT, WireError, deserialize_safe_u64, from_json_strict};

pub const SPEC_SLUG: &str = "lfu-cache";

fn deserialize_safe_option_u64<'de, D>(deserializer: D) -> Result<Option<u64>, D::Error>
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
pub enum OpKind {
    Get,
    Put,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct CacheOp {
    pub kind: OpKind,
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
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub freq: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub seq: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum OpOutcome {
    Hit,
    Missed,
    Updated,
    Inserted,
    EvictedAndInserted,
    Ignored,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct StepResult {
    pub kind: OpKind,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub key: u64,
    pub outcome: OpOutcome,
    #[serde(deserialize_with = "deserialize_safe_option_u64")]
    pub found_value: Option<u64>,
    #[serde(deserialize_with = "deserialize_safe_option_u64")]
    pub evicted_key: Option<u64>,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub cache_len: u64,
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
    pub final_entries: Vec<CacheEntry>,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub final_len: u64,
    pub steps: Vec<StepResult>,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub hit_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub miss_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub eviction_count: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct CacheState {
    pub entries: Vec<CacheEntry>,
    pub seq: u64,
}

fn check_safe_field(field: &str, value: u64) -> Result<(), WireError> {
    if value > MAX_SAFE_INT {
        return Err(WireError::Range(format!(
            "field '{field}' value {value} exceeds MAX_SAFE_INT ({MAX_SAFE_INT})"
        )));
    }
    Ok(())
}

fn evict_better(cand: CacheEntry, cur: CacheEntry) -> bool {
    cand.freq < cur.freq || (cand.freq == cur.freq && cand.seq < cur.seq)
}

fn find_victim_key(entries: &[CacheEntry]) -> Option<u64> {
    let mut best = *entries.first()?;
    for &entry in entries.iter().skip(1) {
        if evict_better(entry, best) {
            best = entry;
        }
    }
    Some(best.key)
}

fn step_get(state: &mut CacheState, key: u64) -> StepResult {
    if let Some(entry) = state.entries.iter_mut().find(|e| e.key == key) {
        state.seq = state.seq.saturating_add(1);
        entry.freq = entry.freq.saturating_add(1);
        entry.seq = state.seq;
        let found = entry.value;
        return StepResult {
            kind: OpKind::Get,
            key,
            outcome: OpOutcome::Hit,
            found_value: Some(found),
            evicted_key: None,
            cache_len: u64::try_from(state.entries.len()).unwrap_or(MAX_SAFE_INT),
        };
    }

    StepResult {
        kind: OpKind::Get,
        key,
        outcome: OpOutcome::Missed,
        found_value: None,
        evicted_key: None,
        cache_len: u64::try_from(state.entries.len()).unwrap_or(MAX_SAFE_INT),
    }
}

fn step_put(capacity: u64, state: &mut CacheState, key: u64, value: u64) -> StepResult {
    if capacity == 0 {
        return StepResult {
            kind: OpKind::Put,
            key,
            outcome: OpOutcome::Ignored,
            found_value: None,
            evicted_key: None,
            cache_len: u64::try_from(state.entries.len()).unwrap_or(MAX_SAFE_INT),
        };
    }

    state.seq = state.seq.saturating_add(1);
    let next_seq = state.seq;
    if let Some(entry) = state.entries.iter_mut().find(|e| e.key == key) {
        entry.value = value;
        entry.freq = entry.freq.saturating_add(1);
        entry.seq = next_seq;
        return StepResult {
            kind: OpKind::Put,
            key,
            outcome: OpOutcome::Updated,
            found_value: None,
            evicted_key: None,
            cache_len: u64::try_from(state.entries.len()).unwrap_or(MAX_SAFE_INT),
        };
    }

    let new_entry = CacheEntry {
        key,
        value,
        freq: 1,
        seq: next_seq,
    };
    let current_len = u64::try_from(state.entries.len()).unwrap_or(u64::MAX);
    if current_len < capacity {
        state.entries.push(new_entry);
        return StepResult {
            kind: OpKind::Put,
            key,
            outcome: OpOutcome::Inserted,
            found_value: None,
            evicted_key: None,
            cache_len: u64::try_from(state.entries.len()).unwrap_or(MAX_SAFE_INT),
        };
    }

    if let Some(victim_key) = find_victim_key(&state.entries) {
        state.entries.retain(|e| e.key != victim_key);
        state.entries.push(new_entry);
        return StepResult {
            kind: OpKind::Put,
            key,
            outcome: OpOutcome::EvictedAndInserted,
            found_value: None,
            evicted_key: Some(victim_key),
            cache_len: u64::try_from(state.entries.len()).unwrap_or(MAX_SAFE_INT),
        };
    }

    StepResult {
        kind: OpKind::Put,
        key,
        outcome: OpOutcome::Ignored,
        found_value: None,
        evicted_key: None,
        cache_len: 0,
    }
}

#[must_use]
pub fn step(capacity: u64, mut state: CacheState, op: CacheOp) -> (CacheState, StepResult) {
    let record = match op.kind {
        OpKind::Get => step_get(&mut state, op.key),
        OpKind::Put => step_put(capacity, &mut state, op.key, op.value),
    };
    (state, record)
}

pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    check_safe_field("capacity", input.capacity)?;
    for (idx, op) in input.ops.iter().enumerate() {
        check_safe_field(&format!("ops[{idx}].key"), op.key)?;
        check_safe_field(&format!("ops[{idx}].value"), op.value)?;
    }

    let mut state = CacheState::default();
    let mut steps = Vec::with_capacity(input.ops.len());
    let mut hit_count = 0_u64;
    let mut miss_count = 0_u64;
    let mut eviction_count = 0_u64;

    for &op in &input.ops {
        let (next_state, record) = step(input.capacity, state, op);
        state = next_state;
        match record.outcome {
            OpOutcome::Hit => hit_count += 1,
            OpOutcome::Missed => miss_count += 1,
            OpOutcome::EvictedAndInserted => eviction_count += 1,
            OpOutcome::Updated | OpOutcome::Inserted | OpOutcome::Ignored => {}
        }
        steps.push(record);
    }

    let final_len = u64::try_from(state.entries.len()).unwrap_or(MAX_SAFE_INT);
    Ok(SpecOutput {
        final_entries: state.entries,
        final_len,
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
