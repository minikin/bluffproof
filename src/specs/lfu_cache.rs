//! Bounded LFU cache with LRU recency tie-breaking matching `specs/26-lfu-cache.md`.

use serde::{Deserialize, Deserializer, Serialize};

use crate::wire::{MAX_SAFE_INT, WireError, deserialize_safe_u64, from_json_strict};

/// Specification slug for the bounded LFU cache.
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

/// Cache operation kind.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum OpKind {
    /// Lookup key and promote its frequency and sequence on hit.
    Get,
    /// Insert or update a key-value pair, evicting the min `(freq, seq)` victim when full.
    Put,
}

/// Single cache operation input record.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct CacheOp {
    /// Operation variant (`get` or `put`).
    pub kind: OpKind,
    /// Target cache key.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub key: u64,
    /// Associated value for `put` operations (`0` or ignored for `get`).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub value: u64,
}

/// Stored cache entry snapshot with frequency and recency metadata.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct CacheEntry {
    /// Entry key.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub key: u64,
    /// Current stored value.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub value: u64,
    /// Access frequency counter (`>= 1`).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub freq: u64,
    /// Monotonic sequence stamp of last access or insertion (`>= 1`).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub seq: u64,
}

/// Evaluation outcome for one cache operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum OpOutcome {
    /// `get` found the key in the cache.
    Hit,
    /// `get` did not find the key in the cache.
    Missed,
    /// `put` updated an existing key in place.
    Updated,
    /// `put` inserted a fresh key without eviction.
    Inserted,
    /// `put` evicted the min `(freq, seq)` victim and inserted a fresh key.
    EvictedAndInserted,
    /// `put` was ignored because `capacity == 0`.
    Ignored,
}

/// Per-operation evaluation trace record.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct StepResult {
    /// Input operation kind.
    pub kind: OpKind,
    /// Input key.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub key: u64,
    /// Resulting step outcome.
    pub outcome: OpOutcome,
    /// Value returned on a `get` hit, otherwise `None`.
    #[serde(deserialize_with = "deserialize_safe_option_u64")]
    pub found_value: Option<u64>,
    /// Key evicted when `outcome == OpOutcome::EvictedAndInserted`, otherwise `None`.
    #[serde(deserialize_with = "deserialize_safe_option_u64")]
    pub evicted_key: Option<u64>,
    /// Cache occupancy after this step.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub cache_len: u64,
}

/// Top-level input batch for the bounded LFU cache.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    /// Maximum number of entries retained in the cache.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub capacity: u64,
    /// Ordered sequence of cache operations to evaluate.
    pub ops: Vec<CacheOp>,
}

/// Top-level output emitted by [`evaluate`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    /// Final cached entries in canonical state order.
    pub final_entries: Vec<CacheEntry>,
    /// Final number of entries in the cache.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub final_len: u64,
    /// Per-operation trace records in input order.
    pub steps: Vec<StepResult>,
    /// Number of `OpOutcome::Hit` operations.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub hit_count: u64,
    /// Number of `OpOutcome::Missed` operations.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub miss_count: u64,
    /// Number of `OpOutcome::EvictedAndInserted` operations.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub eviction_count: u64,
}

/// Internal mutable cache state.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct CacheState {
    /// Cached entries in deterministic insertion/update order.
    pub entries: Vec<CacheEntry>,
    /// Last assigned monotonic access sequence number.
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

/// Applies one [`CacheOp`] to `state`, returning the updated state and step record.
#[must_use]
pub fn step(capacity: u64, mut state: CacheState, op: CacheOp) -> (CacheState, StepResult) {
    let record = match op.kind {
        OpKind::Get => step_get(&mut state, op.key),
        OpKind::Put => step_put(capacity, &mut state, op.key, op.value),
    };
    (state, record)
}

/// Evaluates a [`SpecInput`] cache workload after validating all safe-integer bounds.
///
/// # Errors
///
/// Returns an error string if `capacity` or any operation field exceeds [`MAX_SAFE_INT`].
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
