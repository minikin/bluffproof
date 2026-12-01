//! Bounded LRU cache matching `specs/25-lru-cache.md`.

use serde::{Deserialize, Deserializer, Serialize};

use crate::wire::{MAX_SAFE_INT, WireError, deserialize_safe_u64, from_json_strict};

/// Specification slug for the bounded LRU cache.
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

/// Operation variant supported by the LRU cache.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum CacheOpKind {
    /// Look up `key` and promote to MRU on hit.
    Get,
    /// Insert or update `(key, value)` at MRU, evicting LRU if full.
    Put,
}

/// Single LRU cache operation input record.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct CacheOp {
    /// Operation kind.
    pub kind: CacheOpKind,
    /// Target cache key.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub key: u64,
    /// Value to store on `Put` (ignored on `Get`).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub value: u64,
}

/// Cached `(key, value)` entry stored in MRU-to-LRU order.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct CacheEntry {
    /// Entry key.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub key: u64,
    /// Entry value.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub value: u64,
}

/// Outcome recorded for each cache operation step.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum StepOutcome {
    /// `Get` found `key` and promoted it to MRU.
    Hit,
    /// `Get` did not find `key`.
    Miss,
    /// `Put` inserted a fresh key while under capacity.
    Inserted,
    /// `Put` updated an existing key and promoted it to MRU.
    Updated,
    /// `Put` inserted a fresh key at full capacity and evicted the LRU tail.
    Evicted,
    /// `Put` was ignored because `capacity == 0`.
    Ignored,
}

/// Per-operation evaluation trace record.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct CacheStep {
    /// Input operation kind.
    pub kind: CacheOpKind,
    /// Input operation key.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub key: u64,
    /// Outcome produced by executing the operation.
    pub outcome: StepOutcome,
    /// Found value on `StepOutcome::Hit`, or `None` otherwise.
    #[serde(deserialize_with = "deserialize_safe_opt_u64")]
    pub found_value: Option<u64>,
    /// Key evicted from the LRU tail on `StepOutcome::Evicted`, or `None` otherwise.
    #[serde(deserialize_with = "deserialize_safe_opt_u64")]
    pub evicted_key: Option<u64>,
    /// Exact MRU-to-LRU key order immediately after this step.
    pub order_keys: Vec<u64>,
}

/// Top-level input payload for [`evaluate`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    /// Maximum number of entries retained by the cache.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub capacity: u64,
    /// Ordered sequence of cache operations.
    pub ops: Vec<CacheOp>,
}

/// Top-level output emitted by [`evaluate`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    /// Cache capacity echoed from input.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub capacity: u64,
    /// Final cached entries in MRU-to-LRU order.
    pub entries: Vec<CacheEntry>,
    /// Final key sequence in MRU-to-LRU order.
    pub order_keys: Vec<u64>,
    /// Per-operation step records in input order.
    pub steps: Vec<CacheStep>,
    /// Count of `StepOutcome::Hit` steps.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub hit_count: u64,
    /// Count of `StepOutcome::Miss` steps.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub miss_count: u64,
    /// Count of `StepOutcome::Evicted` steps.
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

/// Applies one [`CacheOp`] to `entries` under `capacity`, returning the updated entries and step.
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

/// Evaluates a [`SpecInput`] LRU trace after verifying all safe-integer bounds.
///
/// # Errors
///
/// Returns an error string if `capacity` or any operation `key`/`value` exceeds [`MAX_SAFE_INT`].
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
