//! ITU-T I.371 leaky bucket queue meter matching `specs/02-leaky-bucket.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{MAX_SAFE_INT, WireError, deserialize_safe_u64, from_json_strict};

pub const SPEC_SLUG: &str = "leaky-bucket";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Config {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub capacity: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub leak_per_ms: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub initial_time_ms: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Op {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub id: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub timestamp_ms: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub amount: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Outcome {
    Accepted,
    Overflow,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct BucketState {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub queue: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub last_leak_ms: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Decision {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub id: u64,
    pub outcome: Outcome,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub queue_after: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub effective_time_ms: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    pub config: Config,
    pub ops: Vec<Op>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    pub final_state: BucketState,
    pub decisions: Vec<Decision>,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub accepted_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub overflow_count: u64,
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
    check_safe_u64("config.capacity", input.config.capacity)?;
    check_safe_u64("config.leakPerMs", input.config.leak_per_ms)?;
    check_safe_u64("config.initialTimeMs", input.config.initial_time_ms)?;
    for op in &input.ops {
        check_safe_u64("op.id", op.id)?;
        check_safe_u64("op.timestampMs", op.timestamp_ms)?;
        check_safe_u64("op.amount", op.amount)?;
    }
    Ok(())
}

#[must_use]
pub const fn init_state(config: Config) -> BucketState {
    BucketState {
        queue: 0,
        last_leak_ms: config.initial_time_ms,
    }
}

#[must_use]
pub fn drain(config: Config, state: BucketState, now_ms: u64) -> (u64, u64) {
    if now_ms <= state.last_leak_ms {
        return (state.queue, state.last_leak_ms);
    }
    let elapsed = u128::from(now_ms - state.last_leak_ms);
    let leaked = elapsed * u128::from(config.leak_per_ms);
    let drained_u128 = u128::from(state.queue).saturating_sub(leaked);
    let drained = u64::try_from(drained_u128).unwrap_or(0);
    (drained, now_ms)
}

#[must_use]
pub fn step(config: Config, state: BucketState, op: Op) -> (BucketState, Decision) {
    let (drained, effective_time_ms) = drain(config, state, op.timestamp_ms);
    let candidate = u128::from(drained) + u128::from(op.amount);
    if candidate <= u128::from(config.capacity) {
        let queue_after = drained + op.amount;
        let next_state = BucketState {
            queue: queue_after,
            last_leak_ms: effective_time_ms,
        };
        let decision = Decision {
            id: op.id,
            outcome: Outcome::Accepted,
            queue_after,
            effective_time_ms,
        };
        (next_state, decision)
    } else {
        let next_state = BucketState {
            queue: drained,
            last_leak_ms: effective_time_ms,
        };
        let decision = Decision {
            id: op.id,
            outcome: Outcome::Overflow,
            queue_after: drained,
            effective_time_ms,
        };
        (next_state, decision)
    }
}

pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    validate_input(input)?;
    let mut state = init_state(input.config);
    let mut decisions = Vec::with_capacity(input.ops.len());
    let mut accepted_count = 0_u64;
    let mut overflow_count = 0_u64;

    for &op in &input.ops {
        let (next_state, decision) = step(input.config, state, op);
        state = next_state;
        match decision.outcome {
            Outcome::Accepted => accepted_count += 1,
            Outcome::Overflow => overflow_count += 1,
        }
        decisions.push(decision);
    }

    Ok(SpecOutput {
        final_state: state,
        decisions,
        accepted_count,
        overflow_count,
    })
}

pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
