//! ITU-T I.371 leaky bucket queue meter matching `specs/02-leaky-bucket.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{MAX_SAFE_INT, WireError, deserialize_safe_u64, from_json_strict};

/// Specification identifier slug.
pub const SPEC_SLUG: &str = "leaky-bucket";

/// Leaky bucket configuration parameters.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Config {
    /// Maximum queue capacity in work units.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub capacity: u64,
    /// Work drained per millisecond elapsed after `last_leak_ms`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub leak_per_ms: u64,
    /// Initial monotonic clock timestamp in milliseconds.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub initial_time_ms: u64,
}

/// Incoming metered operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Op {
    /// Caller-supplied operation identifier.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub id: u64,
    /// Candidate monotonic timestamp in milliseconds.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub timestamp_ms: u64,
    /// Work units added if admitted.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub amount: u64,
}

/// Decision status emitted for a single operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Outcome {
    /// Post-drain queue plus operation amount stayed within capacity.
    Accepted,
    /// Post-drain queue plus operation amount exceeded capacity.
    Overflow,
}

/// Mutable state snapshot of the leaky bucket queue.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct BucketState {
    /// Current queued work units.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub queue: u64,
    /// Highest monotonic clock timestamp observed so far.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub last_leak_ms: u64,
}

/// Per-operation evaluation trace record.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Decision {
    /// Operation identifier echoed from input.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub id: u64,
    /// Evaluation outcome.
    pub outcome: Outcome,
    /// Queue level immediately after evaluating this operation.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub queue_after: u64,
    /// Effective monotonic clock timestamp after evaluating this operation.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub effective_time_ms: u64,
}

/// Batch input accepted by [`evaluate`] and [`evaluate_wire`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    /// Bucket configuration for the run.
    pub config: Config,
    /// Ordered sequence of incoming operations.
    pub ops: Vec<Op>,
}

/// Batch output emitted by [`evaluate`] and [`evaluate_wire`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    /// Final bucket state after processing all operations.
    pub final_state: BucketState,
    /// Per-operation decisions in input order.
    pub decisions: Vec<Decision>,
    /// Number of operations resulting in `Outcome::Accepted`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub accepted_count: u64,
    /// Number of operations resulting in `Outcome::Overflow`.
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

/// Creates the initial bucket state with an empty queue at `config.initial_time_ms`.
#[must_use]
pub const fn init_state(config: Config) -> BucketState {
    BucketState {
        queue: 0,
        last_leak_ms: config.initial_time_ms,
    }
}

/// Computes the post-drain queue level (saturating at `0`) and effective timestamp.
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

/// Applies one operation to `state`, returning the next state and decision.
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

/// Evaluates a [`SpecInput`] batch after validating [`MAX_SAFE_INT`] bounds.
///
/// # Errors
///
/// Returns an error string when any integer field exceeds [`MAX_SAFE_INT`].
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

/// Parses raw JSON strictly (canonical unsigned integers, exact keys) and evaluates it.
///
/// # Errors
///
/// Returns an error string for non-canonical number tokens, unknown or missing keys,
/// or integers above [`MAX_SAFE_INT`].
pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
