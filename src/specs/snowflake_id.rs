//! Monotonic 53-bit safe Snowflake ID allocator matching `specs/18-snowflake-id.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{MAX_SAFE_INT, WireError, deserialize_safe_u64, from_json_strict};

/// Specification slug for the monotonic Snowflake ID allocator.
pub const SPEC_SLUG: &str = "snowflake-id";

/// Maximum 35-bit relative timestamp (`2^35 - 1`).
pub const MAX_REL_TS: u64 = 34_359_738_367;

/// Maximum 8-bit worker identifier (`2^8 - 1`).
pub const MAX_WORKER_ID: u64 = 255;

/// Maximum 10-bit sequence number (`2^10 - 1`).
pub const MAX_SEQ_CAP: u64 = 1_023;

const WORKER_SHIFT: u64 = 1_024;
const TS_SHIFT: u64 = 262_144;

/// Snowflake allocator configuration.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Config {
    /// Epoch base timestamp in milliseconds.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub epoch_ms: u64,
    /// Raw worker identifier clamped to [`MAX_WORKER_ID`].
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub worker_id: u64,
    /// Initial monotonic clock timestamp in milliseconds.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub initial_time_ms: u64,
    /// Maximum per-millisecond sequence number clamped to [`MAX_SEQ_CAP`].
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub max_seq: u64,
}

/// Incoming ID allocation request.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct AllocRequest {
    /// Caller request identifier.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub request_id: u64,
    /// Candidate wall-clock timestamp in milliseconds.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub timestamp_ms: u64,
}

/// Outcome of an ID allocation attempt.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum AllocOutcome {
    /// Request produced a strictly monotonic 53-bit Snowflake ID.
    Allocated,
    /// Request exceeded the 35-bit timestamp window or allocator capacity.
    Overflow,
}

/// Per-request allocation trace record.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct AllocDecision {
    /// Input request identifier.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub request_id: u64,
    /// Allocation outcome.
    pub outcome: AllocOutcome,
    /// Packed 53-bit Snowflake ID when `outcome` is `Allocated`, otherwise `0`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub id: u64,
    /// Effective timestamp in milliseconds used or checked for this request.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub timestamp_ms: u64,
    /// Sequence value used or observed for this request.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub seq: u64,
}

/// Mutable state snapshot of the Snowflake allocator.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct AllocatorState {
    /// Clamped 8-bit worker identifier.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub worker_id: u64,
    /// Clamped 10-bit maximum sequence value.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub max_seq: u64,
    /// Next eligible timestamp in milliseconds.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub next_ms: u64,
    /// Next eligible sequence value at `next_ms`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub next_seq: u64,
    /// Whether the 35-bit or safe-integer timestamp window has been exhausted.
    pub exhausted: bool,
}

/// Top-level input batch for the Snowflake allocator.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    /// Allocator configuration.
    pub config: Config,
    /// Ordered sequence of allocation requests.
    pub requests: Vec<AllocRequest>,
}

/// Top-level output emitted by [`evaluate`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    /// Final allocator state after all requests.
    pub final_state: AllocatorState,
    /// Per-request allocation decisions in input order.
    pub decisions: Vec<AllocDecision>,
    /// Number of `AllocOutcome::Allocated` decisions.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub allocated_count: u64,
    /// Number of `AllocOutcome::Overflow` decisions.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub overflow_count: u64,
}

fn check_safe_field(field: &str, value: u64) -> Result<(), WireError> {
    if value > MAX_SAFE_INT {
        return Err(WireError::Range(format!(
            "field '{field}' value {value} exceeds MAX_SAFE_INT ({MAX_SAFE_INT})"
        )));
    }
    Ok(())
}

/// Creates the initial clamped [`AllocatorState`] from `config`.
#[must_use]
pub fn init_state(config: Config) -> AllocatorState {
    AllocatorState {
        worker_id: config.worker_id.min(MAX_WORKER_ID),
        max_seq: config.max_seq.min(MAX_SEQ_CAP),
        next_ms: config.initial_time_ms.max(config.epoch_ms),
        next_seq: 0,
        exhausted: false,
    }
}

/// Packs `(rel_ts, worker_id, seq)` into the 53-bit Snowflake layout.
#[must_use]
pub fn pack_id(rel_ts: u64, worker_id: u64, seq: u64) -> u64 {
    let wide = u128::from(rel_ts) * u128::from(TS_SHIFT)
        + u128::from(worker_id) * u128::from(WORKER_SHIFT)
        + u128::from(seq);
    u64::try_from(wide).unwrap_or(MAX_SAFE_INT)
}

/// Applies one [`AllocRequest`] to `state`, returning the updated state and decision.
#[must_use]
pub fn step(
    config: Config,
    state: AllocatorState,
    req: AllocRequest,
) -> (AllocatorState, AllocDecision) {
    if state.exhausted {
        return (
            state,
            AllocDecision {
                request_id: req.request_id,
                outcome: AllocOutcome::Overflow,
                id: 0,
                timestamp_ms: state.next_ms,
                seq: state.next_seq,
            },
        );
    }

    let min_allowed_ms = state.next_ms.max(config.epoch_ms);
    let cand_ms = min_allowed_ms.max(req.timestamp_ms);
    let cand_seq = if cand_ms == state.next_ms {
        state.next_seq
    } else {
        0
    };
    let rel_ts = cand_ms - config.epoch_ms;

    if rel_ts <= MAX_REL_TS && cand_seq <= state.max_seq {
        let new_id = pack_id(rel_ts, state.worker_id, cand_seq);
        let next_state = if cand_seq < state.max_seq {
            AllocatorState {
                next_ms: cand_ms,
                next_seq: cand_seq + 1,
                exhausted: false,
                ..state
            }
        } else if cand_ms < MAX_SAFE_INT && rel_ts < MAX_REL_TS {
            AllocatorState {
                next_ms: cand_ms + 1,
                next_seq: 0,
                exhausted: false,
                ..state
            }
        } else {
            AllocatorState {
                next_ms: cand_ms,
                next_seq: cand_seq,
                exhausted: true,
                ..state
            }
        };
        (
            next_state,
            AllocDecision {
                request_id: req.request_id,
                outcome: AllocOutcome::Allocated,
                id: new_id,
                timestamp_ms: cand_ms,
                seq: cand_seq,
            },
        )
    } else {
        (
            state,
            AllocDecision {
                request_id: req.request_id,
                outcome: AllocOutcome::Overflow,
                id: 0,
                timestamp_ms: cand_ms,
                seq: cand_seq,
            },
        )
    }
}

/// Evaluates a [`SpecInput`] batch after validating all safe-integer bounds.
///
/// # Errors
///
/// Returns an error string if any config or request integer exceeds [`MAX_SAFE_INT`].
pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    check_safe_field("config.epochMs", input.config.epoch_ms)?;
    check_safe_field("config.workerId", input.config.worker_id)?;
    check_safe_field("config.initialTimeMs", input.config.initial_time_ms)?;
    check_safe_field("config.maxSeq", input.config.max_seq)?;
    for (idx, req) in input.requests.iter().enumerate() {
        check_safe_field(&format!("requests[{idx}].requestId"), req.request_id)?;
        check_safe_field(&format!("requests[{idx}].timestampMs"), req.timestamp_ms)?;
    }

    let mut state = init_state(input.config);
    let mut decisions = Vec::with_capacity(input.requests.len());
    let mut allocated_count = 0_u64;
    let mut overflow_count = 0_u64;

    for &req in &input.requests {
        let (next_state, decision) = step(input.config, state, req);
        state = next_state;
        match decision.outcome {
            AllocOutcome::Allocated => allocated_count += 1,
            AllocOutcome::Overflow => overflow_count += 1,
        }
        decisions.push(decision);
    }

    Ok(SpecOutput {
        final_state: state,
        decisions,
        allocated_count,
        overflow_count,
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
