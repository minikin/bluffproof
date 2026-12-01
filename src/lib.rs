//! Rust implementations and strict wire validators for the Bluffproof 36-spec catalog, with Spec 01 (`01-token-bucket`) at the crate root.

/// Canonical RFC and open-source algorithm specifications (`02` through `36`).
pub mod specs;
pub mod wire;

use std::fmt;

use serde::{Deserialize, Serialize};
pub use wire::{MAX_SAFE_INT, WireError};
use wire::{deserialize_safe_u64, deserialize_safe_u64_vec};

/// Error returned when a numeric input field exceeds [`MAX_SAFE_INT`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct RangeError {
    field: &'static str,
    value: u64,
}

impl RangeError {
    /// Name of the offending field in dotted `config.<name>` or `request.<name>` form.
    #[must_use]
    pub const fn field(&self) -> &'static str {
        self.field
    }

    /// Out-of-range integer value received.
    #[must_use]
    pub const fn value(&self) -> u64 {
        self.value
    }
}

impl fmt::Display for RangeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "field '{}' value {} exceeds MAX_SAFE_INT ({MAX_SAFE_INT})",
            self.field, self.value
        )
    }
}

impl std::error::Error for RangeError {}

const fn check_safe_u64(field: &'static str, value: u64) -> Result<(), RangeError> {
    if value > MAX_SAFE_INT {
        return Err(RangeError { field, value });
    }
    Ok(())
}

/// Bucket configuration parameters.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Config {
    /// Maximum token balance after initialization or refill.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub capacity: u64,
    /// Starting balance before capacity clamping.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub initial_tokens: u64,
    /// Tokens accrued per millisecond elapsed after `last_refill_ms`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub refill_per_ms: u64,
    /// Initial monotonic clock timestamp in milliseconds.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub initial_time_ms: u64,
}

/// Incoming quota request to evaluate against the bucket.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Request {
    /// Caller-supplied idempotency identifier.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub request_id: u64,
    /// Monotonic candidate timestamp in milliseconds.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub timestamp_ms: u64,
    /// Number of tokens requested.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub cost: u64,
}

/// Decision status emitted for a single request.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Outcome {
    /// Request was fresh and had enough tokens after refill.
    Allowed,
    /// Request was fresh but exceeded available tokens after refill.
    Denied,
    /// Request ID was already admitted in an earlier allowed step.
    Duplicate,
}

/// Per-request evaluation trace record.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Decision {
    /// Request identifier echoed from the input request.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub request_id: u64,
    /// Evaluation outcome.
    pub outcome: Outcome,
    /// Token balance immediately after evaluating this request.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub remaining_tokens: u64,
    /// Bucket monotonic clock timestamp after evaluating this request.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub effective_time_ms: u64,
}

/// Mutable state snapshot of the token bucket.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct BucketState {
    /// Current token balance.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub tokens: u64,
    /// Highest monotonic clock timestamp applied by a non-duplicate step.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub last_refill_ms: u64,
    /// Ordered log of request IDs previously admitted with `Outcome::Allowed`.
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub seen_ids: Vec<u64>,
}

/// Batch input accepted by the verifier and NDJSON oracle.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct OracleRequest {
    /// Bucket configuration for the run.
    pub config: Config,
    /// Ordered sequence of incoming requests.
    pub requests: Vec<Request>,
}

/// Batch output emitted by [`evaluate`] and the NDJSON oracle.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct OracleResponse {
    /// Final bucket state after processing all requests.
    pub final_state: BucketState,
    /// Per-request decisions in input order.
    pub decisions: Vec<Decision>,
    /// Number of requests resulting in `Outcome::Allowed`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub allowed_count: u64,
    /// Number of requests resulting in `Outcome::Denied`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub denied_count: u64,
    /// Number of requests resulting in `Outcome::Duplicate`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub duplicate_count: u64,
}

/// Validates that every integer field in `input` satisfies `0 ..= MAX_SAFE_INT`.
///
/// # Errors
///
/// Returns [`RangeError`] for the first config or request field exceeding [`MAX_SAFE_INT`].
pub fn validate_request(input: &OracleRequest) -> Result<(), RangeError> {
    check_safe_u64("config.capacity", input.config.capacity)?;
    check_safe_u64("config.initialTokens", input.config.initial_tokens)?;
    check_safe_u64("config.refillPerMs", input.config.refill_per_ms)?;
    check_safe_u64("config.initialTimeMs", input.config.initial_time_ms)?;
    for request in &input.requests {
        check_safe_u64("request.requestId", request.request_id)?;
        check_safe_u64("request.timestampMs", request.timestamp_ms)?;
        check_safe_u64("request.cost", request.cost)?;
    }
    Ok(())
}

/// Creates the initial bucket state with `tokens` clamped to `config.capacity`.
#[must_use]
pub fn init_state(config: Config) -> BucketState {
    BucketState {
        tokens: config.initial_tokens.min(config.capacity),
        last_refill_ms: config.initial_time_ms,
        seen_ids: Vec::new(),
    }
}

/// Computes post-refill available tokens and effective monotonic timestamp.
#[must_use]
pub fn refill(config: Config, state: &BucketState, now_ms: u64) -> (u64, u64) {
    if now_ms <= state.last_refill_ms {
        return (state.tokens.min(config.capacity), state.last_refill_ms);
    }
    // Widen to u128 because any two u64 operands satisfy (a * b) + c <= u128::MAX - 2^64 + 1.
    let elapsed = u128::from(now_ms - state.last_refill_ms);
    let gained = elapsed * u128::from(config.refill_per_ms);
    let total = u128::from(state.tokens) + gained;
    let avail = u64::try_from(total).map_or(config.capacity, |t| t.min(config.capacity));
    (avail, now_ms)
}

/// Applies one request to `state`, returning the updated state and decision.
#[must_use]
pub fn step(config: Config, mut state: BucketState, request: Request) -> (BucketState, Decision) {
    // Check replay before refill so duplicate requests cannot advance the clock or refill tokens.
    if state.seen_ids.contains(&request.request_id) {
        let decision = Decision {
            request_id: request.request_id,
            outcome: Outcome::Duplicate,
            remaining_tokens: state.tokens,
            effective_time_ms: state.last_refill_ms,
        };
        return (state, decision);
    }

    let (avail, effective_time_ms) = refill(config, &state, request.timestamp_ms);
    if request.cost <= avail {
        let remaining_tokens = avail - request.cost;
        state.tokens = remaining_tokens;
        state.last_refill_ms = effective_time_ms;
        state.seen_ids.push(request.request_id);
        let decision = Decision {
            request_id: request.request_id,
            outcome: Outcome::Allowed,
            remaining_tokens,
            effective_time_ms,
        };
        (state, decision)
    } else {
        state.tokens = avail;
        state.last_refill_ms = effective_time_ms;
        let decision = Decision {
            request_id: request.request_id,
            outcome: Outcome::Denied,
            remaining_tokens: avail,
            effective_time_ms,
        };
        (state, decision)
    }
}

/// Evaluates an [`OracleRequest`] batch after validating [`MAX_SAFE_INT`] bounds.
///
/// # Examples
///
/// ```
/// use bluffproof_specs::{Config, OracleRequest, Outcome, Request, evaluate};
///
/// # fn main() -> Result<(), bluffproof_specs::RangeError> {
/// let input = OracleRequest {
///     config: Config {
///         capacity: 10,
///         initial_tokens: 4,
///         refill_per_ms: 2,
///         initial_time_ms: 100,
///     },
///     requests: vec![Request {
///         request_id: 1,
///         timestamp_ms: 102,
///         cost: 6,
///     }],
/// };
/// let resp = evaluate(&input)?;
/// assert_eq!(resp.allowed_count, 1);
/// assert_eq!(resp.decisions[0].outcome, Outcome::Allowed);
/// assert_eq!(resp.final_state.tokens, 2);
/// # Ok(())
/// # }
/// ```
///
/// # Errors
///
/// Returns [`RangeError`] when any field in `input` exceeds [`MAX_SAFE_INT`].
pub fn evaluate(input: &OracleRequest) -> Result<OracleResponse, RangeError> {
    validate_request(input)?;
    let mut state = init_state(input.config);
    let mut decisions = Vec::with_capacity(input.requests.len());
    let mut allowed_count = 0_u64;
    let mut denied_count = 0_u64;
    let mut duplicate_count = 0_u64;

    for &request in &input.requests {
        let (next_state, decision) = step(input.config, state, request);
        state = next_state;
        match decision.outcome {
            Outcome::Allowed => allowed_count += 1,
            Outcome::Denied => denied_count += 1,
            Outcome::Duplicate => duplicate_count += 1,
        }
        decisions.push(decision);
    }

    Ok(OracleResponse {
        final_state: state,
        decisions,
        allowed_count,
        denied_count,
        duplicate_count,
    })
}

/// Parses raw JSON strictly (canonical unsigned integers, UTF-16 surrogates, unique keys, exact object/enum shapes) and evaluates it.
///
/// # Errors
///
/// Returns [`WireError`] if the raw JSON uses non-canonical tokens, unpaired surrogates,
/// duplicate/unknown/missing keys, invalid JSON shapes, or out-of-range values above
/// [`MAX_SAFE_INT`].
pub fn evaluate_wire(raw_json: &str) -> Result<OracleResponse, WireError> {
    let req: OracleRequest = wire::from_json_strict(raw_json)?;
    evaluate(&req).map_err(WireError::from)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scenario_happy_path_and_retry() {
        let req = OracleRequest {
            config: Config {
                capacity: 10,
                initial_tokens: 4,
                refill_per_ms: 2,
                initial_time_ms: 100,
            },
            requests: vec![
                Request {
                    request_id: 1,
                    timestamp_ms: 102,
                    cost: 6,
                },
                Request {
                    request_id: 2,
                    timestamp_ms: 102,
                    cost: 5,
                },
                Request {
                    request_id: 1,
                    timestamp_ms: 105,
                    cost: 1,
                },
                Request {
                    request_id: 2,
                    timestamp_ms: 104,
                    cost: 5,
                },
            ],
        };

        let resp = evaluate(&req).expect("valid safe-integer request");
        assert_eq!(resp.allowed_count, 2);
        assert_eq!(resp.denied_count, 1);
        assert_eq!(resp.duplicate_count, 1);
        assert_eq!(resp.final_state.tokens, 1);
        assert_eq!(resp.final_state.last_refill_ms, 104);
        assert_eq!(resp.final_state.seen_ids, vec![1, 2]);
        assert_eq!(resp.decisions[2].effective_time_ms, 102);
    }

    #[test]
    fn scenario_initial_clamp_and_clock_skew() {
        let req = OracleRequest {
            config: Config {
                capacity: 5,
                initial_tokens: 99,
                refill_per_ms: 3,
                initial_time_ms: 50,
            },
            requests: vec![Request {
                request_id: 7,
                timestamp_ms: 20,
                cost: 5,
            }],
        };

        let resp = evaluate(&req).expect("valid safe-integer request");
        assert_eq!(resp.allowed_count, 1);
        assert_eq!(resp.final_state.tokens, 0);
        assert_eq!(resp.final_state.last_refill_ms, 50);
    }

    #[test]
    fn scenario_zero_capacity_and_max_safe_refill() {
        let req = OracleRequest {
            config: Config {
                capacity: 0,
                initial_tokens: 0,
                refill_per_ms: MAX_SAFE_INT,
                initial_time_ms: 0,
            },
            requests: vec![Request {
                request_id: 1,
                timestamp_ms: MAX_SAFE_INT,
                cost: 0,
            }],
        };

        let resp = evaluate(&req).expect("valid safe-integer request");
        assert_eq!(resp.allowed_count, 1);
        assert_eq!(resp.final_state.tokens, 0);
        assert_eq!(resp.final_state.seen_ids, vec![1]);
    }

    #[test]
    fn validates_safe_integer_bounds_and_unknown_fields() {
        let over_max = OracleRequest {
            config: Config {
                capacity: MAX_SAFE_INT + 1,
                initial_tokens: 0,
                refill_per_ms: 0,
                initial_time_ms: 0,
            },
            requests: Vec::new(),
        };
        let err = evaluate(&over_max).expect_err("capacity above MAX_SAFE_INT must fail");
        assert_eq!(err.field(), "config.capacity");
        assert_eq!(err.value(), MAX_SAFE_INT + 1);

        let over_req_field = OracleRequest {
            config: Config {
                capacity: 10,
                initial_tokens: 0,
                refill_per_ms: 0,
                initial_time_ms: 0,
            },
            requests: vec![Request {
                request_id: 1,
                timestamp_ms: 0,
                cost: MAX_SAFE_INT + 1,
            }],
        };
        let err = evaluate(&over_req_field).expect_err("cost above MAX_SAFE_INT must fail");
        assert_eq!(err.field(), "request.cost");
        assert_eq!(err.value(), MAX_SAFE_INT + 1);

        let unknown_field = r#"{"config":{"capacity":10,"initialTokens":0,"refillPerMs":0,"initialTimeMs":0,"extra":1},"requests":[]}"#;
        evaluate_wire(unknown_field).expect_err("unknown field must be rejected");
    }
}
