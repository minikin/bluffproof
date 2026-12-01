//! Rust implementations and strict wire validators for the Bluffproof 36-spec catalog, with Spec 01 (`01-token-bucket`) at the crate root.

pub mod specs;
pub mod wire;

use std::fmt;

use serde::{Deserialize, Serialize};
pub use wire::{MAX_SAFE_INT, WireError};
use wire::{deserialize_safe_u64, deserialize_safe_u64_vec};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct RangeError {
    field: &'static str,
    value: u64,
}

impl RangeError {
    #[must_use]
    pub const fn field(&self) -> &'static str {
        self.field
    }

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

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Config {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub capacity: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub initial_tokens: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub refill_per_ms: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub initial_time_ms: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Request {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub request_id: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub timestamp_ms: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub cost: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Outcome {
    Allowed,
    Denied,
    Duplicate,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Decision {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub request_id: u64,
    pub outcome: Outcome,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub remaining_tokens: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub effective_time_ms: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct BucketState {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub tokens: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub last_refill_ms: u64,
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub seen_ids: Vec<u64>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct OracleRequest {
    pub config: Config,
    pub requests: Vec<Request>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct OracleResponse {
    pub final_state: BucketState,
    pub decisions: Vec<Decision>,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub allowed_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub denied_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub duplicate_count: u64,
}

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

#[must_use]
pub fn init_state(config: Config) -> BucketState {
    BucketState {
        tokens: config.initial_tokens.min(config.capacity),
        last_refill_ms: config.initial_time_ms,
        seen_ids: Vec::new(),
    }
}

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
