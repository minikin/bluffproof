//! Integer-scaled sliding window counter (basis points 10000) matching `specs/04-sliding-window.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{MAX_SAFE_INT, WireError, deserialize_safe_u64, from_json_strict};

/// Specification identifier slug.
pub const SPEC_SLUG: &str = "sliding-window";

/// Basis-point scaling factor (`10_000`).
pub const BASIS_POINTS: u64 = 10_000;

/// Sliding window counter configuration parameters.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Config {
    /// Width of each fixed window in milliseconds.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub window_ms: u64,
    /// Maximum allowed weighted count before basis-point scaling.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub max_weight: u64,
}

/// Incoming weighted request.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Request {
    /// Request timestamp in milliseconds.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub timestamp_ms: u64,
    /// Request cost weight.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub cost: u64,
}

/// Decision status emitted for a single request.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Outcome {
    /// Weighted current count plus request cost did not exceed `max_weight`.
    Allowed,
    /// Weighted current count plus request cost exceeded `max_weight`.
    Denied,
}

/// Mutable state snapshot of the sliding window counter.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct WindowState {
    /// Accumulated weight in the immediately preceding window.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub prev_count: u64,
    /// Accumulated weight in the current window.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub cur_count: u64,
    /// Start timestamp of the current window in milliseconds.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub window_start: u64,
}

/// Per-request evaluation trace record.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Decision {
    /// Arrival timestamp echoed from the input request.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub timestamp_ms: u64,
    /// Cost echoed from the input request.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub cost: u64,
    /// Evaluation outcome.
    pub outcome: Outcome,
    /// Previous window count after rotation.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub prev_count: u64,
    /// Current window count after evaluating this request.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub cur_count: u64,
    /// Current window start timestamp after rotation.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub window_start: u64,
    /// Pre-request weighted basis-point count clamped to `MAX_SAFE_INT`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub weighted_bps_capped: u64,
    /// `true` iff exact pre-request weighted basis points exceeded `MAX_SAFE_INT`.
    pub weighted_exceeded_safe: bool,
}

/// Batch input accepted by [`evaluate`] and [`evaluate_wire`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    /// Sliding window configuration for the run.
    pub config: Config,
    /// Ordered sequence of incoming requests.
    pub requests: Vec<Request>,
}

/// Batch output emitted by [`evaluate`] and [`evaluate_wire`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    /// Final window state after processing all requests.
    pub final_state: WindowState,
    /// Per-request decisions in input order.
    pub decisions: Vec<Decision>,
    /// Number of requests resulting in `Outcome::Allowed`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub allowed_count: u64,
    /// Number of requests resulting in `Outcome::Denied`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub denied_count: u64,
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
    check_safe_u64("config.windowMs", input.config.window_ms)?;
    check_safe_u64("config.maxWeight", input.config.max_weight)?;
    for req in &input.requests {
        check_safe_u64("request.timestampMs", req.timestamp_ms)?;
        check_safe_u64("request.cost", req.cost)?;
    }
    Ok(())
}

/// Creates the initial zeroed window state at timestamp `0`.
#[must_use]
pub const fn init_state() -> WindowState {
    WindowState {
        prev_count: 0,
        cur_count: 0,
        window_start: 0,
    }
}

/// Advances the sliding window state to `now_ms`, returning the rotated state and `elapsed`.
#[must_use]
pub fn rotate_window(config: Config, state: WindowState, now_ms: u64) -> (WindowState, u64) {
    if config.window_ms == 0 {
        if now_ms <= state.window_start {
            return (state, 0);
        }
        return (
            WindowState {
                prev_count: 0,
                cur_count: 0,
                window_start: now_ms,
            },
            0,
        );
    }
    if now_ms < state.window_start {
        return (state, 0);
    }
    let delta = now_ms - state.window_start;
    let steps = delta / config.window_ms;
    let elapsed = delta % config.window_ms;
    if steps == 0 {
        (state, elapsed)
    } else if steps == 1 {
        (
            WindowState {
                prev_count: state.cur_count,
                cur_count: 0,
                window_start: state.window_start + config.window_ms,
            },
            elapsed,
        )
    } else {
        (
            WindowState {
                prev_count: 0,
                cur_count: 0,
                window_start: state.window_start + steps * config.window_ms,
            },
            elapsed,
        )
    }
}

/// Computes exact weighted basis points `(prev*(window_ms-elapsed)*10000)/window_ms + cur*10000`.
#[must_use]
pub fn weighted_bps(config: Config, state: WindowState, elapsed: u64) -> u128 {
    let bps = u128::from(BASIS_POINTS);
    let cur_term = u128::from(state.cur_count) * bps;
    if config.window_ms == 0 {
        return cur_term;
    }
    let remaining = u128::from(config.window_ms - elapsed);
    let prev_term = (u128::from(state.prev_count) * remaining * bps) / u128::from(config.window_ms);
    prev_term + cur_term
}

/// Applies one request to `state`, returning the updated state and decision.
#[must_use]
pub fn step(config: Config, state: WindowState, request: Request) -> (WindowState, Decision) {
    let (rot, elapsed) = rotate_window(config, state, request.timestamp_ms);
    let weighted = weighted_bps(config, rot, elapsed);
    let max_safe = u128::from(MAX_SAFE_INT);
    let weighted_exceeded_safe = weighted > max_safe;
    let weighted_bps_capped = u64::try_from(weighted.min(max_safe)).unwrap_or(MAX_SAFE_INT);

    let bps = u128::from(BASIS_POINTS);
    let candidate = weighted + u128::from(request.cost) * bps;
    let limit = u128::from(config.max_weight) * bps;

    if candidate <= limit {
        let next_state = WindowState {
            prev_count: rot.prev_count,
            cur_count: rot.cur_count + request.cost,
            window_start: rot.window_start,
        };
        let decision = Decision {
            timestamp_ms: request.timestamp_ms,
            cost: request.cost,
            outcome: Outcome::Allowed,
            prev_count: next_state.prev_count,
            cur_count: next_state.cur_count,
            window_start: next_state.window_start,
            weighted_bps_capped,
            weighted_exceeded_safe,
        };
        (next_state, decision)
    } else {
        let decision = Decision {
            timestamp_ms: request.timestamp_ms,
            cost: request.cost,
            outcome: Outcome::Denied,
            prev_count: rot.prev_count,
            cur_count: rot.cur_count,
            window_start: rot.window_start,
            weighted_bps_capped,
            weighted_exceeded_safe,
        };
        (rot, decision)
    }
}

/// Evaluates a [`SpecInput`] batch after validating [`MAX_SAFE_INT`] bounds.
///
/// # Errors
///
/// Returns an error string when any integer field exceeds [`MAX_SAFE_INT`].
pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    validate_input(input)?;
    let mut state = init_state();
    let mut decisions = Vec::with_capacity(input.requests.len());
    let mut allowed_count = 0_u64;
    let mut denied_count = 0_u64;

    for &req in &input.requests {
        let (next_state, decision) = step(input.config, state, req);
        state = next_state;
        match decision.outcome {
            Outcome::Allowed => allowed_count += 1,
            Outcome::Denied => denied_count += 1,
        }
        decisions.push(decision);
    }

    Ok(SpecOutput {
        final_state: state,
        decisions,
        allowed_count,
        denied_count,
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
