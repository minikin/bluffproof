//! Integer-scaled sliding window counter (basis points 10000) matching `specs/04-sliding-window.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{MAX_SAFE_INT, WireError, deserialize_safe_u64, from_json_strict};

pub const SPEC_SLUG: &str = "sliding-window";

pub const BASIS_POINTS: u64 = 10_000;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Config {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub window_ms: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub max_weight: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Request {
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
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct WindowState {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub prev_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub cur_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub window_start: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Decision {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub timestamp_ms: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub cost: u64,
    pub outcome: Outcome,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub prev_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub cur_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub window_start: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub weighted_bps_capped: u64,
    pub weighted_exceeded_safe: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    pub config: Config,
    pub requests: Vec<Request>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    pub final_state: WindowState,
    pub decisions: Vec<Decision>,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub allowed_count: u64,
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

#[must_use]
pub const fn init_state() -> WindowState {
    WindowState {
        prev_count: 0,
        cur_count: 0,
        window_start: 0,
    }
}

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

pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
