//! Closed/Open/HalfOpen circuit breaker state machine matching `specs/05-circuit-breaker.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{MAX_SAFE_INT, WireError, deserialize_safe_u64, from_json_strict};

pub const SPEC_SLUG: &str = "circuit-breaker";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum EventKind {
    Probe,
    Success,
    Failure,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum BreakerState {
    Closed,
    Open,
    HalfOpen,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Config {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub failure_threshold: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub open_timeout_ms: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub half_open_successes: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct BreakerEvent {
    pub kind: EventKind,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub timestamp_ms: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    pub config: Config,
    pub events: Vec<BreakerEvent>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Decision {
    pub kind: EventKind,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub effective_time_ms: u64,
    pub allowed: bool,
    pub state_after: BreakerState,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub consecutive_failures: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub half_open_successes: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct BreakerSnapshot {
    pub state: BreakerState,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub consecutive_failures: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub half_open_successes: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub opened_at_ms: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub last_timestamp_ms: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    pub final_state: BreakerSnapshot,
    pub decisions: Vec<Decision>,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub allowed_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub rejected_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub trip_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub recovery_count: u64,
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
    check_safe_u64("config.failureThreshold", input.config.failure_threshold)?;
    check_safe_u64("config.openTimeoutMs", input.config.open_timeout_ms)?;
    check_safe_u64("config.halfOpenSuccesses", input.config.half_open_successes)?;
    for (idx, ev) in input.events.iter().enumerate() {
        check_safe_u64(&format!("events[{idx}].timestampMs"), ev.timestamp_ms)?;
    }
    Ok(())
}

#[must_use]
pub const fn eff_failure_threshold(config: Config) -> u64 {
    if config.failure_threshold == 0 {
        1
    } else {
        config.failure_threshold
    }
}

#[must_use]
pub const fn eff_half_open_successes(config: Config) -> u64 {
    if config.half_open_successes == 0 {
        1
    } else {
        config.half_open_successes
    }
}

#[must_use]
pub const fn init_state() -> BreakerSnapshot {
    BreakerSnapshot {
        state: BreakerState::Closed,
        consecutive_failures: 0,
        half_open_successes: 0,
        opened_at_ms: 0,
        last_timestamp_ms: 0,
    }
}

#[must_use]
pub fn advance_cooldown(config: Config, state: BreakerSnapshot, now_ms: u64) -> BreakerSnapshot {
    let eff_time = state.last_timestamp_ms.max(now_ms);
    if state.state == BreakerState::Open {
        let ready_at = u128::from(state.opened_at_ms) + u128::from(config.open_timeout_ms);
        if ready_at <= u128::from(eff_time) {
            return BreakerSnapshot {
                state: BreakerState::HalfOpen,
                consecutive_failures: 0,
                half_open_successes: 0,
                opened_at_ms: 0,
                last_timestamp_ms: eff_time,
            };
        }
    }
    BreakerSnapshot {
        last_timestamp_ms: eff_time,
        ..state
    }
}

const fn mk_decision(
    kind: EventKind,
    eff_time: u64,
    allowed: bool,
    state: BreakerSnapshot,
) -> Decision {
    Decision {
        kind,
        effective_time_ms: eff_time,
        allowed,
        state_after: state.state,
        consecutive_failures: state.consecutive_failures,
        half_open_successes: state.half_open_successes,
    }
}

#[must_use]
pub fn step(
    config: Config,
    state: BreakerSnapshot,
    event: BreakerEvent,
) -> (BreakerSnapshot, Decision, bool, bool) {
    let pre = advance_cooldown(config, state, event.timestamp_ms);
    let eff_time = pre.last_timestamp_ms;
    match pre.state {
        BreakerState::Open => (
            pre,
            mk_decision(event.kind, eff_time, false, pre),
            false,
            false,
        ),
        BreakerState::Closed => step_closed(config, pre, event.kind, eff_time),
        BreakerState::HalfOpen => step_half_open(config, pre, event.kind, eff_time),
    }
}

fn step_closed(
    config: Config,
    pre: BreakerSnapshot,
    kind: EventKind,
    eff_time: u64,
) -> (BreakerSnapshot, Decision, bool, bool) {
    match kind {
        EventKind::Probe => (pre, mk_decision(kind, eff_time, true, pre), false, false),
        EventKind::Success => {
            let next = BreakerSnapshot {
                state: BreakerState::Closed,
                consecutive_failures: 0,
                half_open_successes: 0,
                opened_at_ms: 0,
                last_timestamp_ms: eff_time,
            };
            (next, mk_decision(kind, eff_time, true, next), false, false)
        }
        EventKind::Failure => {
            let next_failures = pre.consecutive_failures + 1;
            if next_failures >= eff_failure_threshold(config) {
                let next = BreakerSnapshot {
                    state: BreakerState::Open,
                    consecutive_failures: 0,
                    half_open_successes: 0,
                    opened_at_ms: eff_time,
                    last_timestamp_ms: eff_time,
                };
                (next, mk_decision(kind, eff_time, true, next), true, false)
            } else {
                let next = BreakerSnapshot {
                    state: BreakerState::Closed,
                    consecutive_failures: next_failures,
                    half_open_successes: 0,
                    opened_at_ms: 0,
                    last_timestamp_ms: eff_time,
                };
                (next, mk_decision(kind, eff_time, true, next), false, false)
            }
        }
    }
}

fn step_half_open(
    config: Config,
    pre: BreakerSnapshot,
    kind: EventKind,
    eff_time: u64,
) -> (BreakerSnapshot, Decision, bool, bool) {
    match kind {
        EventKind::Probe => (pre, mk_decision(kind, eff_time, true, pre), false, false),
        EventKind::Success => {
            let next_successes = pre.half_open_successes + 1;
            if next_successes >= eff_half_open_successes(config) {
                let next = BreakerSnapshot {
                    state: BreakerState::Closed,
                    consecutive_failures: 0,
                    half_open_successes: 0,
                    opened_at_ms: 0,
                    last_timestamp_ms: eff_time,
                };
                (next, mk_decision(kind, eff_time, true, next), false, true)
            } else {
                let next = BreakerSnapshot {
                    state: BreakerState::HalfOpen,
                    consecutive_failures: 0,
                    half_open_successes: next_successes,
                    opened_at_ms: 0,
                    last_timestamp_ms: eff_time,
                };
                (next, mk_decision(kind, eff_time, true, next), false, false)
            }
        }
        EventKind::Failure => {
            let next = BreakerSnapshot {
                state: BreakerState::Open,
                consecutive_failures: 0,
                half_open_successes: 0,
                opened_at_ms: eff_time,
                last_timestamp_ms: eff_time,
            };
            (next, mk_decision(kind, eff_time, true, next), true, false)
        }
    }
}

pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    validate_input(input)?;
    let mut state = init_state();
    let mut decisions = Vec::with_capacity(input.events.len());
    let mut allowed_count = 0_u64;
    let mut rejected_count = 0_u64;
    let mut trip_count = 0_u64;
    let mut recovery_count = 0_u64;

    for &ev in &input.events {
        let (next_state, decision, tripped, recovered) = step(input.config, state, ev);
        state = next_state;
        if decision.allowed {
            allowed_count += 1;
        } else {
            rejected_count += 1;
        }
        if tripped {
            trip_count += 1;
        }
        if recovered {
            recovery_count += 1;
        }
        decisions.push(decision);
    }

    Ok(SpecOutput {
        final_state: state,
        decisions,
        allowed_count,
        rejected_count,
        trip_count,
        recovery_count,
    })
}

pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
