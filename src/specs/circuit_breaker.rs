//! Closed/Open/HalfOpen circuit breaker state machine matching `specs/05-circuit-breaker.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{MAX_SAFE_INT, WireError, deserialize_safe_u64, from_json_strict};

/// Canonical specification slug for the circuit breaker spec.
pub const SPEC_SLUG: &str = "circuit-breaker";

/// Event kind applied to the circuit breaker.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum EventKind {
    /// Admission check at a candidate timestamp.
    Probe,
    /// Successful downstream completion observed by the breaker.
    Success,
    /// Failed downstream completion observed by the breaker.
    Failure,
}

/// Operating state of the circuit breaker.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum BreakerState {
    /// Normal traffic admission.
    Closed,
    /// Short-circuited cooldown state rejecting traffic.
    Open,
    /// Recovery probing state after cooldown elapses.
    HalfOpen,
}

/// Configuration for the circuit breaker state machine.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Config {
    /// Consecutive closed-state failures required to trip to open (`0` acts as `1`).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub failure_threshold: u64,
    /// Cooldown duration in milliseconds before open transitions to half-open.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub open_timeout_ms: u64,
    /// Consecutive half-open successes required to recover to closed (`0` acts as `1`).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub half_open_successes: u64,
}

/// Single event submitted to the circuit breaker.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct BreakerEvent {
    /// Event kind (`probe`, `success`, or `failure`).
    pub kind: EventKind,
    /// Candidate timestamp in milliseconds.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub timestamp_ms: u64,
}

/// Top-level input accepted by [`evaluate`] and [`evaluate_wire`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    /// Circuit breaker configuration.
    pub config: Config,
    /// Ordered sequence of events.
    pub events: Vec<BreakerEvent>,
}

/// Per-event decision emitted in input order.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Decision {
    /// Echoed event kind.
    pub kind: EventKind,
    /// Monotonic effective timestamp in milliseconds.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub effective_time_ms: u64,
    /// Whether the event was permitted rather than blocked during cooldown.
    pub allowed: bool,
    /// Breaker state immediately after this event.
    pub state_after: BreakerState,
    /// Consecutive failure count after this event.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub consecutive_failures: u64,
    /// Consecutive half-open success count after this event.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub half_open_successes: u64,
}

/// Mutable state snapshot of the circuit breaker.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct BreakerSnapshot {
    /// Current breaker state.
    pub state: BreakerState,
    /// Consecutive failures recorded in `closed`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub consecutive_failures: u64,
    /// Consecutive successes recorded in `halfOpen`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub half_open_successes: u64,
    /// Effective timestamp when `open` was entered (`0` when not `open`).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub opened_at_ms: u64,
    /// High-water monotonic timestamp in milliseconds.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub last_timestamp_ms: u64,
}

/// Top-level output emitted by [`evaluate`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    /// Final breaker state after processing all events.
    pub final_state: BreakerSnapshot,
    /// Per-event decisions in input order.
    pub decisions: Vec<Decision>,
    /// Total allowed events.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub allowed_count: u64,
    /// Total rejected events.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub rejected_count: u64,
    /// Number of transitions into `open`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub trip_count: u64,
    /// Number of recoveries from `halfOpen` to `closed`.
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

/// Effective failure threshold (`max(1, config.failure_threshold)`).
#[must_use]
pub const fn eff_failure_threshold(config: Config) -> u64 {
    if config.failure_threshold == 0 {
        1
    } else {
        config.failure_threshold
    }
}

/// Effective half-open success threshold (`max(1, config.half_open_successes)`).
#[must_use]
pub const fn eff_half_open_successes(config: Config) -> u64 {
    if config.half_open_successes == 0 {
        1
    } else {
        config.half_open_successes
    }
}

/// Initial state snapshot of the circuit breaker.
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

/// Advances the monotonic clock and performs the `open` to `halfOpen` cooldown transition if due.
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

/// Evaluates a single [`BreakerEvent`] against `state`, returning `(next_state, decision, tripped, recovered)`.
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

/// Evaluates a circuit breaker event trace after verifying `MAX_SAFE_INT` bounds.
///
/// # Errors
///
/// Returns an error string when any numeric field exceeds [`MAX_SAFE_INT`].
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

/// Strictly parses raw JSON and evaluates the circuit breaker specification.
///
/// # Errors
///
/// Returns an error string if the raw JSON has non-canonical number tokens, unknown/missing keys,
/// invalid enum strings, or values above [`MAX_SAFE_INT`].
pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
