//! RFC 5681 AIMD congestion window and capped exponential backoff matching `specs/06-aimd-backoff.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{MAX_SAFE_INT, WireError, deserialize_safe_u64, from_json_strict};

/// Canonical specification slug for the AIMD backoff spec.
pub const SPEC_SLUG: &str = "aimd-backoff";

/// Congestion event kind processed by the AIMD controller.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum EventKind {
    /// Positive acknowledgment advancing congestion window and clearing backoff.
    Ack,
    /// Loss notification triggering multiplicative decrease and exponential backoff.
    Loss,
}

/// Configuration parameters for AIMD window control and retry backoff.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Config {
    /// Minimum congestion window (clamped to `max_cwnd` if larger).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub min_cwnd: u64,
    /// Maximum congestion window upper bound.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub max_cwnd: u64,
    /// Initial slow-start threshold.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub init_ssthresh: u64,
    /// Initial backoff delay on the first consecutive loss (clamped to `max_backoff_ms`).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub base_backoff_ms: u64,
    /// Maximum capped backoff delay in milliseconds.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub max_backoff_ms: u64,
}

/// Single AIMD event in the input trace.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct AimdEvent {
    /// Event kind (`ack` or `loss`).
    pub kind: EventKind,
}

/// Top-level input accepted by [`evaluate`] and [`evaluate_wire`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    /// AIMD and backoff configuration.
    pub config: Config,
    /// Ordered sequence of `ack` and `loss` events.
    pub events: Vec<AimdEvent>,
}

/// Mutable state of the AIMD controller.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct AimdState {
    /// Current congestion window.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub cwnd: u64,
    /// Current slow-start threshold.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub ssthresh: u64,
    /// Consecutive loss count since the last `ack`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub retry_count: u64,
    /// Current retry backoff duration in milliseconds.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub backoff_ms: u64,
}

/// Per-event trace snapshot recorded after processing one event.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct StepSnapshot {
    /// Echoed event kind.
    pub kind: EventKind,
    /// Congestion window after the event.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub cwnd: u64,
    /// Slow-start threshold after the event.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub ssthresh: u64,
    /// Consecutive retry count after the event.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub retry_count: u64,
    /// Retry backoff delay in milliseconds after the event.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub backoff_ms: u64,
}

/// Top-level output emitted by [`evaluate`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    /// Final controller state after all events.
    pub final_state: AimdState,
    /// Per-event snapshots in input order.
    pub steps: Vec<StepSnapshot>,
    /// Total `ack` events processed.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub ack_count: u64,
    /// Total `loss` events processed.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub loss_count: u64,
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
    check_safe_u64("config.minCwnd", input.config.min_cwnd)?;
    check_safe_u64("config.maxCwnd", input.config.max_cwnd)?;
    check_safe_u64("config.initSsthresh", input.config.init_ssthresh)?;
    check_safe_u64("config.baseBackoffMs", input.config.base_backoff_ms)?;
    check_safe_u64("config.maxBackoffMs", input.config.max_backoff_ms)?;
    Ok(())
}

/// Normalized minimum congestion window `min(config.min_cwnd, config.max_cwnd)`.
#[must_use]
pub const fn lo_cwnd(config: Config) -> u64 {
    if config.min_cwnd < config.max_cwnd {
        config.min_cwnd
    } else {
        config.max_cwnd
    }
}

/// Normalized base backoff `min(config.base_backoff_ms, config.max_backoff_ms)`.
#[must_use]
pub const fn lo_backoff(config: Config) -> u64 {
    if config.base_backoff_ms < config.max_backoff_ms {
        config.base_backoff_ms
    } else {
        config.max_backoff_ms
    }
}

/// Initializes the AIMD state from `config`.
#[must_use]
pub const fn init_state(config: Config) -> AimdState {
    AimdState {
        cwnd: lo_cwnd(config),
        ssthresh: config.init_ssthresh,
        retry_count: 0,
        backoff_ms: 0,
    }
}

/// Applies one [`AimdEvent`] to `state`, returning the updated [`AimdState`].
#[must_use]
pub fn step_state(config: Config, state: AimdState, event: AimdEvent) -> AimdState {
    match event.kind {
        EventKind::Ack => {
            let next_cwnd = if state.cwnd < state.ssthresh {
                let doubled = if state.cwnd == 0 {
                    1_u128
                } else {
                    u128::from(state.cwnd) * 2
                };
                let capped = doubled
                    .min(u128::from(state.ssthresh))
                    .min(u128::from(config.max_cwnd));
                u64::try_from(capped).unwrap_or(config.max_cwnd)
            } else {
                let incremented = (u128::from(state.cwnd) + 1).min(u128::from(config.max_cwnd));
                u64::try_from(incremented).unwrap_or(config.max_cwnd)
            };
            AimdState {
                cwnd: next_cwnd,
                ssthresh: state.ssthresh,
                retry_count: 0,
                backoff_ms: 0,
            }
        }
        EventKind::Loss => {
            let lo = lo_cwnd(config);
            let next_ssthresh = lo.max(state.cwnd / 2);
            let next_backoff = if state.retry_count == 0 {
                lo_backoff(config)
            } else {
                let doubled =
                    (u128::from(state.backoff_ms) * 2).min(u128::from(config.max_backoff_ms));
                u64::try_from(doubled).unwrap_or(config.max_backoff_ms)
            };
            AimdState {
                cwnd: lo,
                ssthresh: next_ssthresh,
                retry_count: state.retry_count + 1,
                backoff_ms: next_backoff,
            }
        }
    }
}

/// Evaluates an AIMD event sequence after verifying `MAX_SAFE_INT` bounds.
///
/// # Errors
///
/// Returns an error string when any integer field exceeds [`MAX_SAFE_INT`].
pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    validate_input(input)?;
    let mut state = init_state(input.config);
    let mut steps = Vec::with_capacity(input.events.len());
    let mut ack_count = 0_u64;
    let mut loss_count = 0_u64;

    for &ev in &input.events {
        state = step_state(input.config, state, ev);
        match ev.kind {
            EventKind::Ack => ack_count += 1,
            EventKind::Loss => loss_count += 1,
        }
        steps.push(StepSnapshot {
            kind: ev.kind,
            cwnd: state.cwnd,
            ssthresh: state.ssthresh,
            retry_count: state.retry_count,
            backoff_ms: state.backoff_ms,
        });
    }

    Ok(SpecOutput {
        final_state: state,
        steps,
        ack_count,
        loss_count,
    })
}

/// Strictly parses raw JSON and evaluates the AIMD backoff specification.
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
