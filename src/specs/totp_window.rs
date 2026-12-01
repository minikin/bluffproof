//! RFC 6238 TOTP drift-window and replay-protection specification matching `specs/34-totp-window.md` and `Specs.TotpWindow`.

use serde::{Deserialize, Serialize};

use crate::wire::{MAX_SAFE_INT, WireError, deserialize_safe_u64, from_json_strict};

pub const SPEC_SLUG: &str = "totp-window";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Config {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub step_sec: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub window_steps: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub last_accepted_step: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct TotpAttempt {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub now_sec: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub candidate_step: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum VerifyReason {
    Accepted,
    InvalidConfig,
    OutOfWindow,
    Replay,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct TotpState {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub last_accepted_step: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct AttemptDecision {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub now_sec: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub current_step: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub candidate_step: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub window_start: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub window_end: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub abs_drift: u64,
    pub accepted: bool,
    pub reason: VerifyReason,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub last_accepted_step_after: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    pub config: Config,
    pub attempts: Vec<TotpAttempt>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    pub final_state: TotpState,
    pub decisions: Vec<AttemptDecision>,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub accepted_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub rejected_count: u64,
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
    check_safe_u64("config.stepSec", input.config.step_sec)?;
    check_safe_u64("config.windowSteps", input.config.window_steps)?;
    check_safe_u64("config.lastAcceptedStep", input.config.last_accepted_step)?;
    let attempts_len = u64::try_from(input.attempts.len())
        .map_err(|_| WireError::Range(String::from("attempts length exceeds u64")))?;
    check_safe_u64("attempts.length", attempts_len)?;
    for (idx, attempt) in input.attempts.iter().enumerate() {
        check_safe_u64(&format!("attempts[{idx}].nowSec"), attempt.now_sec)?;
        check_safe_u64(
            &format!("attempts[{idx}].candidateStep"),
            attempt.candidate_step,
        )?;
    }
    Ok(())
}

fn step(cfg: Config, mut st: TotpState, attempt: TotpAttempt) -> (TotpState, AttemptDecision) {
    if cfg.step_sec == 0 {
        let dec = AttemptDecision {
            now_sec: attempt.now_sec,
            current_step: 0,
            candidate_step: attempt.candidate_step,
            window_start: 0,
            window_end: 0,
            abs_drift: 0,
            accepted: false,
            reason: VerifyReason::InvalidConfig,
            last_accepted_step_after: st.last_accepted_step,
        };
        return (st, dec);
    }

    let current_step = attempt.now_sec / cfg.step_sec;
    let window_start = current_step.saturating_sub(cfg.window_steps);
    let window_end_exact = u128::from(current_step) + u128::from(cfg.window_steps);
    let window_end =
        u64::try_from(window_end_exact.min(u128::from(MAX_SAFE_INT))).unwrap_or(MAX_SAFE_INT);
    let abs_drift = attempt.candidate_step.abs_diff(current_step);
    let in_window = attempt.candidate_step >= window_start
        && u128::from(attempt.candidate_step) <= window_end_exact;

    if !in_window {
        let dec = AttemptDecision {
            now_sec: attempt.now_sec,
            current_step,
            candidate_step: attempt.candidate_step,
            window_start,
            window_end,
            abs_drift,
            accepted: false,
            reason: VerifyReason::OutOfWindow,
            last_accepted_step_after: st.last_accepted_step,
        };
        return (st, dec);
    }

    if attempt.candidate_step <= st.last_accepted_step {
        let dec = AttemptDecision {
            now_sec: attempt.now_sec,
            current_step,
            candidate_step: attempt.candidate_step,
            window_start,
            window_end,
            abs_drift,
            accepted: false,
            reason: VerifyReason::Replay,
            last_accepted_step_after: st.last_accepted_step,
        };
        return (st, dec);
    }

    st.last_accepted_step = attempt.candidate_step;
    let dec = AttemptDecision {
        now_sec: attempt.now_sec,
        current_step,
        candidate_step: attempt.candidate_step,
        window_start,
        window_end,
        abs_drift,
        accepted: true,
        reason: VerifyReason::Accepted,
        last_accepted_step_after: st.last_accepted_step,
    };
    (st, dec)
}

pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    validate_input(input)?;
    let mut state = TotpState {
        last_accepted_step: input.config.last_accepted_step,
    };
    let mut decisions = Vec::with_capacity(input.attempts.len());
    let mut accepted_count = 0_u64;
    let mut rejected_count = 0_u64;

    for &attempt in &input.attempts {
        let (next_state, dec) = step(input.config, state, attempt);
        state = next_state;
        if dec.accepted {
            accepted_count += 1;
        } else {
            rejected_count += 1;
        }
        decisions.push(dec);
    }

    Ok(SpecOutput {
        final_state: state,
        decisions,
        accepted_count,
        rejected_count,
    })
}

pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
