//! Fenced distributed lease lock matching `specs/17-lease-lock.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{MAX_SAFE_INT, WireError, deserialize_safe_u64, from_json_strict};

pub const SPEC_SLUG: &str = "lease-lock";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum LeaseOpKind {
    Acquire,
    Renew,
    Release,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct LeaseOp {
    pub op: LeaseOpKind,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub client_id: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub now_ms: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub ttl_ms: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum LeaseOutcome {
    Acquired,
    Renewed,
    Released,
    Rejected,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct LeaseState {
    pub held: bool,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub owner_id: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub fence_token: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub expires_at_ms: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub last_time_ms: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct LeaseDecision {
    pub op: LeaseOpKind,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub client_id: u64,
    pub outcome: LeaseOutcome,
    pub held: bool,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub owner_id: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub fence_token: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub expires_at_ms: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub effective_time_ms: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    pub operations: Vec<LeaseOp>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    pub final_state: LeaseState,
    pub decisions: Vec<LeaseDecision>,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub acquired_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub renewed_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub released_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub rejected_count: u64,
}

fn check_safe_field(field: &str, value: u64) -> Result<(), WireError> {
    if value > MAX_SAFE_INT {
        return Err(WireError::Range(format!(
            "field '{field}' value {value} exceeds MAX_SAFE_INT ({MAX_SAFE_INT})"
        )));
    }
    Ok(())
}

#[must_use]
pub const fn init_state() -> LeaseState {
    LeaseState {
        held: false,
        owner_id: 0,
        fence_token: 0,
        expires_at_ms: 0,
        last_time_ms: 0,
    }
}

fn normalize_state(state: LeaseState, now_ms: u64) -> LeaseState {
    let eff_now_ms = state.last_time_ms.max(now_ms);
    if state.held && state.expires_at_ms <= eff_now_ms {
        LeaseState {
            held: false,
            owner_id: 0,
            fence_token: state.fence_token,
            expires_at_ms: 0,
            last_time_ms: eff_now_ms,
        }
    } else {
        LeaseState {
            held: state.held,
            owner_id: state.owner_id,
            fence_token: state.fence_token,
            expires_at_ms: state.expires_at_ms,
            last_time_ms: eff_now_ms,
        }
    }
}

const fn make_decision(op: LeaseOp, outcome: LeaseOutcome, state: LeaseState) -> LeaseDecision {
    LeaseDecision {
        op: op.op,
        client_id: op.client_id,
        outcome,
        held: state.held,
        owner_id: state.owner_id,
        fence_token: state.fence_token,
        expires_at_ms: state.expires_at_ms,
        effective_time_ms: state.last_time_ms,
    }
}

fn clamped_expiry(eff_now_ms: u64, ttl_ms: u64) -> u64 {
    let sum = u128::from(eff_now_ms) + u128::from(ttl_ms);
    let cap = u128::from(MAX_SAFE_INT);
    u64::try_from(sum.min(cap)).unwrap_or(MAX_SAFE_INT)
}

#[must_use]
pub fn step(state: LeaseState, op: LeaseOp) -> (LeaseState, LeaseDecision) {
    let base = normalize_state(state, op.now_ms);
    let eff_now_ms = base.last_time_ms;
    let next_expires = clamped_expiry(eff_now_ms, op.ttl_ms);

    match op.op {
        LeaseOpKind::Acquire => {
            if !base.held && eff_now_ms < next_expires {
                let next_state = LeaseState {
                    held: true,
                    owner_id: op.client_id,
                    fence_token: base.fence_token + 1,
                    expires_at_ms: next_expires,
                    last_time_ms: eff_now_ms,
                };
                (
                    next_state,
                    make_decision(op, LeaseOutcome::Acquired, next_state),
                )
            } else {
                (base, make_decision(op, LeaseOutcome::Rejected, base))
            }
        }
        LeaseOpKind::Renew => {
            if base.held && base.owner_id == op.client_id && eff_now_ms < next_expires {
                let next_state = LeaseState {
                    held: true,
                    owner_id: base.owner_id,
                    fence_token: base.fence_token,
                    expires_at_ms: next_expires,
                    last_time_ms: eff_now_ms,
                };
                (
                    next_state,
                    make_decision(op, LeaseOutcome::Renewed, next_state),
                )
            } else {
                (base, make_decision(op, LeaseOutcome::Rejected, base))
            }
        }
        LeaseOpKind::Release => {
            if base.held && base.owner_id == op.client_id {
                let next_state = LeaseState {
                    held: false,
                    owner_id: 0,
                    fence_token: base.fence_token,
                    expires_at_ms: 0,
                    last_time_ms: eff_now_ms,
                };
                (
                    next_state,
                    make_decision(op, LeaseOutcome::Released, next_state),
                )
            } else {
                (base, make_decision(op, LeaseOutcome::Rejected, base))
            }
        }
    }
}

pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    for (idx, op) in input.operations.iter().enumerate() {
        check_safe_field(&format!("operations[{idx}].clientId"), op.client_id)?;
        check_safe_field(&format!("operations[{idx}].nowMs"), op.now_ms)?;
        check_safe_field(&format!("operations[{idx}].ttlMs"), op.ttl_ms)?;
    }

    let mut state = init_state();
    let mut decisions = Vec::with_capacity(input.operations.len());
    let mut acquired_count = 0_u64;
    let mut renewed_count = 0_u64;
    let mut released_count = 0_u64;
    let mut rejected_count = 0_u64;

    for &op in &input.operations {
        let (next_state, decision) = step(state, op);
        state = next_state;
        match decision.outcome {
            LeaseOutcome::Acquired => acquired_count += 1,
            LeaseOutcome::Renewed => renewed_count += 1,
            LeaseOutcome::Released => released_count += 1,
            LeaseOutcome::Rejected => rejected_count += 1,
        }
        decisions.push(decision);
    }

    Ok(SpecOutput {
        final_state: state,
        decisions,
        acquired_count,
        renewed_count,
        released_count,
        rejected_count,
    })
}

pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
