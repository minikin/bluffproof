//! Generic Cell Rate Algorithm (GCRA) rate limiter matching `specs/03-gcra.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{MAX_SAFE_INT, WireError, deserialize_safe_u64, from_json_strict};

pub const SPEC_SLUG: &str = "gcra";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Config {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub emission_interval: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub delay_tolerance: u64,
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
pub struct WireState {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub tat_capped: u64,
    pub tat_overflowed: bool,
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
    pub tat_capped: u64,
    pub tat_overflowed: bool,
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
    pub final_state: WireState,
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
    check_safe_u64("config.emissionInterval", input.config.emission_interval)?;
    check_safe_u64("config.delayTolerance", input.config.delay_tolerance)?;
    for req in &input.requests {
        check_safe_u64("request.timestampMs", req.timestamp_ms)?;
        check_safe_u64("request.cost", req.cost)?;
    }
    Ok(())
}

#[must_use]
pub fn to_wire_state(tat: u128) -> WireState {
    let max_safe = u128::from(MAX_SAFE_INT);
    let tat_overflowed = tat > max_safe;
    let tat_capped = u64::try_from(tat.min(max_safe)).unwrap_or(MAX_SAFE_INT);
    WireState {
        tat_capped,
        tat_overflowed,
    }
}

#[must_use]
pub fn step(config: Config, tat: u128, request: Request) -> (u128, Decision) {
    let ts = u128::from(request.timestamp_ms);
    let base = ts.max(tat);
    if ts + u128::from(config.delay_tolerance) >= base {
        // Widen to u128 because cost * emission_interval can reach (2^53 - 1)^2 < 2^106.
        let next_tat = base + u128::from(request.cost) * u128::from(config.emission_interval);
        let wire = to_wire_state(next_tat);
        let decision = Decision {
            timestamp_ms: request.timestamp_ms,
            cost: request.cost,
            outcome: Outcome::Allowed,
            tat_capped: wire.tat_capped,
            tat_overflowed: wire.tat_overflowed,
        };
        (next_tat, decision)
    } else {
        let wire = to_wire_state(tat);
        let decision = Decision {
            timestamp_ms: request.timestamp_ms,
            cost: request.cost,
            outcome: Outcome::Denied,
            tat_capped: wire.tat_capped,
            tat_overflowed: wire.tat_overflowed,
        };
        (tat, decision)
    }
}

pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    validate_input(input)?;
    let mut tat = 0_u128;
    let mut decisions = Vec::with_capacity(input.requests.len());
    let mut allowed_count = 0_u64;
    let mut denied_count = 0_u64;

    for &req in &input.requests {
        let (next_tat, decision) = step(input.config, tat, req);
        tat = next_tat;
        match decision.outcome {
            Outcome::Allowed => allowed_count += 1,
            Outcome::Denied => denied_count += 1,
        }
        decisions.push(decision);
    }

    Ok(SpecOutput {
        final_state: to_wire_state(tat),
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
