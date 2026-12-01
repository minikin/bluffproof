//! Lamport logical clock simulation matching `specs/13-lamport-clock.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{
    MAX_SAFE_INT, WireError, deserialize_safe_u64, deserialize_safe_u64_vec, from_json_strict,
};

pub const SPEC_SLUG: &str = "lamport-clock";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum EventKind {
    Local,
    Send,
    Recv,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct ClockEvent {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub node_idx: u64,
    pub kind: EventKind,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub remote_clock: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum EventStatus {
    Applied,
    InvalidNode,
    Overflow,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct EventTrace {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub node_idx: u64,
    pub kind: EventKind,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub remote_clock: u64,
    pub status: EventStatus,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub prev_clock: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub next_clock: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub initial_clocks: Vec<u64>,
    pub events: Vec<ClockEvent>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub final_clocks: Vec<u64>,
    pub traces: Vec<EventTrace>,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub applied_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub invalid_node_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub overflow_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub max_clock: u64,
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
    for (idx, &clock) in input.initial_clocks.iter().enumerate() {
        check_safe_u64(&format!("initialClocks[{idx}]"), clock)?;
    }
    for (idx, event) in input.events.iter().enumerate() {
        check_safe_u64(&format!("events[{idx}].nodeIdx"), event.node_idx)?;
        check_safe_u64(&format!("events[{idx}].remoteClock"), event.remote_clock)?;
    }
    Ok(())
}

fn step(clocks: &mut [u64], event: ClockEvent) -> EventTrace {
    let valid = usize::try_from(event.node_idx)
        .ok()
        .and_then(|idx| clocks.get(idx).copied().map(|prev| (idx, prev)));

    let Some((idx, prev)) = valid else {
        return EventTrace {
            node_idx: event.node_idx,
            kind: event.kind,
            remote_clock: event.remote_clock,
            status: EventStatus::InvalidNode,
            prev_clock: 0,
            next_clock: 0,
        };
    };

    let base = match event.kind {
        EventKind::Local | EventKind::Send => prev,
        EventKind::Recv => prev.max(event.remote_clock),
    };

    if base < MAX_SAFE_INT {
        let next = base + 1;
        clocks[idx] = next;
        EventTrace {
            node_idx: event.node_idx,
            kind: event.kind,
            remote_clock: event.remote_clock,
            status: EventStatus::Applied,
            prev_clock: prev,
            next_clock: next,
        }
    } else {
        EventTrace {
            node_idx: event.node_idx,
            kind: event.kind,
            remote_clock: event.remote_clock,
            status: EventStatus::Overflow,
            prev_clock: prev,
            next_clock: prev,
        }
    }
}

pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    validate_input(input)?;
    let mut clocks = input.initial_clocks.clone();
    let mut traces = Vec::with_capacity(input.events.len());
    let mut applied_count: u64 = 0;
    let mut invalid_node_count: u64 = 0;
    let mut overflow_count: u64 = 0;

    for &event in &input.events {
        let trace = step(&mut clocks, event);
        match trace.status {
            EventStatus::Applied => applied_count += 1,
            EventStatus::InvalidNode => invalid_node_count += 1,
            EventStatus::Overflow => overflow_count += 1,
        }
        traces.push(trace);
    }

    let max_clock = clocks.iter().copied().max().unwrap_or(0);
    Ok(SpecOutput {
        final_clocks: clocks,
        traces,
        applied_count,
        invalid_node_count,
        overflow_count,
        max_clock,
    })
}

pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
