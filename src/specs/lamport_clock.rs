//! Lamport logical clock simulation matching `specs/13-lamport-clock.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{
    MAX_SAFE_INT, WireError, deserialize_safe_u64, deserialize_safe_u64_vec, from_json_strict,
};

/// Canonical slug identifying this specification.
pub const SPEC_SLUG: &str = "lamport-clock";

/// Event kind inside a Lamport logical clock trace.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum EventKind {
    /// Internal node step advancing clock by `1`.
    Local,
    /// Outgoing message event advancing clock by `1`.
    Send,
    /// Incoming message event advancing clock to `max(local, remoteClock) + 1`.
    Recv,
}

/// Input event targeted at a single distributed node.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct ClockEvent {
    /// Zero-based index into `initialClocks`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub node_idx: u64,
    /// Event kind (`local`, `send`, or `recv`).
    pub kind: EventKind,
    /// Sender clock carried by `recv` events (ignored for `local` and `send`).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub remote_clock: u64,
}

/// Outcome status emitted for each simulated [`ClockEvent`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum EventStatus {
    /// Node clock strictly incremented within safe-integer bounds.
    Applied,
    /// `nodeIdx` fell outside `initialClocks.len()`.
    InvalidNode,
    /// Incrementing `base + 1` would exceed [`MAX_SAFE_INT`].
    Overflow,
}

/// Per-event execution trace record.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct EventTrace {
    /// Node index targeted by the event.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub node_idx: u64,
    /// Event kind echoed from the input.
    pub kind: EventKind,
    /// Remote clock echoed from the input.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub remote_clock: u64,
    /// Execution status.
    pub status: EventStatus,
    /// Node clock before the step (`0` when `status == EventStatus::InvalidNode`).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub prev_clock: u64,
    /// Node clock after the step (`0` when `status == EventStatus::InvalidNode`).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub next_clock: u64,
}

/// Input payload accepted by [`evaluate`] and [`evaluate_wire`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    /// Initial logical clocks for each node.
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub initial_clocks: Vec<u64>,
    /// Ordered sequence of events to simulate.
    pub events: Vec<ClockEvent>,
}

/// Deterministic output produced by [`evaluate`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    /// Final logical clocks across all nodes.
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub final_clocks: Vec<u64>,
    /// Per-event execution trace in input order.
    pub traces: Vec<EventTrace>,
    /// Number of events with [`EventStatus::Applied`].
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub applied_count: u64,
    /// Number of events with [`EventStatus::InvalidNode`].
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub invalid_node_count: u64,
    /// Number of events with [`EventStatus::Overflow`].
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub overflow_count: u64,
    /// Maximum value in `final_clocks`, or `0` if empty.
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

/// Evaluates Lamport logical clock simulation on a validated [`SpecInput`].
///
/// # Errors
///
/// Returns an error if any integer field in `input` exceeds [`MAX_SAFE_INT`].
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

/// Parses and evaluates a strict JSON wire string for [`SpecInput`].
///
/// # Errors
///
/// Returns an error if the JSON contains non-canonical number tokens, unknown fields,
/// invalid types, or integers exceeding [`MAX_SAFE_INT`].
pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
