//! Two-phase commit coordinator state machine matching `specs/16-two-phase-commit.md` and `Specs.TwoPhaseCommit`.

use serde::{Deserialize, Serialize};

use crate::wire::{
    MAX_SAFE_INT, WireError, deserialize_safe_u64, deserialize_safe_u64_vec, from_json_strict,
};

/// Canonical specification slug.
pub const SPEC_SLUG: &str = "two-phase-commit";

/// Coordinator protocol phase.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Phase {
    /// Initial idle phase before prepare begins.
    Init,
    /// Collecting participant prepare votes.
    Preparing,
    /// Terminal commit phase (absorbing).
    Committed,
    /// Terminal abort phase (absorbing).
    Aborted,
}

/// Coordinator input event kind.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum EventKind {
    /// Transition from `Phase::Init` to `Phase::Preparing`.
    StartPrepare,
    /// Participant votes yes during `Phase::Preparing`.
    VoteYes,
    /// Participant votes no during `Phase::Preparing`.
    VoteNo,
    /// Coordinator prepare timer expires during `Phase::Preparing`.
    Timeout,
}

/// Single event submitted to the coordinator state machine.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Event {
    /// Event kind.
    pub kind: EventKind,
    /// Participant identifier (checked against `participant_count` for votes).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub participant_id: u64,
}

/// Mutable state of the two-phase commit coordinator.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct CoordinatorState {
    /// Current coordinator phase.
    pub phase: Phase,
    /// Distinct participant IDs that voted yes while `Phase::Preparing`.
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub yes_voters: Vec<u64>,
    /// Distinct participant IDs that voted no while `Phase::Preparing`.
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub no_voters: Vec<u64>,
    /// Whether a `EventKind::Timeout` triggered abort.
    pub timed_out: bool,
}

/// Trace record produced for each processed event.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct EventDecision {
    /// Event kind from input.
    pub kind: EventKind,
    /// Participant ID from input.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub participant_id: u64,
    /// Whether the event changed state or recorded a new vote.
    pub applied: bool,
    /// Coordinator phase immediately after handling this event.
    pub phase_after: Phase,
    /// Number of distinct yes votes recorded after handling this event.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub yes_count: u64,
}

/// Top-level input for two-phase commit verification.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    /// Total number of registered participants (`0 .. participant_count - 1`).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub participant_count: u64,
    /// Ordered sequence of events.
    pub events: Vec<Event>,
}

/// Output produced by evaluating a two-phase commit trace.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    /// Final coordinator state.
    pub final_state: CoordinatorState,
    /// Per-event decisions in input order.
    pub decisions: Vec<EventDecision>,
    /// Number of events with `applied == true`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub applied_count: u64,
    /// Number of events with `applied == false`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub ignored_count: u64,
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
    check_safe_u64("participantCount", input.participant_count)?;
    let ev_len = u64::try_from(input.events.len())
        .map_err(|_| WireError::Range(String::from("events length exceeds u64")))?;
    check_safe_u64("events.length", ev_len)?;
    for (idx, ev) in input.events.iter().enumerate() {
        check_safe_u64(&format!("events[{idx}].participantId"), ev.participant_id)?;
    }
    Ok(())
}

const fn init_state() -> CoordinatorState {
    CoordinatorState {
        phase: Phase::Init,
        yes_voters: Vec::new(),
        no_voters: Vec::new(),
        timed_out: false,
    }
}

fn step_preparing(
    participant_count: u64,
    state: &mut CoordinatorState,
    ev: Event,
    yes_len: u64,
) -> EventDecision {
    match ev.kind {
        EventKind::StartPrepare => EventDecision {
            kind: ev.kind,
            participant_id: ev.participant_id,
            applied: false,
            phase_after: Phase::Preparing,
            yes_count: yes_len,
        },
        EventKind::Timeout => {
            state.phase = Phase::Aborted;
            state.timed_out = true;
            EventDecision {
                kind: ev.kind,
                participant_id: ev.participant_id,
                applied: true,
                phase_after: Phase::Aborted,
                yes_count: yes_len,
            }
        }
        EventKind::VoteNo => {
            if ev.participant_id < participant_count {
                if !state.no_voters.contains(&ev.participant_id) {
                    state.no_voters.push(ev.participant_id);
                }
                state.phase = Phase::Aborted;
                EventDecision {
                    kind: ev.kind,
                    participant_id: ev.participant_id,
                    applied: true,
                    phase_after: Phase::Aborted,
                    yes_count: yes_len,
                }
            } else {
                EventDecision {
                    kind: ev.kind,
                    participant_id: ev.participant_id,
                    applied: false,
                    phase_after: Phase::Preparing,
                    yes_count: yes_len,
                }
            }
        }
        EventKind::VoteYes => {
            if ev.participant_id < participant_count
                && !state.yes_voters.contains(&ev.participant_id)
            {
                state.yes_voters.push(ev.participant_id);
                let next_yes = yes_len + 1;
                if next_yes == participant_count {
                    state.phase = Phase::Committed;
                }
                EventDecision {
                    kind: ev.kind,
                    participant_id: ev.participant_id,
                    applied: true,
                    phase_after: state.phase,
                    yes_count: next_yes,
                }
            } else {
                EventDecision {
                    kind: ev.kind,
                    participant_id: ev.participant_id,
                    applied: false,
                    phase_after: Phase::Preparing,
                    yes_count: yes_len,
                }
            }
        }
    }
}

fn step_state(participant_count: u64, state: &mut CoordinatorState, ev: Event) -> EventDecision {
    let yes_len = u64::try_from(state.yes_voters.len()).unwrap_or(u64::MAX);
    match state.phase {
        Phase::Committed | Phase::Aborted => EventDecision {
            kind: ev.kind,
            participant_id: ev.participant_id,
            applied: false,
            phase_after: state.phase,
            yes_count: yes_len,
        },
        Phase::Init => {
            if ev.kind == EventKind::StartPrepare {
                state.phase = Phase::Preparing;
                EventDecision {
                    kind: ev.kind,
                    participant_id: ev.participant_id,
                    applied: true,
                    phase_after: Phase::Preparing,
                    yes_count: yes_len,
                }
            } else {
                EventDecision {
                    kind: ev.kind,
                    participant_id: ev.participant_id,
                    applied: false,
                    phase_after: Phase::Init,
                    yes_count: yes_len,
                }
            }
        }
        Phase::Preparing => step_preparing(participant_count, state, ev, yes_len),
    }
}

/// Evaluates a [`SpecInput`] two-phase commit event trace after validating safe-integer bounds.
///
/// # Errors
///
/// Returns an explanatory message if any numeric field exceeds [`MAX_SAFE_INT`].
pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    validate_input(input)?;
    let mut state = init_state();
    let mut decisions = Vec::with_capacity(input.events.len());
    let mut applied_count = 0_u64;
    let mut ignored_count = 0_u64;

    for &ev in &input.events {
        let dec = step_state(input.participant_count, &mut state, ev);
        if dec.applied {
            applied_count += 1;
        } else {
            ignored_count += 1;
        }
        decisions.push(dec);
    }

    Ok(SpecOutput {
        final_state: state,
        decisions,
        applied_count,
        ignored_count,
    })
}

/// Validates strict unsigned JSON tokens, parses [`SpecInput`], and evaluates it to JSON.
///
/// # Errors
///
/// Returns an explanatory message on non-canonical numbers, unknown or missing keys, type
/// mismatches, or integers exceeding [`MAX_SAFE_INT`].
pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
