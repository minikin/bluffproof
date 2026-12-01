//! Raft leader election vote safety specification matching `specs/15-raft-vote.md` and `Specs.RaftVote`.

use serde::{Deserialize, Deserializer, Serialize};

use crate::wire::{MAX_SAFE_INT, WireError, deserialize_safe_u64, from_json_strict};

/// Canonical specification slug.
pub const SPEC_SLUG: &str = "raft-vote";

fn deserialize_safe_option_u64<'de, D>(deserializer: D) -> Result<Option<u64>, D::Error>
where
    D: Deserializer<'de>,
{
    let value = Option::<u64>::deserialize(deserializer)?;
    if let Some(v) = value
        && v > MAX_SAFE_INT
    {
        return Err(serde::de::Error::custom(format!(
            "integer value {v} exceeds MAX_SAFE_INT ({MAX_SAFE_INT})"
        )));
    }
    Ok(value)
}

/// Persistent voter state for Raft leader election.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct VoterState {
    /// Latest term seen by this voter.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub current_term: u64,
    /// Candidate voted for in `current_term`, if any.
    #[serde(deserialize_with = "deserialize_safe_option_u64")]
    pub voted_for: Option<u64>,
    /// Term of the voter's last log entry.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub last_log_term: u64,
    /// Index of the voter's last log entry.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub last_log_index: u64,
}

/// Incoming `RequestVote` RPC arguments.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct RequestVote {
    /// Candidate's election term.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub term: u64,
    /// Candidate identifier requesting the vote.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub candidate_id: u64,
    /// Term of the candidate's last log entry.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub last_log_term: u64,
    /// Index of the candidate's last log entry.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub last_log_index: u64,
}

/// Reason a `RequestVote` RPC was denied, or `None` when granted.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum DenialReason {
    /// Vote was granted.
    None,
    /// Request term was strictly less than voter's `current_term`.
    StaleTerm,
    /// Voter already voted for a different candidate in this term.
    AlreadyVoted,
    /// Candidate log was strictly older than voter's log.
    StaleLog,
}

/// Decision emitted for one `RequestVote` RPC.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct VoteDecision {
    /// Term from the incoming request.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub request_term: u64,
    /// Candidate ID from the incoming request.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub candidate_id: u64,
    /// Voter's `current_term` after processing the request.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub response_term: u64,
    /// Whether the vote was granted.
    pub vote_granted: bool,
    /// Denial reason or `DenialReason::None`.
    pub reason: DenialReason,
    /// Voter's `voted_for` immediately after processing the request.
    #[serde(deserialize_with = "deserialize_safe_option_u64")]
    pub voted_for_after: Option<u64>,
}

/// Top-level input for Raft leader election safety.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    /// Starting voter state.
    pub initial_state: VoterState,
    /// Ordered sequence of `RequestVote` RPCs.
    pub requests: Vec<RequestVote>,
}

/// Output produced by evaluating a `RequestVote` sequence.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    /// Final voter state after all requests.
    pub final_state: VoterState,
    /// Per-request vote decisions in input order.
    pub decisions: Vec<VoteDecision>,
    /// Number of granted votes.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub granted_count: u64,
    /// Number of denied votes.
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
    check_safe_u64("initialState.currentTerm", input.initial_state.current_term)?;
    if let Some(vf) = input.initial_state.voted_for {
        check_safe_u64("initialState.votedFor", vf)?;
    }
    check_safe_u64(
        "initialState.lastLogTerm",
        input.initial_state.last_log_term,
    )?;
    check_safe_u64(
        "initialState.lastLogIndex",
        input.initial_state.last_log_index,
    )?;
    let req_len = u64::try_from(input.requests.len())
        .map_err(|_| WireError::Range(String::from("requests length exceeds u64")))?;
    check_safe_u64("requests.length", req_len)?;
    for (idx, req) in input.requests.iter().enumerate() {
        check_safe_u64(&format!("requests[{idx}].term"), req.term)?;
        check_safe_u64(&format!("requests[{idx}].candidateId"), req.candidate_id)?;
        check_safe_u64(&format!("requests[{idx}].lastLogTerm"), req.last_log_term)?;
        check_safe_u64(&format!("requests[{idx}].lastLogIndex"), req.last_log_index)?;
    }
    Ok(())
}

const fn is_log_up_to_date(state: VoterState, req: RequestVote) -> bool {
    req.last_log_term > state.last_log_term
        || (req.last_log_term == state.last_log_term && req.last_log_index >= state.last_log_index)
}

const fn can_vote_for(state: VoterState, candidate_id: u64) -> bool {
    match state.voted_for {
        None => true,
        Some(existing) => existing == candidate_id,
    }
}

const fn step_in_term(mut state: VoterState, req: RequestVote) -> (VoterState, VoteDecision) {
    if !can_vote_for(state, req.candidate_id) {
        let decision = VoteDecision {
            request_term: req.term,
            candidate_id: req.candidate_id,
            response_term: state.current_term,
            vote_granted: false,
            reason: DenialReason::AlreadyVoted,
            voted_for_after: state.voted_for,
        };
        return (state, decision);
    }
    if !is_log_up_to_date(state, req) {
        let decision = VoteDecision {
            request_term: req.term,
            candidate_id: req.candidate_id,
            response_term: state.current_term,
            vote_granted: false,
            reason: DenialReason::StaleLog,
            voted_for_after: state.voted_for,
        };
        return (state, decision);
    }
    state.voted_for = Some(req.candidate_id);
    let decision = VoteDecision {
        request_term: req.term,
        candidate_id: req.candidate_id,
        response_term: state.current_term,
        vote_granted: true,
        reason: DenialReason::None,
        voted_for_after: state.voted_for,
    };
    (state, decision)
}

const fn step(mut state: VoterState, req: RequestVote) -> (VoterState, VoteDecision) {
    if req.term < state.current_term {
        let decision = VoteDecision {
            request_term: req.term,
            candidate_id: req.candidate_id,
            response_term: state.current_term,
            vote_granted: false,
            reason: DenialReason::StaleTerm,
            voted_for_after: state.voted_for,
        };
        return (state, decision);
    }
    if req.term > state.current_term {
        state.current_term = req.term;
        state.voted_for = None;
    }
    step_in_term(state, req)
}

/// Evaluates a [`SpecInput`] sequence of `RequestVote` RPCs after validating safe-integer bounds.
///
/// # Errors
///
/// Returns an explanatory message if any numeric field exceeds [`MAX_SAFE_INT`].
pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    validate_input(input)?;
    let mut state = input.initial_state;
    let mut decisions = Vec::with_capacity(input.requests.len());
    let mut granted_count = 0_u64;
    let mut denied_count = 0_u64;

    for &req in &input.requests {
        let (next_state, dec) = step(state, req);
        state = next_state;
        if dec.vote_granted {
            granted_count += 1;
        } else {
            denied_count += 1;
        }
        decisions.push(dec);
    }

    Ok(SpecOutput {
        final_state: state,
        decisions,
        granted_count,
        denied_count,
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
