use super::EntropyRng;
use bluffproof_specs::MAX_SAFE_INT;
use bluffproof_specs::specs::two_phase_commit::{Event, EventKind, SpecInput};

/// Returns boundary and scenario JSON inputs matching the Lean `decide` examples.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"participantCount":2,"events":[{"kind":"startPrepare","participantId":0},{"kind":"voteYes","participantId":0},{"kind":"voteYes","participantId":0},{"kind":"voteYes","participantId":1},{"kind":"timeout","participantId":0}]}"#,
        ),
        String::from(
            r#"{"participantCount":3,"events":[{"kind":"startPrepare","participantId":0},{"kind":"voteYes","participantId":0},{"kind":"voteNo","participantId":2},{"kind":"voteYes","participantId":1}]}"#,
        ),
        String::from(
            r#"{"participantCount":0,"events":[{"kind":"voteYes","participantId":0},{"kind":"startPrepare","participantId":0},{"kind":"voteYes","participantId":0},{"kind":"timeout","participantId":0},{"kind":"voteNo","participantId":0}]}"#,
        ),
        String::from(
            r#"{"participantCount":9007199254740991,"events":[{"kind":"startPrepare","participantId":0},{"kind":"voteYes","participantId":9007199254740990},{"kind":"voteYes","participantId":9007199254740991}]}"#,
        ),
    ]
}

/// Returns invalid wire JSON payloads that must be rejected.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"participantCount":2,"events":[],"extra":1}"#),
        String::from(r#"{"participantCount":9007199254740992,"events":[]}"#),
        String::from(r#"{"participantCount":2,"events":[{"kind":"voteYes","participantId":-1}]}"#),
        String::from(r#"{"participantCount":1.5,"events":[]}"#),
        String::from(r#"{"participantCount":1e1,"events":[]}"#),
        String::from(r#"{"participantCount":-0,"events":[]}"#),
        String::from(
            r#"{"participantCount":2,"events":[{"kind":"startPrepare","participantId":0,"extra":1}]}"#,
        ),
    ]
}

/// Deterministically maps arbitrary entropy words to a valid [`SpecInput`] JSON string.
#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let mut rng = EntropyRng::from_entropy(entropy);
    let participant_count = match rng.next_bounded(8) {
        0 => 0,
        1 => 1,
        2 => MAX_SAFE_INT,
        3..=6 => u64::try_from(rng.next_bounded(6) + 1).unwrap_or(1),
        _ => rng.next_u64() % (MAX_SAFE_INT + 1),
    };

    let event_count = rng.next_bounded(16);
    let mut events = Vec::with_capacity(event_count);
    for idx in 0..event_count {
        let kind = if idx == 0 && rng.next_bounded(4) != 0 {
            EventKind::StartPrepare
        } else {
            match rng.next_bounded(6) {
                0 => EventKind::StartPrepare,
                1..=3 => EventKind::VoteYes,
                4 => EventKind::VoteNo,
                _ => EventKind::Timeout,
            }
        };
        let participant_id = if participant_count == 0 {
            u64::try_from(rng.next_bounded(3)).unwrap_or(0)
        } else if rng.next_bounded(6) == 0 {
            participant_count
                .saturating_add(u64::try_from(rng.next_bounded(3)).unwrap_or(0))
                .min(MAX_SAFE_INT)
        } else {
            rng.next_u64() % participant_count
        };
        events.push(Event {
            kind,
            participant_id,
        });
    }

    let input = SpecInput {
        participant_count,
        events,
    };
    serde_json::to_string(&input).unwrap_or_default()
}
