use super::EntropyRng;
use bluffproof_specs::MAX_SAFE_INT;
use bluffproof_specs::specs::http_byte_range::{RangeKind, SpecInput};

/// Returns boundary and scenario JSON inputs matching the Lean `decide` examples.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"entityLen":1000,"kind":"bounds","start":500,"end":1500}"#),
        String::from(r#"{"entityLen":1000,"kind":"suffix","start":77,"end":250}"#),
        String::from(r#"{"entityLen":50,"kind":"suffix","start":0,"end":9007199254740991}"#),
        String::from(
            r#"{"entityLen":9007199254740991,"kind":"open","start":9007199254740990,"end":123}"#,
        ),
        String::from(r#"{"entityLen":10,"kind":"bounds","start":8,"end":3}"#),
        String::from(r#"{"entityLen":0,"kind":"open","start":0,"end":0}"#),
    ]
}

/// Returns invalid wire JSON payloads that must be rejected.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"entityLen":100,"kind":"bounds","start":0,"end":10,"extra":1}"#),
        String::from(r#"{"entityLen":9007199254740992,"kind":"bounds","start":0,"end":10}"#),
        String::from(r#"{"entityLen":100,"kind":"bounds","start":-1,"end":10}"#),
        String::from(r#"{"entityLen":100,"kind":"bounds","start":1.5,"end":10}"#),
        String::from(r#"{"entityLen":100,"kind":"bounds","start":0,"end":1e1}"#),
        String::from(r#"{"entityLen":-0,"kind":"open","start":0,"end":0}"#),
        String::from(r#"{"entityLen":100,"kind":"unknown","start":0,"end":10}"#),
    ]
}

/// Deterministically maps arbitrary entropy words to a valid [`SpecInput`] JSON string.
#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let mut rng = EntropyRng::from_entropy(entropy);
    let kind = match rng.next_bounded(3) {
        0 => RangeKind::Bounds,
        1 => RangeKind::Suffix,
        _ => RangeKind::Open,
    };
    let entity_len = rng.next_uint();
    let start = match rng.next_bounded(5) {
        0 => 0,
        1 => entity_len.saturating_sub(1),
        2 => entity_len,
        3 => entity_len.saturating_add(1).min(MAX_SAFE_INT),
        _ => rng.next_uint(),
    };
    let end = match rng.next_bounded(5) {
        0 => 0,
        1 => start,
        2 => entity_len.saturating_sub(1),
        3 => start.saturating_add(rng.next_u64() % 64).min(MAX_SAFE_INT),
        _ => rng.next_uint(),
    };

    let input = SpecInput {
        entity_len,
        kind,
        start,
        end,
    };
    serde_json::to_string(&input).unwrap_or_default()
}
