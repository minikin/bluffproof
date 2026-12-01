use bluffproof_specs::MAX_SAFE_INT;
use bluffproof_specs::specs::leb128::{SpecInput, encode_u64};

/// Returns boundary and scenario JSON inputs matching the Lean `decide` traces.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"value":624485,"bytes":[128,0]}"#),
        String::from(r#"{"value":9007199254740991,"bytes":[255,255,255,255,255,255,255,15]}"#),
        String::from(r#"{"value":0,"bytes":[128,128,128,128,128,128,128,16]}"#),
        String::from(r#"{"value":128,"bytes":[129,255]}"#),
        String::from(r#"{"value":127,"bytes":[]}"#),
        String::from(r#"{"value":1,"bytes":[0,0]}"#),
        String::from(r#"{"value":42,"bytes":[256]}"#),
    ]
}

/// Returns invalid JSON inputs that must be rejected by strict wire validation.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"value":0,"bytes":[],"extra":1}"#),
        String::from(r#"{"value":9007199254740992,"bytes":[]}"#),
        String::from(r#"{"value":0,"bytes":[-1]}"#),
        String::from(r#"{"value":1.5,"bytes":[0]}"#),
        String::from(r#"{"value":1e1,"bytes":[0]}"#),
        String::from(r#"{"value":-0,"bytes":[0]}"#),
    ]
}

fn mix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

fn pick_value(word: u64) -> u64 {
    match word % 8 {
        0 => 0,
        1 => 1,
        2 => 127,
        3 => 128,
        4 => 16_384,
        5 => 624_485,
        6 => MAX_SAFE_INT,
        _ => word & MAX_SAFE_INT,
    }
}

/// Deterministically maps arbitrary `u64` entropy words to a valid [`SpecInput`] JSON string.
#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let mut state = 0x091E_B128_C0DE_0001_u64 ^ (entropy.len() as u64);
    for &word in entropy {
        state ^= word;
        let _ = mix64(&mut state);
    }

    let value = pick_value(mix64(&mut state));
    let bytes = match mix64(&mut state) % 7 {
        0 => encode_u64(pick_value(mix64(&mut state))),
        1 => Vec::new(),
        2 => vec![128, 0],
        3 => vec![128 | (mix64(&mut state) % 128)],
        4 => vec![mix64(&mut state) % 128, mix64(&mut state) % 256],
        5 => vec![256 + (mix64(&mut state) % 1_000)],
        _ => {
            let len = usize::try_from(1 + (mix64(&mut state) % 10)).unwrap_or(1);
            (0..len).map(|_| mix64(&mut state) % 256).collect()
        }
    };

    let input = SpecInput { value, bytes };
    serde_json::to_string(&input).unwrap_or_else(|_| String::from(r#"{"value":0,"bytes":[0]}"#))
}
