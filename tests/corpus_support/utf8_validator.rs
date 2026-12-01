use bluffproof_specs::specs::utf8_validator::SpecInput;

/// Returns boundary and scenario JSON inputs matching the Lean `decide` traces.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"bytes":[65,195,169,226,130,172,240,159,152,128]}"#),
        String::from(r#"{"bytes":[65,192,175]}"#),
        String::from(r#"{"bytes":[237,160,128]}"#),
        String::from(r#"{"bytes":[244,144,128,128]}"#),
        String::from(r#"{"bytes":[195,169,226,130]}"#),
        String::from(r#"{"bytes":[65,128]}"#),
        String::from(r#"{"bytes":[]}"#),
        String::from(r#"{"bytes":[65,256]}"#),
    ]
}

/// Returns invalid JSON inputs that must be rejected by strict wire validation.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"bytes":[],"extra":1}"#),
        String::from(r#"{"bytes":[9007199254740992]}"#),
        String::from(r#"{"bytes":[-1]}"#),
        String::from(r#"{"bytes":[1.5]}"#),
        String::from(r#"{"bytes":[1e1]}"#),
        String::from(r#"{"bytes":[-0]}"#),
    ]
}

fn mix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

fn push_encoded_scalar(out: &mut Vec<u64>, cp: u64) {
    if cp <= 0x7F {
        out.push(cp);
    } else if cp <= 0x7FF {
        out.push(0xC0 + cp / 64);
        out.push(0x80 + cp % 64);
    } else if cp <= 0xFFFF {
        out.push(0xE0 + cp / 4_096);
        out.push(0x80 + (cp / 64) % 64);
        out.push(0x80 + cp % 64);
    } else {
        out.push(0xF0 + cp / 262_144);
        out.push(0x80 + (cp / 4_096) % 64);
        out.push(0x80 + (cp / 64) % 64);
        out.push(0x80 + cp % 64);
    }
}

fn pick_scalar(word: u64) -> u64 {
    let raw = match word % 5 {
        0 => word % 0x80,
        1 => 0x80 + (word % (0x800 - 0x80)),
        2 => 0x800 + (word % (0x10_000 - 0x800)),
        3 => 0x10_000 + (word % (0x11_0000 - 0x10_000)),
        _ => 0x10_FFFF,
    };
    if (0xD800..=0xDFFF).contains(&raw) {
        0xE000
    } else {
        raw
    }
}

/// Deterministically maps arbitrary `u64` entropy words to a valid [`SpecInput`] JSON string.
#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let mut state = 0x10AF_F800_C0DE_0002_u64 ^ (entropy.len() as u64);
    for &word in entropy {
        state ^= word;
        let _ = mix64(&mut state);
    }

    let mode = mix64(&mut state) % 8;
    let bytes = match mode {
        0..=2 => {
            let count = usize::try_from(mix64(&mut state) % 6).unwrap_or(0);
            let mut out = Vec::with_capacity(count * 4);
            for _ in 0..count {
                push_encoded_scalar(&mut out, pick_scalar(mix64(&mut state)));
            }
            out
        }
        3 => vec![
            0xC0 + (mix64(&mut state) % 2),
            0x80 + (mix64(&mut state) % 64),
        ],
        4 => vec![
            0xED,
            0xA0 + (mix64(&mut state) % 32),
            0x80 + (mix64(&mut state) % 64),
        ],
        5 => vec![0xF4, 0x90 + (mix64(&mut state) % 48), 0x80, 0x80],
        6 => vec![256 + (mix64(&mut state) % 1_000)],
        _ => {
            let len = usize::try_from(mix64(&mut state) % 8).unwrap_or(0);
            (0..len).map(|_| mix64(&mut state) % 256).collect()
        }
    };

    let input = SpecInput { bytes };
    serde_json::to_string(&input).unwrap_or_else(|_| String::from(r#"{"bytes":[]}"#))
}
