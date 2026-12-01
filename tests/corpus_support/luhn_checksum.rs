use super::next_word;
use bluffproof_specs::MAX_SAFE_INT;
use bluffproof_specs::specs::luhn_checksum::{SpecInput, compute_check_digit};

fn all_digits(digits: &[u64]) -> bool {
    digits.iter().all(|&d| d <= 9)
}

/// Returns representative valid boundary JSON payloads matching the Lean `decide` examples.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"payload":[7,9,9,2,7,3,9,8,7,1],"candidate":[7,9,9,2,7,3,9,8,7,1,3]}"#),
        String::from(r#"{"payload":[],"candidate":[]}"#),
        String::from(r#"{"payload":[4,9,9,2,7,3,9,8,7,1],"candidate":[4,9,9,2,7,3,9,8,7,1,7]}"#),
        String::from(r#"{"payload":[1,10,3],"candidate":[9007199254740991]}"#),
    ]
}

/// Returns invalid JSON payloads that must be rejected across all wire validators.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"payload":[1],"candidate":[1],"extra":1}"#),
        String::from(r#"{"payload":[9007199254740992],"candidate":[]}"#),
        String::from(r#"{"payload":[1],"candidate":[-1]}"#),
        String::from(r#"{"payload":[1.5],"candidate":[]}"#),
        String::from(r#"{"payload":[1e1],"candidate":[-0]}"#),
    ]
}

fn pick_digit_or_oob(word: u64) -> u64 {
    if word.is_multiple_of(19) {
        match (word >> 4) % 4 {
            0 => 10,
            1 => 99,
            2 => MAX_SAFE_INT - 1,
            _ => MAX_SAFE_INT,
        }
    } else {
        word % 10
    }
}

/// Deterministically maps arbitrary `u64` entropy words to a valid [`SpecInput`] JSON string.
#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let payload_len = usize::try_from(next_word(entropy, 0, 5) % 18).unwrap_or(0);
    let mut payload = Vec::with_capacity(payload_len);
    for i in 0..payload_len {
        payload.push(pick_digit_or_oob(next_word(
            entropy,
            1 + i,
            u64::try_from(i).unwrap_or(0),
        )));
    }

    let cand_mode = next_word(entropy, 25, 0) % 5;
    let candidate = match cand_mode {
        0 => Vec::new(),
        1..=2 if all_digits(&payload) => {
            let mut full = payload.clone();
            full.push(compute_check_digit(&payload));
            if cand_mode == 2 && !full.is_empty() {
                let idx = usize::try_from(next_word(entropy, 26, 0)).unwrap_or(0) % full.len();
                let delta = 1 + (next_word(entropy, 27, 1) % 9);
                full[idx] = (full[idx] + delta) % 10;
            }
            full
        }
        _ => {
            let cand_len = usize::try_from(next_word(entropy, 28, 4) % 18).unwrap_or(0);
            let mut out = Vec::with_capacity(cand_len);
            for i in 0..cand_len {
                out.push(pick_digit_or_oob(next_word(
                    entropy,
                    29 + i,
                    u64::try_from(i).unwrap_or(0),
                )));
            }
            out
        }
    };

    serde_json::to_string(&SpecInput { payload, candidate })
        .unwrap_or_else(|_| String::from(r#"{"payload":[],"candidate":[]}"#))
}
