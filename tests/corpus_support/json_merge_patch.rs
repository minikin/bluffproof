use super::EntropyRng;
use bluffproof_specs::MAX_SAFE_INT;
use bluffproof_specs::specs::json_merge_patch::{
    MapEntry, PatchEntry, PatchOp, SpecInput, ValueKind,
};

/// Returns canonical boundary [`SpecInput`] JSON strings matching the Lean `decide` examples.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"target":[{"key":"b","kind":"str","uintVal":0,"strVal":"old","boolVal":false},{"key":"a","kind":"uint","uintVal":1,"strVal":"","boolVal":false}],"patch":[{"key":"b","op":"setStr","uintVal":0,"strVal":"new","boolVal":false},{"key":"a","op":"deleteNull","uintVal":0,"strVal":"","boolVal":false},{"key":"c","op":"setBool","uintVal":0,"strVal":"","boolVal":true}]}"#,
        ),
        format!(
            r#"{{"target":[{{"key":"z","kind":"uint","uintVal":7,"strVal":"noise","boolVal":true}},{{"key":"z","kind":"uint","uintVal":9,"strVal":"","boolVal":false}}],"patch":[{{"key":"missing","op":"deleteNull","uintVal":0,"strVal":"","boolVal":false}},{{"key":"a","op":"setUint","uintVal":{MAX_SAFE_INT},"strVal":"","boolVal":false}},{{"key":"a","op":"deleteNull","uintVal":0,"strVal":"","boolVal":false}}]}}"#
        ),
        String::from(r#"{"target":[],"patch":[]}"#),
        String::from(
            r#"{"target":[{"key":"k","kind":"bool","uintVal":0,"strVal":"","boolVal":false}],"patch":[{"key":"k","op":"setBool","uintVal":0,"strVal":"","boolVal":true},{"key":"k","op":"setUint","uintVal":42,"strVal":"","boolVal":false},{"key":"k","op":"deleteNull","uintVal":0,"strVal":"","boolVal":false}]}"#,
        ),
    ]
}

/// Returns malformed or out-of-contract JSON wire strings that must be rejected.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"target":[],"patch":[],"extra":1}"#),
        String::from(
            r#"{"target":[{"key":"k","kind":"uint","uintVal":9007199254740992,"strVal":"","boolVal":false}],"patch":[]}"#,
        ),
        String::from(
            r#"{"target":[{"key":"k","kind":"uint","uintVal":-1,"strVal":"","boolVal":false}],"patch":[]}"#,
        ),
        String::from(
            r#"{"target":[],"patch":[{"key":"k","op":"setUint","uintVal":1.5,"strVal":"","boolVal":false}]}"#,
        ),
        String::from(
            r#"{"target":[],"patch":[{"key":"k","op":"setUint","uintVal":1e1,"strVal":"","boolVal":false}]}"#,
        ),
        String::from(
            r#"{"target":[],"patch":[{"key":"k","op":"setUint","uintVal":-0,"strVal":"","boolVal":false}]}"#,
        ),
    ]
}

fn pick_key(rng: &mut EntropyRng) -> String {
    const KEYS: [&str; 10] = ["", "a", "b", "c", "k", "m", "x", "z", "alpha", "zeta"];
    let idx = usize::try_from(rng.next_u64() % (KEYS.len() as u64)).unwrap_or(0);
    String::from(KEYS[idx])
}

fn pick_uint(rng: &mut EntropyRng) -> u64 {
    match rng.next_u64() % 5 {
        0 => 0,
        1 => 1,
        2 => MAX_SAFE_INT,
        3 => MAX_SAFE_INT - 1,
        _ => rng.next_u64() & MAX_SAFE_INT,
    }
}

/// Deterministically generates a valid [`SpecInput`] JSON string from arbitrary `u64` entropy.
#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let mut rng = EntropyRng::from_slice(entropy);
    let target_len = usize::try_from(rng.next_u64() % 6).unwrap_or(0);
    let patch_len = usize::try_from(rng.next_u64() % 8).unwrap_or(0);

    let mut target = Vec::with_capacity(target_len);
    for _ in 0..target_len {
        let kind = match rng.next_u64() % 3 {
            0 => ValueKind::Uint,
            1 => ValueKind::Str,
            _ => ValueKind::Bool,
        };
        target.push(MapEntry {
            key: pick_key(&mut rng),
            kind,
            uint_val: pick_uint(&mut rng),
            str_val: pick_key(&mut rng),
            bool_val: (rng.next_u64() & 1) == 1,
        });
    }

    let mut patch = Vec::with_capacity(patch_len);
    for _ in 0..patch_len {
        let op = match rng.next_u64() % 4 {
            0 => PatchOp::SetUint,
            1 => PatchOp::SetStr,
            2 => PatchOp::SetBool,
            _ => PatchOp::DeleteNull,
        };
        patch.push(PatchEntry {
            key: pick_key(&mut rng),
            op,
            uint_val: pick_uint(&mut rng),
            str_val: pick_key(&mut rng),
            bool_val: (rng.next_u64() & 1) == 1,
        });
    }

    let input = SpecInput { target, patch };
    serde_json::to_string(&input).unwrap_or_else(|_| String::from("{}"))
}
