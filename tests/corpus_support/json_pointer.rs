use super::EntropyRng;
use bluffproof_specs::MAX_SAFE_INT;
use bluffproof_specs::specs::json_pointer::{AstNode, ObjEntry, SpecInput, ValueKind};

fn format_pointer(tokens: &[String]) -> String {
    let mut out = String::new();
    for tok in tokens {
        out.push('/');
        for ch in tok.chars() {
            match ch {
                '~' => out.push_str("~0"),
                '/' => out.push_str("~1"),
                _ => out.push(ch),
            }
        }
    }
    out
}

/// Returns canonical boundary [`SpecInput`] JSON strings matching the Lean `decide` examples.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"nodes":[{"kind":"obj","boolVal":false,"uintVal":0,"strVal":"","arrElems":[],"objEntries":[{"key":"a/b","nodeIdx":1},{"key":"m~n","nodeIdx":2}]},{"kind":"arr","boolVal":false,"uintVal":0,"strVal":"","arrElems":[3],"objEntries":[]},{"kind":"str","boolVal":false,"uintVal":0,"strVal":"tilde","arrElems":[],"objEntries":[]},{"kind":"uint","boolVal":false,"uintVal":42,"strVal":"","arrElems":[],"objEntries":[]}],"rootIdx":0,"pointer":"/a~1b/0","rawTokens":["a/b","m~n","~1"]}"#,
        ),
        String::from(
            r#"{"nodes":[{"kind":"obj","boolVal":false,"uintVal":0,"strVal":"","arrElems":[],"objEntries":[{"key":"~1","nodeIdx":1},{"key":"","nodeIdx":2}]},{"kind":"bool","boolVal":true,"uintVal":0,"strVal":"","arrElems":[],"objEntries":[]},{"kind":"str","boolVal":false,"uintVal":0,"strVal":"empty","arrElems":[],"objEntries":[]}],"rootIdx":0,"pointer":"/~01","rawTokens":[""]}"#,
        ),
        String::from(
            r#"{"nodes":[{"kind":"arr","boolVal":false,"uintVal":0,"strVal":"","arrElems":[1],"objEntries":[]},{"kind":"str","boolVal":false,"uintVal":0,"strVal":"item","arrElems":[],"objEntries":[]}],"rootIdx":0,"pointer":"/01","rawTokens":[]}"#,
        ),
        String::from(
            r#"{"nodes":[{"kind":"arr","boolVal":false,"uintVal":0,"strVal":"","arrElems":[1],"objEntries":[]},{"kind":"str","boolVal":false,"uintVal":0,"strVal":"item","arrElems":[],"objEntries":[]}],"rootIdx":0,"pointer":"/bad~2","rawTokens":["x"]}"#,
        ),
        format!(
            r#"{{"nodes":[{{"kind":"uint","boolVal":false,"uintVal":{MAX_SAFE_INT},"strVal":"","arrElems":[],"objEntries":[]}}],"rootIdx":0,"pointer":"","rawTokens":["/","~","~01"]}}"#
        ),
    ]
}

/// Returns malformed or out-of-contract JSON wire strings that must be rejected.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"nodes":[],"rootIdx":0,"pointer":"","rawTokens":[],"extra":1}"#),
        String::from(r#"{"nodes":[],"rootIdx":9007199254740992,"pointer":"","rawTokens":[]}"#),
        String::from(r#"{"nodes":[],"rootIdx":-1,"pointer":"","rawTokens":[]}"#),
        String::from(r#"{"nodes":[],"rootIdx":1.5,"pointer":"","rawTokens":[]}"#),
        String::from(r#"{"nodes":[],"rootIdx":1e1,"pointer":"","rawTokens":[]}"#),
        String::from(r#"{"nodes":[],"rootIdx":-0,"pointer":"","rawTokens":[]}"#),
    ]
}

fn pick_token(rng: &mut EntropyRng) -> String {
    const TOKENS: [&str; 12] = [
        "",
        "0",
        "1",
        "01",
        "-",
        "a/b",
        "m~n",
        "~1",
        "~01",
        "alpha",
        "beta",
        "99999999999999999999",
    ];
    let idx = usize::try_from(rng.next_u64() % (TOKENS.len() as u64)).unwrap_or(0);
    String::from(TOKENS[idx])
}

/// Deterministically generates a valid [`SpecInput`] JSON string from arbitrary `u64` entropy.
#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let mut rng = EntropyRng::from_slice(entropy);
    let node_count = usize::try_from((rng.next_u64() % 6) + 1).unwrap_or(1);
    let mut nodes = Vec::with_capacity(node_count);

    for _ in 0..node_count {
        let kind = match rng.next_u64() % 6 {
            0 => ValueKind::Null,
            1 => ValueKind::Bool,
            2 => ValueKind::Uint,
            3 => ValueKind::Str,
            4 => ValueKind::Arr,
            _ => ValueKind::Obj,
        };
        let uint_val = match rng.next_u64() % 5 {
            0 => 0,
            1 => 1,
            2 => MAX_SAFE_INT,
            3 => MAX_SAFE_INT - 1,
            _ => rng.next_u64() & MAX_SAFE_INT,
        };
        let elem_len = usize::try_from(rng.next_u64() % 4).unwrap_or(0);
        let mut arr_elems = Vec::with_capacity(elem_len);
        for _ in 0..elem_len {
            let target = if rng.next_u64().is_multiple_of(8) {
                u64::try_from(node_count).unwrap_or(0)
            } else {
                rng.next_u64() % u64::try_from(node_count).unwrap_or(1)
            };
            arr_elems.push(target);
        }
        let entry_len = usize::try_from(rng.next_u64() % 4).unwrap_or(0);
        let mut obj_entries = Vec::with_capacity(entry_len);
        for _ in 0..entry_len {
            obj_entries.push(ObjEntry {
                key: pick_token(&mut rng),
                node_idx: rng.next_u64() % u64::try_from(node_count + 1).unwrap_or(1),
            });
        }
        nodes.push(AstNode {
            kind,
            bool_val: (rng.next_u64() & 1) == 1,
            uint_val,
            str_val: pick_token(&mut rng),
            arr_elems,
            obj_entries,
        });
    }

    let raw_len = usize::try_from(rng.next_u64() % 5).unwrap_or(0);
    let raw_tokens: Vec<String> = (0..raw_len).map(|_| pick_token(&mut rng)).collect();
    let pointer = match rng.next_u64() % 5 {
        0 => String::new(),
        1 => String::from("no-leading-slash"),
        2 => String::from("/bad~2/0"),
        3 => String::from("/bad~"),
        _ => {
            let depth = usize::try_from(rng.next_u64() % 4).unwrap_or(0);
            let ptr_tokens: Vec<String> = (0..depth).map(|_| pick_token(&mut rng)).collect();
            format_pointer(&ptr_tokens)
        }
    };
    let root_idx = if rng.next_u64().is_multiple_of(10) {
        u64::try_from(node_count).unwrap_or(0)
    } else {
        rng.next_u64() % u64::try_from(node_count).unwrap_or(1)
    };

    let input = SpecInput {
        nodes,
        root_idx,
        pointer,
        raw_tokens,
    };
    serde_json::to_string(&input).unwrap_or_else(|_| String::from("{}"))
}
