//! RFC 6901 JSON Pointer escaping, unescaping, and AST lookup matching `specs/11-json-pointer.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{
    MAX_SAFE_INT, WireError, deserialize_safe_u64, deserialize_safe_u64_vec, from_json_strict,
};

pub const SPEC_SLUG: &str = "json-pointer";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum ValueKind {
    Null,
    Bool,
    Uint,
    Str,
    Arr,
    Obj,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct ObjEntry {
    pub key: String,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub node_idx: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct AstNode {
    pub kind: ValueKind,
    pub bool_val: bool,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub uint_val: u64,
    pub str_val: String,
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub arr_elems: Vec<u64>,
    pub obj_entries: Vec<ObjEntry>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    pub nodes: Vec<AstNode>,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub root_idx: u64,
    pub pointer: String,
    pub raw_tokens: Vec<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum LookupStatus {
    Ok,
    InvalidPointer,
    InvalidEscape,
    DanglingRef,
    NotFound,
    InvalidIndex,
    OutOfBounds,
    TypeMismatch,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    pub status: LookupStatus,
    pub found: bool,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub matched_node_idx: u64,
    pub matched_kind: ValueKind,
    pub matched_bool_val: bool,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub matched_uint_val: u64,
    pub matched_str_val: String,
    pub parsed_tokens: Vec<String>,
    pub escaped_pointer: String,
    pub round_trip_ok: bool,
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
    check_safe_u64("payload.rootIdx", input.root_idx)?;
    for (idx, node) in input.nodes.iter().enumerate() {
        check_safe_u64(&format!("nodes[{idx}].uintVal"), node.uint_val)?;
        for (elem_idx, &elem) in node.arr_elems.iter().enumerate() {
            check_safe_u64(&format!("nodes[{idx}].arrElems[{elem_idx}]"), elem)?;
        }
        for (entry_idx, entry) in node.obj_entries.iter().enumerate() {
            check_safe_u64(
                &format!("nodes[{idx}].objEntries[{entry_idx}].nodeIdx"),
                entry.node_idx,
            )?;
        }
    }
    Ok(())
}

fn escape_token(token: &str) -> String {
    let mut out = String::with_capacity(token.len());
    for ch in token.chars() {
        match ch {
            '~' => out.push_str("~0"),
            '/' => out.push_str("~1"),
            _ => out.push(ch),
        }
    }
    out
}

fn format_pointer(tokens: &[String]) -> String {
    let mut out = String::new();
    for tok in tokens {
        out.push('/');
        out.push_str(&escape_token(tok));
    }
    out
}

fn unescape_token(raw: &str) -> Result<String, LookupStatus> {
    let mut out = String::with_capacity(raw.len());
    let mut chars = raw.chars();
    while let Some(ch) = chars.next() {
        if ch == '~' {
            match chars.next() {
                Some('0') => out.push('~'),
                Some('1') => out.push('/'),
                _ => return Err(LookupStatus::InvalidEscape),
            }
        } else {
            out.push(ch);
        }
    }
    Ok(out)
}

fn parse_pointer(pointer: &str) -> Result<Vec<String>, LookupStatus> {
    if pointer.is_empty() {
        return Ok(Vec::new());
    }
    let Some(rest) = pointer.strip_prefix('/') else {
        return Err(LookupStatus::InvalidPointer);
    };
    rest.split('/').map(unescape_token).collect()
}

fn parse_array_index(token: &str) -> Result<usize, LookupStatus> {
    if token == "-" {
        return Err(LookupStatus::NotFound);
    }
    let bytes = token.as_bytes();
    if bytes == b"0" {
        return Ok(0);
    }
    let Some(&first) = bytes.first() else {
        return Err(LookupStatus::InvalidIndex);
    };
    if !first.is_ascii_digit() || first == b'0' {
        return Err(LookupStatus::InvalidIndex);
    }
    if !bytes[1..].iter().all(u8::is_ascii_digit) {
        return Err(LookupStatus::InvalidIndex);
    }
    // Any syntactically valid decimal index overflowing usize exceeds arr_elems.len().
    token
        .parse::<usize>()
        .map_err(|_| LookupStatus::OutOfBounds)
}

fn lookup_tokens<'a>(
    nodes: &'a [AstNode],
    start_idx: u64,
    tokens: &[String],
) -> Result<(u64, &'a AstNode), LookupStatus> {
    let mut cur_u64 = start_idx;
    for tok in tokens {
        let cur_idx = usize::try_from(cur_u64).map_err(|_| LookupStatus::DanglingRef)?;
        let node = nodes.get(cur_idx).ok_or(LookupStatus::DanglingRef)?;
        match node.kind {
            ValueKind::Obj => {
                let entry = node
                    .obj_entries
                    .iter()
                    .find(|entry| entry.key == *tok)
                    .ok_or(LookupStatus::NotFound)?;
                cur_u64 = entry.node_idx;
            }
            ValueKind::Arr => {
                let arr_idx = parse_array_index(tok)?;
                let &next_idx = node
                    .arr_elems
                    .get(arr_idx)
                    .ok_or(LookupStatus::OutOfBounds)?;
                cur_u64 = next_idx;
            }
            ValueKind::Null | ValueKind::Bool | ValueKind::Uint | ValueKind::Str => {
                return Err(LookupStatus::TypeMismatch);
            }
        }
    }
    let final_idx = usize::try_from(cur_u64).map_err(|_| LookupStatus::DanglingRef)?;
    let node = nodes.get(final_idx).ok_or(LookupStatus::DanglingRef)?;
    Ok((cur_u64, node))
}

fn project_failure(
    status: LookupStatus,
    parsed_tokens: Vec<String>,
    escaped_pointer: String,
    round_trip_ok: bool,
) -> SpecOutput {
    SpecOutput {
        status,
        found: false,
        matched_node_idx: 0,
        matched_kind: ValueKind::Null,
        matched_bool_val: false,
        matched_uint_val: 0,
        matched_str_val: String::new(),
        parsed_tokens,
        escaped_pointer,
        round_trip_ok,
    }
}

pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    validate_input(input)?;
    let escaped_pointer = format_pointer(&input.raw_tokens);
    let round_trip_ok = parse_pointer(&escaped_pointer).is_ok_and(|rt| rt == input.raw_tokens);

    let tokens = match parse_pointer(&input.pointer) {
        Ok(tokens) => tokens,
        Err(status) => {
            return Ok(project_failure(
                status,
                Vec::new(),
                escaped_pointer,
                round_trip_ok,
            ));
        }
    };

    match lookup_tokens(&input.nodes, input.root_idx, &tokens) {
        Ok((node_idx, node)) => Ok(SpecOutput {
            status: LookupStatus::Ok,
            found: true,
            matched_node_idx: node_idx,
            matched_kind: node.kind,
            matched_bool_val: if node.kind == ValueKind::Bool {
                node.bool_val
            } else {
                false
            },
            matched_uint_val: if node.kind == ValueKind::Uint {
                node.uint_val
            } else {
                0
            },
            matched_str_val: if node.kind == ValueKind::Str {
                node.str_val.clone()
            } else {
                String::new()
            },
            parsed_tokens: tokens,
            escaped_pointer,
            round_trip_ok,
        }),
        Err(status) => Ok(project_failure(
            status,
            tokens,
            escaped_pointer,
            round_trip_ok,
        )),
    }
}

pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
