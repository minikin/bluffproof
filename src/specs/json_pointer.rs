//! RFC 6901 JSON Pointer escaping, unescaping, and AST lookup matching `specs/11-json-pointer.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{
    MAX_SAFE_INT, WireError, deserialize_safe_u64, deserialize_safe_u64_vec, from_json_strict,
};

/// Canonical slug identifying this specification.
pub const SPEC_SLUG: &str = "json-pointer";

/// Tagged JSON value kind inside an [`AstNode`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum ValueKind {
    /// JSON `null`.
    Null,
    /// JSON boolean.
    Bool,
    /// Unsigned safe integer in `0 ..= MAX_SAFE_INT`.
    Uint,
    /// UTF-8 string.
    Str,
    /// Ordered array of child node indices.
    Arr,
    /// Ordered list of object member entries.
    Obj,
}

/// Key-value edge inside an object [`AstNode`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct ObjEntry {
    /// Unescaped member key.
    pub key: String,
    /// Target child index inside [`SpecInput::nodes`].
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub node_idx: u64,
}

/// Non-recursive indexed AST node representing a JSON value.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct AstNode {
    /// Value discriminant tag.
    pub kind: ValueKind,
    /// Payload when `kind == ValueKind::Bool`.
    pub bool_val: bool,
    /// Payload when `kind == ValueKind::Uint`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub uint_val: u64,
    /// Payload when `kind == ValueKind::Str`.
    pub str_val: String,
    /// Child node indices when `kind == ValueKind::Arr`.
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub arr_elems: Vec<u64>,
    /// Key-value entries when `kind == ValueKind::Obj`.
    pub obj_entries: Vec<ObjEntry>,
}

/// Input payload accepted by [`evaluate`] and [`evaluate_wire`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    /// Indexed AST node table.
    pub nodes: Vec<AstNode>,
    /// Starting node index for pointer traversal.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub root_idx: u64,
    /// RFC 6901 JSON Pointer string to parse and look up.
    pub pointer: String,
    /// Unescaped reference tokens to format and round-trip verify.
    pub raw_tokens: Vec<String>,
}

/// Deterministic outcome status of pointer parsing and AST traversal.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum LookupStatus {
    /// Pointer resolved to a valid node in [`SpecInput::nodes`].
    Ok,
    /// Non-empty pointer did not start with `'/'`.
    InvalidPointer,
    /// Reference token contained an invalid `'~'` escape sequence.
    InvalidEscape,
    /// Root or child node index was outside `nodes.len()`.
    DanglingRef,
    /// Object member or `"-"` array token did not exist.
    NotFound,
    /// Array token violated RFC 6901 array-index syntax.
    InvalidIndex,
    /// Valid array index exceeded `arr_elems.len()`.
    OutOfBounds,
    /// Traversal attempted to descend into a scalar node.
    TypeMismatch,
}

/// Deterministic output produced by [`evaluate`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    /// Final lookup status.
    pub status: LookupStatus,
    /// `true` if and only if `status == LookupStatus::Ok`.
    pub found: bool,
    /// Index of the resolved node, or `0` on failure.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub matched_node_idx: u64,
    /// Kind of the resolved node, or [`ValueKind::Null`] on failure.
    pub matched_kind: ValueKind,
    /// Boolean payload when `matched_kind == ValueKind::Bool`, otherwise `false`.
    pub matched_bool_val: bool,
    /// Integer payload when `matched_kind == ValueKind::Uint`, otherwise `0`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub matched_uint_val: u64,
    /// String payload when `matched_kind == ValueKind::Str`, otherwise empty.
    pub matched_str_val: String,
    /// Unescaped tokens from `pointer`, or empty if `pointer` failed to parse.
    pub parsed_tokens: Vec<String>,
    /// RFC 6901 pointer formatted from `raw_tokens`.
    pub escaped_pointer: String,
    /// Whether parsing `escaped_pointer` recovers `raw_tokens`.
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

/// Evaluates RFC 6901 escaping and AST pointer lookup on a validated [`SpecInput`].
///
/// # Errors
///
/// Returns an error if any integer field in `input` exceeds [`MAX_SAFE_INT`].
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

/// Parses and evaluates a strict JSON wire string for [`SpecInput`].
///
/// # Errors
///
/// Returns an error if the JSON contains non-canonical number tokens, unknown fields,
/// invalid types, or integers exceeding [`MAX_SAFE_INT`].
pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
