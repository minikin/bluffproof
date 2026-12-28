use std::fs;
use std::path::Path;

use super::discovery::collect_lean_files;
use super::strip::strip_lean_comments_and_literals;
use super::tokens::{FORBIDDEN_KEYWORDS, FORBIDDEN_NAMES, is_ident_char, square_bracket_end};

/// Attributes that make Lean run the declaration they mark, by the exact name or by its ending.
/// They are common words, so they are rejected only inside an attribute list.
const FORBIDDEN_ATTRIBUTES: &[&str] = &[
    "init",
    "builtin_init",
    "export",
    "csimp",
    "tactic",
    "delab",
    "formatter",
    "parenthesizer",
    "incremental",
    "inductive_elab",
    "doElem_elab",
    "doElem_control_info",
    "computed_field",
    "cpass",
    "frameproc",
    "quot_precheck",
    "library_suggestions",
    "try_suggestion",
    "try_tactic",
    "grind_tactic",
    "sym_simproc",
    "sym_dsimproc",
    "sym_discharger",
    "missing_docs_handler",
    "unused_variables_ignore_fn",
    "code_action_provider",
    "server_rpc_method",
    "widget_module",
    "run_parser_attribute_hooks",
    "run_builtin_parser_attribute_hooks",
];
const FORBIDDEN_ATTRIBUTE_SUFFIXES: &[&str] = &[
    "_parser",
    "_formatter",
    "_parenthesizer",
    "_code_action",
    "_linter",
];

// Main.lean uses one unbounded stdio read loop; no spec module may use `partial`.
fn is_authorized_main_loop(tokens: &[&str]) -> bool {
    let valid_prefix = tokens.starts_with(&["private", "partial", "def", "loop"])
        || tokens.starts_with(&["partial", "def", "loop"]);
    valid_prefix && tokens.iter().filter(|&&tok| tok == "partial").count() == 1
}

#[cfg(test)]
pub(crate) fn scan_forbidden_tokens(formal_dir: &Path) -> Result<(), String> {
    scan_forbidden_tokens_with_main(formal_dir, &formal_dir.join("Main.lean"))
}

/// `main_path` is the oracle entry Lake builds, the one file allowed its stdio `partial` loop.
/// It is `formal/src/Main.lean` when the package sets `srcDir = "src"`.
pub(crate) fn scan_forbidden_tokens_with_main(
    formal_dir: &Path,
    main_path: &Path,
) -> Result<(), String> {
    let mut violations = Vec::new();
    for path in collect_lean_files(formal_dir)? {
        scan_file_forbidden_tokens(&path, path == main_path, &mut violations)?;
    }

    if violations.is_empty() {
        Ok(())
    } else {
        Err(violations.join("\n"))
    }
}

fn scan_file_forbidden_tokens(
    path: &Path,
    is_main: bool,
    violations: &mut Vec<String>,
) -> Result<(), String> {
    let content = fs::read_to_string(path)
        .map_err(|err| format!("failed to read {}: {err}", path.display()))?;
    let stripped = strip_lean_comments_and_literals(&content)
        .map_err(|err| format!("{}: {err}", path.display()))?;
    let mut add = |line_no: usize, what: String| {
        violations.push(format!("{}:{line_no}: forbidden {what}", path.display()));
    };
    for (idx, line) in without_quoted_keywords(&stripped).lines().enumerate() {
        for what in forbidden_in_line(line, is_main) {
            add(idx + 1, what);
        }
    }
    for (line_no, name) in forbidden_attributes(&stripped) {
        add(line_no, format!("'{name}' attribute"));
    }
    Ok(())
}

/// What a line of code holds that no model may use, apart from attributes.
fn forbidden_in_line(line: &str, is_main: bool) -> Vec<String> {
    let tokens = split_ident_tokens(line);
    let allowed_loop = is_main && is_authorized_main_loop(&tokens);
    let mut found = Vec::new();
    for &kw in FORBIDDEN_KEYWORDS {
        if !tokens.contains(&kw) || (kw == "partial" && allowed_loop) {
            continue;
        }
        found.push(keyword_violation(line, kw));
    }
    for option in ["+native", "#eval"] {
        if line.contains(option) {
            found.push(format!("'{option}'"));
        }
    }
    found
}

fn keyword_violation(line: &str, kw: &str) -> String {
    if line.contains(&format!(".{kw}")) {
        format!("'{kw}'. To use a field with this name, write `.«{kw}»`")
    } else {
        format!("'{kw}'")
    }
}

/// `stripped` with a neutral word for each «name» that only looks like a forbidden keyword. In an
/// attribute list Lean reads the name inside «» as the attribute, so it stays there.
pub(super) fn without_quoted_keywords(stripped: &str) -> String {
    let mut out = String::with_capacity(stripped.len());
    let mut rest = stripped;
    while let Some(start) = rest.find('«') {
        let (before, quoted) = rest.split_at(start);
        out.push_str(before);
        let Some(end) = quoted.find('»') else {
            rest = quoted;
            break;
        };
        let (name, after) = quoted.split_at(end + '»'.len_utf8());
        let word = &name['«'.len_utf8()..end];
        let harmless = FORBIDDEN_KEYWORDS.contains(&word)
            && !FORBIDDEN_NAMES.contains(&word)
            && !in_brackets(&out);
        out.push_str(if harmless { "«quoted»" } else { name });
        rest = after;
    }
    out.push_str(rest);
    out
}

/// Every word the scan looks for.
#[cfg(test)]
pub(crate) fn scanned_words() -> Vec<&'static str> {
    [FORBIDDEN_KEYWORDS, FORBIDDEN_ATTRIBUTES].concat()
}

/// Whether the end of `code` is inside an attribute list. An unclosed `@[` or `attribute [` counts.
fn in_brackets(code: &str) -> bool {
    let mut depth = 0_usize;
    for (offset, ch) in code.char_indices().rev() {
        match ch {
            ']' => depth += 1,
            '[' if depth > 0 => depth -= 1,
            '[' if is_attribute_bracket_prefix(&code[..offset]) => return true,
            _ => {}
        }
    }
    false
}

fn is_attribute_bracket_prefix(prefix: &str) -> bool {
    let trimmed = prefix.trim_end();
    trimmed.ends_with('@') || trimmed.ends_with("attribute")
}

/// The first construct in `stripped`, code without comments or literals, that runs when its
/// module is loaded, before `main`: `initialize`, `builtin_initialize`, `@[init]` or
/// `@[builtin_init]`.
pub(crate) fn runtime_initializer(stripped: &str) -> Option<&'static str> {
    let keyword = stripped
        .lines()
        .flat_map(split_ident_tokens)
        .find_map(|tok| match tok {
            "initialize" => Some("initialize"),
            "builtin_initialize" => Some("builtin_initialize"),
            _ => None,
        });
    keyword.or_else(|| {
        forbidden_attributes(stripped)
            .into_iter()
            .find_map(|(_, name)| match name {
                "init" => Some("@[init]"),
                "builtin_init" => Some("@[builtin_init]"),
                _ => None,
            })
    })
}

fn is_attribute_start(prefix: &str) -> bool {
    let attribute_command = prefix
        .trim_end()
        .strip_suffix("attribute")
        .is_some_and(|before| !before.chars().next_back().is_some_and(is_ident_char));
    prefix.ends_with('@') || attribute_command
}

fn is_forbidden_attribute_name(name: &str) -> bool {
    FORBIDDEN_ATTRIBUTES.contains(&name)
        || FORBIDDEN_ATTRIBUTE_SUFFIXES
            .iter()
            .any(|suffix| name.ends_with(suffix))
}

fn collect_attribute_block<'a>(
    block: &'a str,
    start_line: usize,
    result: &mut Vec<(usize, &'a str)>,
) {
    for (line, row) in (start_line..).zip(block.lines()) {
        for name in split_ident_tokens(row) {
            if is_forbidden_attribute_name(name) {
                result.push((line, name));
            }
        }
    }
}

pub(super) fn forbidden_attributes(source: &str) -> Vec<(usize, &str)> {
    let mut result = Vec::new();
    let mut prev_offset = 0;
    let mut current_line = 1;
    let mut block_end = 0;
    for (offset, _) in source.match_indices('[') {
        current_line += source[prev_offset..offset]
            .bytes()
            .filter(|byte| *byte == b'\n')
            .count();
        prev_offset = offset;
        if offset < block_end || !is_attribute_start(&source[..offset]) {
            continue;
        }
        let block = &source[offset..];
        let end = square_bracket_end(block).unwrap_or(block.len());
        block_end = offset + end;
        collect_attribute_block(&block[..end], current_line, &mut result);
    }
    result
}

fn split_ident_tokens(line: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut start: Option<usize> = None;
    for (idx, ch) in line.char_indices() {
        if is_ident_char(ch) {
            if start.is_none() {
                start = Some(idx);
            }
        } else if let Some(s) = start.take() {
            out.push(&line[s..idx]);
        }
    }
    if let Some(s) = start {
        out.push(&line[s..]);
    }
    out
}
