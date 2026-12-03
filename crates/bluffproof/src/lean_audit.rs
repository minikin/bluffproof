use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

const ALLOWED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

const FORBIDDEN_KEYWORDS: [&str; 21] = [
    "sorry",
    "admit",
    "axiom",
    "partial",
    "unsafe",
    "implemented_by",
    "extern",
    "opaque",
    "native_decide",
    "bv_decide",
    "set_option",
    "run_cmd",
    "run_elab",
    "run_meta",
    "elab",
    "elab_rules",
    "macro",
    "macro_rules",
    "syntax",
    "initialize",
    "builtin_initialize",
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct DiscoveredSpec {
    pub(crate) module_name: String,
    pub(crate) rel_path: String,
    pub(crate) theorems: Vec<String>,
    pub(crate) example_count: usize,
    /// The file starts with `module`, so its theorems are private unless marked `public`.
    pub(crate) module_file: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ParsedTheoremAxioms {
    theorem: String,
    axioms: Vec<String>,
}

pub(crate) fn collect_lean_files(formal_dir: &Path) -> Result<Vec<PathBuf>, String> {
    let mut files = Vec::new();
    collect_lean_recursive(formal_dir, &mut files)?;
    files.sort();
    if files.is_empty() {
        return Err(format!(
            "no .lean files found under {}",
            formal_dir.display()
        ));
    }
    Ok(files)
}

fn collect_lean_recursive(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries =
        fs::read_dir(dir).map_err(|err| format!("failed to read {}: {err}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|err| format!("failed to read dir entry: {err}"))?;
        let path = entry.path();
        if path.file_name() == Some(OsStr::new(".lake")) {
            continue;
        }
        if path.is_dir() {
            collect_lean_recursive(&path, out)?;
        } else if path.extension().is_some_and(|ext| ext == "lean") {
            out.push(path);
        }
    }
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LiteralFrame {
    Plain,
    Raw { hashes: usize },
    Interp { depth: usize },
}

struct StripState<'a> {
    src: &'a str,
    i: usize,
    block_depth: usize,
    frames: Vec<LiteralFrame>,
    unterminated_ident: bool,
    out: String,
}

impl<'a> StripState<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            src,
            i: 0,
            block_depth: 0,
            frames: Vec::new(),
            unterminated_ident: false,
            out: String::with_capacity(src.len()),
        }
    }

    fn rest(&self) -> &'a str {
        &self.src[self.i..]
    }

    fn prev_is_ident(&self) -> bool {
        self.src[..self.i]
            .chars()
            .next_back()
            .is_some_and(|ch| is_ident_char(ch) || ch == '»')
    }

    fn next_char(&self) -> Option<char> {
        self.rest().chars().next()
    }

    fn push_blank_char(&mut self, ch: char) {
        if ch == '\n' {
            self.out.push('\n');
        } else {
            self.out.extend(std::iter::repeat_n(' ', ch.len_utf8()));
        }
    }

    fn step_block_comment(&mut self) -> bool {
        if self.block_depth == 0 {
            return false;
        }
        let rest = self.rest();
        if rest.starts_with("/-") {
            self.block_depth += 1;
            self.out.push_str("  ");
            self.i += 2;
        } else if rest.starts_with("-/") {
            self.block_depth -= 1;
            self.out.push_str("  ");
            self.i += 2;
        } else if let Some(ch) = self.next_char() {
            self.push_blank_char(ch);
            self.i += ch.len_utf8();
        }
        true
    }

    fn in_non_code_literal(&self) -> bool {
        matches!(
            self.frames.last(),
            Some(
                LiteralFrame::Plain | LiteralFrame::Raw { .. } | LiteralFrame::Interp { depth: 0 }
            )
        )
    }

    fn step_non_code_literal(&mut self) -> bool {
        let Some(&frame) = self.frames.last() else {
            return false;
        };
        if let LiteralFrame::Raw { hashes } = frame {
            let rest = self.rest();
            if let Some(after_quote) = rest.strip_prefix('"')
                && after_quote
                    .as_bytes()
                    .get(..hashes)
                    .is_some_and(|s| s.iter().all(|&b| b == b'#'))
            {
                self.frames.pop();
                let close_len = 1 + hashes;
                self.out.extend(std::iter::repeat_n(' ', close_len));
                self.i += close_len;
                return true;
            }
            if let Some(ch) = self.next_char() {
                self.push_blank_char(ch);
                self.i += ch.len_utf8();
                return true;
            }
            return false;
        }
        if !self.in_non_code_literal() {
            return false;
        }
        let Some(ch) = self.next_char() else {
            return false;
        };
        if ch == '\\' {
            self.out.push(' ');
            self.i += 1;
            if let Some(escaped) = self.next_char() {
                self.push_blank_char(escaped);
                self.i += escaped.len_utf8();
            }
        } else if ch == '"' {
            self.frames.pop();
            self.out.push(' ');
            self.i += 1;
        } else if matches!(frame, LiteralFrame::Interp { depth: 0 }) && ch == '{' {
            if let Some(LiteralFrame::Interp { depth }) = self.frames.last_mut() {
                *depth = 1;
            }
            self.out.push(' ');
            self.i += 1;
        } else {
            self.push_blank_char(ch);
            self.i += ch.len_utf8();
        }
        true
    }

    fn step_escaped_ident(&mut self, rest: &str) {
        let open_len = '«'.len_utf8();
        let body = &rest[open_len..];
        if let Some(end) = body.find('»') {
            self.out.push('«');
            for ch in body[..end].chars() {
                if is_ident_char(ch) {
                    self.out.push(ch);
                } else {
                    self.push_blank_char(ch);
                }
            }
            self.out.push('»');
            self.i += open_len + end + '»'.len_utf8();
        } else {
            self.unterminated_ident = true;
            for ch in rest.chars() {
                self.push_blank_char(ch);
            }
            self.i = self.src.len();
        }
    }

    fn step_code(&mut self) {
        let rest = self.rest();
        if rest.starts_with("--") {
            while let Some(ch) = self.next_char() {
                if ch == '\n' {
                    break;
                }
                self.push_blank_char(ch);
                self.i += ch.len_utf8();
            }
            return;
        }
        if rest.starts_with("/-") {
            self.block_depth = 1;
            self.out.push_str("  ");
            self.i += 2;
            return;
        }
        if rest.starts_with('«') {
            self.step_escaped_ident(rest);
            return;
        }
        if !self.prev_is_ident()
            && let Some(hashes) = match_raw_string_open(rest)
        {
            let open_len = 2 + hashes;
            self.frames.push(LiteralFrame::Raw { hashes });
            self.out.extend(std::iter::repeat_n(' ', open_len));
            self.i += open_len;
            return;
        }
        if rest.starts_with("s!\"") {
            self.frames.push(LiteralFrame::Interp { depth: 0 });
            self.out.push_str("   ");
            self.i += 3;
            return;
        }
        if rest.starts_with('"') {
            self.frames.push(LiteralFrame::Plain);
            self.out.push(' ');
            self.i += 1;
            return;
        }
        if let Some(char_len) = match_char_literal(rest) {
            self.out.extend(std::iter::repeat_n(' ', char_len.0));
            self.i += char_len.0;
            return;
        }
        let Some(ch) = self.next_char() else {
            return;
        };
        if let Some(LiteralFrame::Interp { depth }) = self.frames.last_mut()
            && *depth > 0
        {
            if ch == '{' {
                *depth += 1;
                self.out.push('{');
                self.i += 1;
                return;
            }
            if ch == '}' {
                *depth -= 1;
                self.out.push('}');
                self.i += 1;
                return;
            }
        }
        self.out.push(ch);
        self.i += ch.len_utf8();
    }
}

fn match_raw_string_open(rest: &str) -> Option<usize> {
    let after_r = rest.strip_prefix('r')?;
    let hashes = after_r.bytes().take_while(|&b| b == b'#').count();
    after_r[hashes..].starts_with('"').then_some(hashes)
}

// Preserve code inside `s!"...{...}..."` interpolations because arbitrary Lean expressions run there.
pub(crate) fn strip_lean_comments_and_literals(src: &str) -> Result<String, String> {
    strip_lean(src, false, |_, _| {})
}

pub(crate) fn strip_lean_comments(src: &str) -> Result<String, String> {
    strip_lean(src, true, |_, _| {})
}

fn strip_lean<'a>(
    src: &'a str,
    preserve_literals: bool,
    mut rule_annotation: impl FnMut(usize, &'a str),
) -> Result<String, String> {
    let mut state = StripState::new(src);
    while state.i < src.len() {
        if state.step_block_comment() {
            continue;
        }
        let start = state.i;
        if state.step_non_code_literal() {
            if preserve_literals {
                state.out.replace_range(start.., &src[start..state.i]);
            }
            continue;
        }
        let comment = state.rest().starts_with("--") || state.rest().starts_with("/-");
        if state.frames.is_empty()
            && state.rest().starts_with("-- Rule ")
            && src[..state.i]
                .rsplit('\n')
                .next()
                .is_some_and(|line| line.trim().is_empty())
            && let Some((line, _)) = state.rest().split_once('\n')
        {
            rule_annotation(state.i + line.len() + 1, line.trim_end());
        }
        let escaped_ident = state.rest().starts_with('«');
        state.step_code();
        if preserve_literals && !comment && !escaped_ident {
            state.out.replace_range(start.., &src[start..state.i]);
        }
    }
    debug_assert_eq!(state.out.len(), state.src.len());
    if state.unterminated_ident {
        return Err(String::from("unterminated Lean escaped identifier"));
    }
    if state.block_depth > 0 {
        return Err(String::from("unterminated Lean block comment"));
    }
    if !state.frames.is_empty() {
        return Err(String::from("unterminated Lean string literal"));
    }
    Ok(state.out)
}

fn match_char_literal(rest: &str) -> Option<(usize, usize)> {
    let mut chars = rest.char_indices();
    if chars.next()?.1 != '\'' {
        return None;
    }
    let (_, first) = chars.next()?;
    if first == '\\' {
        let mut count = 2_usize;
        for (idx, ch) in chars {
            if ch == '\n' || count > 10 {
                return None;
            }
            count += 1;
            if ch == '\'' {
                return Some((idx + 1, count));
            }
        }
        None
    } else if first != '\'' && first != '\n' {
        let (close_idx, close) = chars.next()?;
        if close == '\'' {
            Some((close_idx + 1, 3))
        } else {
            None
        }
    } else {
        None
    }
}

// Main.lean uses one unbounded stdio read loop; no spec module may use `partial`.
fn is_authorized_main_loop(tokens: &[&str]) -> bool {
    let valid_prefix = tokens.starts_with(&["private", "partial", "def", "loop"])
        || tokens.starts_with(&["partial", "def", "loop"]);
    valid_prefix && tokens.iter().filter(|&&tok| tok == "partial").count() == 1
}

pub(crate) fn scan_forbidden_tokens(formal_dir: &Path) -> Result<(), String> {
    let files = collect_lean_files(formal_dir)?;
    let main_path = formal_dir.join("Main.lean");
    let mut violations = Vec::new();

    for path in files {
        let content = fs::read_to_string(&path)
            .map_err(|err| format!("failed to read {}: {err}", path.display()))?;
        let stripped = strip_lean_comments_and_literals(&content)
            .map_err(|err| format!("{}: {err}", path.display()))?;
        let is_main = path == main_path;

        for (idx, line) in stripped.lines().enumerate() {
            let line_no = idx + 1;
            let tokens: Vec<&str> = split_ident_tokens(line);
            for &kw in &FORBIDDEN_KEYWORDS {
                if tokens.contains(&kw) {
                    if kw == "partial" && is_main && is_authorized_main_loop(&tokens) {
                        continue;
                    }
                    violations.push(format!("{}:{line_no}: forbidden '{kw}'", path.display()));
                }
            }
            if line.contains("+native") {
                violations.push(format!("{}:{line_no}: forbidden '+native'", path.display()));
            }
            if line.contains("#eval") {
                violations.push(format!("{}:{line_no}: forbidden '#eval'", path.display()));
            }
        }
        for (line_no, name) in forbidden_attributes(&stripped) {
            violations.push(format!(
                "{}:{line_no}: forbidden '{name}' attribute",
                path.display()
            ));
        }
    }

    if violations.is_empty() {
        Ok(())
    } else {
        Err(violations.join("\n"))
    }
}

pub(crate) fn square_bracket_end(source: &str) -> Option<usize> {
    let source = source.strip_prefix('[')?;
    let mut depth = 1;
    for (offset, byte) in source.bytes().enumerate() {
        match byte {
            b'[' => depth += 1,
            b']' => {
                depth -= 1;
                if depth == 0 {
                    return Some(offset + 2);
                }
            }
            _ => {}
        }
    }
    None
}

fn forbidden_attributes(source: &str) -> Vec<(usize, &str)> {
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
        if offset < block_end {
            continue;
        }
        let prefix = &source[..offset];
        let attribute_command = prefix
            .trim_end()
            .strip_suffix("attribute")
            .is_some_and(|before| !before.chars().next_back().is_some_and(is_ident_char));
        if !(prefix.ends_with('@') || attribute_command) {
            continue;
        }
        let block = &source[offset..];
        let end = square_bracket_end(block).unwrap_or(block.len());
        block_end = offset + end;
        for (line, row) in (current_line..).zip(block[..end].lines()) {
            for name in split_ident_tokens(row) {
                if matches!(name, "init" | "builtin_init" | "export" | "csimp") {
                    result.push((line, name));
                }
            }
        }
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

fn is_lean_letter_like(ch: char) -> bool {
    let u = ch as u32;
    ((0x03b1..=0x03c9).contains(&u) && u != 0x03bb)
        || ((0x0391..=0x03a9).contains(&u) && u != 0x03a0 && u != 0x03a3)
        || (0x03ca..=0x03fb).contains(&u)
        || (0x1f00..=0x1ffe).contains(&u)
        || (0x2100..=0x214f).contains(&u)
        || (0x1d49c..=0x1d59f).contains(&u)
        || ((0x00c0..=0x00ff).contains(&u) && u != 0x00d7 && u != 0x00f7)
        || (0x0100..=0x017f).contains(&u)
}

fn is_lean_subscript_alnum(ch: char) -> bool {
    let u = ch as u32;
    (0x2080..=0x2089).contains(&u)
        || (0x2090..=0x209c).contains(&u)
        || (0x1d62..=0x1d6a).contains(&u)
        || u == 0x2c7c
}

pub(crate) fn is_lean_id_first(ch: char) -> bool {
    ch.is_ascii_alphabetic() || ch == '_' || is_lean_letter_like(ch)
}

pub(crate) fn is_lean_id_rest(ch: char) -> bool {
    ch.is_ascii_alphanumeric()
        || matches!(ch, '_' | '\'' | '!' | '?')
        || is_lean_letter_like(ch)
        || is_lean_subscript_alnum(ch)
}

fn is_ident_char(ch: char) -> bool {
    is_lean_id_rest(ch)
}

pub(crate) fn is_lean_module_ident(name: &str) -> bool {
    let mut chars = name.chars();
    chars.next().is_some_and(is_lean_id_first) && chars.all(is_lean_id_rest)
}

pub(crate) fn format_spec_module_name(stem: &str) -> String {
    let formatted: Vec<String> = stem.split('/').map(canonical_lean_ident_segment).collect();
    format!("Specs.{}", formatted.join("."))
}

pub(crate) fn restore_escaped_idents(raw: &str, stripped: &str) -> String {
    debug_assert_eq!(raw.len(), stripped.len());
    let mut restored = stripped.to_owned();
    let mut i = 0;
    while i < stripped.len() {
        let rest = &stripped[i..];
        let Some(rel_start) = rest.find('«') else {
            break;
        };
        let start = i + rel_start;
        let after_open = start + '«'.len_utf8();
        let Some(rel_end) = stripped[after_open..].find('»') else {
            break;
        };
        let end = after_open + rel_end + '»'.len_utf8();
        restored.replace_range(start..end, &raw[start..end]);
        i = end;
    }
    restored
}

pub(crate) fn split_lean_dots(raw: &str) -> Option<Vec<&str>> {
    let mut parts = Vec::new();
    let mut i = 0;
    let mut seg_start = 0;
    while i < raw.len() {
        let ch = raw[i..].chars().next()?;
        if ch == '«' {
            let after = i + '«'.len_utf8();
            let close = raw[after..].find('»')?;
            i = after + close + '»'.len_utf8();
        } else if ch == '.' {
            parts.push(&raw[seg_start..i]);
            i += 1;
            seg_start = i;
        } else {
            i += ch.len_utf8();
        }
    }
    parts.push(&raw[seg_start..]);
    Some(parts)
}

pub(crate) fn lean_code_tokens_with_offsets<'a>(
    source: &'a str,
    stripped_code: &'a str,
) -> Vec<(usize, usize, &'a str)> {
    let mut tokens = Vec::new();
    let mut i = 0;
    while i < stripped_code.len() {
        let Some(ch) = stripped_code[i..].chars().next() else {
            break;
        };
        if ch.is_whitespace() {
            i += ch.len_utf8();
            continue;
        }
        let start = i;
        while i < stripped_code.len() {
            let tail = &stripped_code[i..];
            let Some(c) = tail.chars().next() else {
                break;
            };
            if c.is_whitespace() {
                break;
            }
            if c == '«'
                && let Some(end) = tail['«'.len_utf8()..].find('»')
            {
                i += '«'.len_utf8() + end + '»'.len_utf8();
            } else {
                i += c.len_utf8();
            }
        }
        tokens.push((start, i, &source[start..i]));
    }
    tokens
}

/// Spec files with their stems, and each spec stem's paired `<Stem>Check` file.
type PairedSpecFiles = (Vec<(String, PathBuf)>, BTreeMap<String, PathBuf>);

fn pair_spec_files(formal_dir: &Path, specs_root: &Path) -> Result<PairedSpecFiles, String> {
    let mut stem_to_path: BTreeMap<String, PathBuf> = BTreeMap::new();
    for path in collect_lean_files(formal_dir)? {
        let Ok(rel_under_specs) = path.strip_prefix(specs_root) else {
            continue;
        };
        let rel_str = rel_under_specs.to_string_lossy().replace('\\', "/");
        if let Some(stem) = rel_str.strip_suffix(".lean")
            && stem != "OracleWire"
        {
            stem_to_path.insert(stem.to_owned(), path);
        }
    }
    let mut check_files = BTreeMap::new();
    let mut spec_files = Vec::new();
    for (stem, path) in &stem_to_path {
        if let Some(base_stem) = stem.strip_suffix("Check")
            && stem_to_path.contains_key(base_stem)
        {
            check_files.insert(base_stem.to_owned(), path.clone());
        } else {
            spec_files.push((stem.clone(), path.clone()));
        }
    }
    Ok((spec_files, check_files))
}

/// Specs and their paired checks under `specs_root`, the `Specs` directory of the source root
/// Lake builds them from. `rel_path` is relative to that source root, as in `Specs/X.lean`.
pub(crate) fn discover_specs(
    formal_dir: &Path,
    specs_root: &Path,
    filter: Option<&str>,
) -> Result<Vec<DiscoveredSpec>, String> {
    if !specs_root.is_dir() {
        return Err(format!(
            "Lean spec directory not found: {}",
            specs_root.display()
        ));
    }
    let source_root = specs_root.parent().unwrap_or(formal_dir);
    let (spec_files, check_files) = pair_spec_files(formal_dir, specs_root)?;

    let mut discovered = Vec::new();
    let mut check_gaps = Vec::new();

    for (stem, path) in spec_files {
        let module_name = format_spec_module_name(&stem);
        if let Some(pat) = filter
            && !module_name.to_lowercase().contains(&pat.to_lowercase())
            && !stem.to_lowercase().contains(&pat.to_lowercase())
        {
            continue;
        }

        let content = fs::read_to_string(&path)
            .map_err(|err| format!("failed to read {}: {err}", path.display()))?;
        let stripped = strip_lean_comments_and_literals(&content)
            .map_err(|err| format!("{}: {err}", path.display()))?;
        let decl_code = restore_escaped_idents(&content, &stripped);
        let (theorems, example_count) = extract_theorems_and_examples(&decl_code);

        let Some(check_path) = check_files.get(&stem) else {
            check_gaps.push(format!(
                "{}: missing paired check module formal/Specs/{stem}Check.lean",
                path.display()
            ));
            continue;
        };

        let check_src = fs::read_to_string(check_path)
            .map_err(|err| format!("failed to read {}: {err}", check_path.display()))?;
        let check_stripped = strip_lean_comments_and_literals(&check_src)
            .map_err(|err| format!("{}: {err}", check_path.display()))?;
        let check_code = restore_escaped_idents(&check_src, &check_stripped);
        let printed = extract_print_axioms_targets(&check_code);
        for thm in &theorems {
            if !printed.contains(thm) {
                check_gaps.push(format!(
                    "{}: missing `#print axioms {thm}`",
                    check_path.display()
                ));
            }
        }
        let rel_path = path
            .strip_prefix(source_root)
            .unwrap_or(&path)
            .to_string_lossy()
            .replace('\\', "/");

        discovered.push(DiscoveredSpec {
            module_name,
            rel_path,
            theorems,
            example_count,
            module_file: decl_code.split_whitespace().next() == Some("module"),
        });
    }

    if !check_gaps.is_empty() {
        return Err(check_gaps.join("\n"));
    }
    if discovered.is_empty() {
        return Err(String::from(
            "no matching spec modules discovered under formal/Specs",
        ));
    }

    Ok(discovered)
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Scope {
    Namespace(Vec<String>),
    Section,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DeclExpect {
    Ready,
    Modifiers { hidden: bool, attr_depth: usize },
    NamespaceName,
    TheoremName { hidden: bool, head_line: usize },
}

#[must_use]
pub(crate) fn extract_theorems_and_examples(stripped: &str) -> (Vec<String>, usize) {
    let (theorems, examples) = scan_declarations(stripped);
    (
        theorems.into_iter().map(|decl| decl.name).collect(),
        examples,
    )
}

struct TheoremDecl {
    name: String,
    head_line: usize,
    name_offset: usize,
}

pub(crate) fn parse_lean_ident_segment(segment: &str) -> Option<&str> {
    if let Some(inner) = segment.strip_prefix('«').and_then(|s| s.strip_suffix('»')) {
        (!inner.is_empty() && !inner.contains(['«', '»', '\n', '\r', '\0'])).then_some(inner)
    } else {
        is_lean_module_ident(segment).then_some(segment)
    }
}

// Lean 4.36.0 parser token table entries that are rejected when written unquoted in syntax positions.
const LEAN_KEYWORD_TOKENS: [&str; 227] = [
    "!",
    "?",
    "Prop",
    "Sort",
    "StateRefT",
    "Type",
    "_",
    "abbrev",
    "add_decl_doc",
    "assert!",
    "assert_not_exists",
    "assert_not_imported",
    "at",
    "attribute",
    "axiom",
    "bif",
    "binder_predicate",
    "break",
    "builtin_cbv_simproc",
    "builtin_cbv_simproc_decl",
    "builtin_dsimproc",
    "builtin_dsimproc_decl",
    "builtin_grind_propagator",
    "builtin_initialize",
    "builtin_simproc",
    "builtin_simproc_decl",
    "by",
    "by?",
    "by_elab",
    "calc",
    "catch",
    "cbv_eval",
    "cbv_simproc",
    "cbv_simproc_decl",
    "class",
    "coinductive",
    "coinductive_fixpoint",
    "continue",
    "dbg_trace",
    "debug_assert!",
    "declare_bitwise_int_theorems",
    "declare_bitwise_uint_theorems",
    "declare_command_config_elab",
    "declare_command_config_elab_legacy",
    "declare_config_elab",
    "declare_config_elab_legacy",
    "declare_core_config_elab",
    "declare_decidable_int_quantifiers",
    "declare_decidable_uint_quantifiers",
    "declare_eval_bin",
    "declare_eval_bin_bitwise",
    "declare_eval_bin_bool_pred",
    "declare_int_theorems",
    "declare_simp_like_tactic",
    "declare_sint_simprocs",
    "declare_syntax_cat",
    "declare_term_config_elab",
    "declare_uint_simprocs",
    "declare_uint_theorems",
    "decreasing_by",
    "def",
    "def_eval_config_item",
    "deprecated_module",
    "deprecated_syntax",
    "deriving",
    "do",
    "docs_to_verso",
    "dsimproc",
    "dsimproc_decl",
    "elab",
    "elab_rules",
    "elab_stx_quot",
    "else",
    "end",
    "eval_prec",
    "eval_prio",
    "example",
    "exists",
    "export",
    "extends",
    "f!",
    "finally",
    "for",
    "forall",
    "from",
    "fun",
    "generalizing",
    "grind_annotated",
    "grind_pattern",
    "grind_propagator",
    "have",
    "haveI",
    "hiding",
    "idbg",
    "if",
    "import",
    "in",
    "include",
    "include_str",
    "inductive",
    "inductive_fixpoint",
    "inferInstanceAs",
    "infix",
    "infixl",
    "infixr",
    "init_grind_norm",
    "init_quot",
    "initialize",
    "instance",
    "leading_parser",
    "let",
    "letI",
    "let_delayed",
    "let_expr",
    "let_fun",
    "let_tmp",
    "local",
    "logNamedError",
    "logNamedErrorAt",
    "logNamedWarning",
    "logNamedWarningAt",
    "m!",
    "macro",
    "macro_rules",
    "match",
    "match_expr",
    "matches",
    "max_prec",
    "meta",
    "mod_cast",
    "monotonicity_by",
    "mut",
    "mutual",
    "namespace",
    "nat_lit",
    "no_index",
    "nofun",
    "nomatch",
    "noncomputable",
    "nonrec",
    "norm_cast_add_elim",
    "notation",
    "omit",
    "opaque",
    "open",
    "panic!",
    "partial",
    "partial_fixpoint",
    "postfix",
    "prefix",
    "println!",
    "private",
    "protected",
    "public",
    "recall",
    "recall?",
    "recommended_spelling",
    "register_builtin_option",
    "register_error_explanation",
    "register_grind_attr",
    "register_label_attr",
    "register_linter_set",
    "register_option",
    "register_parser_alias",
    "register_simp_attr",
    "register_sym_dsimp",
    "register_sym_simp",
    "register_sym_simp_attr",
    "register_tactic_tag",
    "register_try?_tactic",
    "renaming",
    "repeat",
    "reportDbgIssue!",
    "reportEMatchIssue!",
    "reportIssue!",
    "reprove",
    "return",
    "run_cmd",
    "run_elab",
    "run_meta",
    "s!",
    "scoped",
    "seal",
    "section",
    "set_library_suggestions",
    "set_option",
    "show",
    "show_panel_widgets",
    "show_term",
    "show_term_elab",
    "simproc",
    "simproc_decl",
    "sorry",
    "structure",
    "suffices",
    "syntax",
    "tactic_alt",
    "tactic_extension",
    "tactic_name",
    "tactic_tag",
    "termination_by",
    "termination_by?",
    "test_extern",
    "then",
    "theorem",
    "throwError",
    "throwErrorAt",
    "throwNamedError",
    "throwNamedErrorAt",
    "trailing_parser",
    "try",
    "unif_hint",
    "universe",
    "unless",
    "unlock_limits",
    "unreachable!",
    "unsafe",
    "unseal",
    "until",
    "using",
    "using!",
    "variable",
    "where",
    "while",
    "with",
    "with_weak_namespace",
    "without_expected_type",
];

pub(crate) fn is_lean_keyword(name: &str) -> bool {
    LEAN_KEYWORD_TOKENS.binary_search(&name).is_ok()
}

pub(crate) fn canonical_lean_ident_segment(decoded: &str) -> String {
    if is_lean_module_ident(decoded) && !is_lean_keyword(decoded) {
        decoded.to_owned()
    } else {
        format!("«{decoded}»")
    }
}

pub(crate) fn canonical_lean_name(raw: &str) -> Option<String> {
    let parts = split_lean_dots(raw)?;
    let mut out = Vec::with_capacity(parts.len());
    for seg in parts {
        out.push(canonical_lean_ident_segment(parse_lean_ident_segment(seg)?));
    }
    (!out.is_empty()).then(|| out.join("."))
}

pub(crate) fn strip_lean_decl_suffix(token: &str) -> &str {
    let mut i = 0;
    while i < token.len() {
        let rest = &token[i..];
        let Some(ch) = rest.chars().next() else {
            break;
        };
        if ch == '«'
            && let Some(end) = rest['«'.len_utf8()..].find('»')
        {
            i += '«'.len_utf8() + end + '»'.len_utf8();
            continue;
        }
        if rest.starts_with(".{") || matches!(ch, ':' | '(' | '{' | '[') {
            return &token[..i];
        }
        i += ch.len_utf8();
    }
    token
}

fn scan_declarations(stripped: &str) -> (Vec<TheoremDecl>, usize) {
    let mut scopes = Vec::new();
    let mut state = DeclExpect::Ready;
    let mut theorems = Vec::new();
    let mut example_count = 0;
    let mut line_start = 0;
    let mut prev_end = 0;
    // Tokenize the whole source so an escaped `«...»` name may span lines.
    for (tok_start, tok_end, raw_word) in lean_code_tokens_with_offsets(stripped, stripped) {
        let gap = &stripped[prev_end..tok_start];
        let first_on_line = prev_end == 0 || gap.contains('\n');
        if let Some(newline) = gap.rfind('\n') {
            line_start = prev_end + newline + 1;
        }
        state = step_decl_token(
            raw_word,
            usize::from(!first_on_line),
            (line_start, tok_start),
            state,
            &mut scopes,
            &mut theorems,
            &mut example_count,
        );
        if let Some(newline) = raw_word.rfind('\n') {
            line_start = tok_start + newline + 1;
        }
        prev_end = tok_end;
    }
    (theorems, example_count)
}

fn step_decl_token(
    raw_word: &str,
    word_idx: usize,
    (line_offset, word_offset): (usize, usize),
    state: DeclExpect,
    scopes: &mut Vec<Scope>,
    theorems: &mut Vec<TheoremDecl>,
    example_count: &mut usize,
) -> DeclExpect {
    match state {
        DeclExpect::NamespaceName => {
            let parts: Vec<String> = split_lean_dots(raw_word)
                .unwrap_or_default()
                .into_iter()
                .filter_map(parse_lean_ident_segment)
                .map(canonical_lean_ident_segment)
                .collect();
            if !parts.is_empty() {
                scopes.push(Scope::Namespace(parts));
            }
            DeclExpect::Ready
        }
        DeclExpect::TheoremName { hidden, head_line } => {
            let clean = strip_lean_decl_suffix(raw_word);
            if !hidden && !clean.is_empty() {
                let qualified = qualify_name(scopes, clean);
                theorems.push(TheoremDecl {
                    name: canonical_lean_name(&qualified).unwrap_or(qualified),
                    head_line,
                    name_offset: word_offset,
                });
            }
            DeclExpect::Ready
        }
        DeclExpect::Modifiers {
            hidden,
            mut attr_depth,
        } => {
            if attr_depth > 0 {
                attr_depth = update_bracket_depth(attr_depth, raw_word);
                return DeclExpect::Modifiers { hidden, attr_depth };
            }
            handle_decl_keyword(raw_word, hidden, line_offset, scopes, example_count)
        }
        DeclExpect::Ready => {
            if word_idx != 0 {
                return DeclExpect::Ready;
            }
            handle_decl_keyword(raw_word, false, line_offset, scopes, example_count)
        }
    }
}

fn handle_decl_keyword(
    word: &str,
    hidden: bool,
    head_line: usize,
    scopes: &mut Vec<Scope>,
    example_count: &mut usize,
) -> DeclExpect {
    if word.starts_with("@[") {
        let depth = update_bracket_depth(0, word);
        return DeclExpect::Modifiers {
            hidden,
            attr_depth: depth,
        };
    }
    match word {
        "private" | "local" | "scoped" => DeclExpect::Modifiers {
            hidden: true,
            attr_depth: 0,
        },
        "protected" | "noncomputable" | "public" => DeclExpect::Modifiers {
            hidden,
            attr_depth: 0,
        },
        "theorem" => DeclExpect::TheoremName { hidden, head_line },
        "namespace" => DeclExpect::NamespaceName,
        "section" | "mutual" => {
            scopes.push(Scope::Section);
            DeclExpect::Ready
        }
        "end" => {
            scopes.pop();
            DeclExpect::Ready
        }
        _ if word == "example" || word.starts_with("example:") => {
            *example_count += 1;
            DeclExpect::Ready
        }
        _ => DeclExpect::Ready,
    }
}

fn update_bracket_depth(mut depth: usize, token: &str) -> usize {
    for ch in token.chars() {
        if ch == '[' {
            depth += 1;
        } else if ch == ']' {
            depth = depth.saturating_sub(1);
        }
    }
    depth
}

fn qualify_name(scopes: &[Scope], leaf: &str) -> String {
    // `theorem _root_.x` inside a namespace declares `x`, not `<namespace>._root_.x`.
    if let Some(rooted) = leaf.strip_prefix("_root_.") {
        return rooted.to_owned();
    }
    let prefix: Vec<&str> = scopes
        .iter()
        .filter_map(|scope| match scope {
            Scope::Namespace(parts) => Some(parts),
            Scope::Section => None,
        })
        .flat_map(|parts| parts.iter().map(String::as_str))
        .collect();
    if prefix.is_empty() {
        leaf.to_owned()
    } else {
        format!("{}.{}", prefix.join("."), leaf)
    }
}

fn extract_print_axioms_targets(stripped: &str) -> BTreeSet<String> {
    let mut targets = BTreeSet::new();
    let tokens = lean_code_tokens_with_offsets(stripped, stripped);
    let mut idx = 0;
    while idx + 2 < tokens.len() {
        if tokens[idx].2 == "#print" && tokens[idx + 1].2 == "axioms" {
            let raw = tokens[idx + 2].2;
            let target = canonical_lean_name(raw).unwrap_or_else(|| raw.to_owned());
            targets.insert(target);
            idx += 3;
            continue;
        }
        idx += 1;
    }
    targets
}

// Cross-check compiled `.olean` headers because macros can elaborate attributes or theorems hidden from syntactic scanning.
#[must_use]
pub(crate) fn build_combined_axiom_check_script(
    specs: &[DiscoveredSpec],
    bdd_modules: &BTreeMap<String, (usize, usize)>,
) -> String {
    let mut out = String::from("import Lean\n");
    for spec in specs {
        out.push_str("import ");
        out.push_str(&spec.module_name);
        out.push('\n');
    }
    if !bdd_modules.is_empty() {
        out.push('\n');
        out.push_str(include_str!("lean_audit/bdd.lean"));
    }
    out.push_str(include_str!("lean_audit/forbidden.lean"));
    out.push_str("\n#eval show Lean.Meta.MetaM Unit from do\n");
    out.push_str("  let env ← Lean.getEnv\n");
    out.push_str("  auditForbiddenModules env\n");
    for spec in specs {
        let wire_range = bdd_modules.get(&spec.module_name);
        if let Some((start, end)) = wire_range {
            let _ = writeln!(out, "  auditBddWire `{} {start} {end}", spec.module_name);
        }
        out.push_str("  if let some modIdx := env.getModuleIdx? `");
        out.push_str(&spec.module_name);
        out.push_str(" then\n");
        out.push_str("    for name in env.header.moduleData[modIdx.toNat]!.constNames do\n");
        out.push_str("      if !Lean.isPrivateName name && !name.isInternalDetail then\n");
        let bdd = wire_range.is_some();
        let info = if bdd { "info" } else { "_" };
        let _ = writeln!(
            out,
            "        if let some (.thmInfo {info}) := env.find? name then"
        );
        out.push_str("          let isAuto := match env.find? name.getPrefix with\n");
        out.push_str("            | some (.inductInfo _) | some (.ctorInfo _) => true\n");
        out.push_str("            | _ => let leaf := name.getString!; leaf.startsWith \"eq_\" || leaf.startsWith \"_\"\n");
        out.push_str("          if !isAuto then\n");
        out.push_str(
            "            IO.println s!\"ELAB_THM:{(Lean.Json.str (toString name)).compress}\"\n",
        );
        if bdd {
            let _ = writeln!(
                out,
                "            auditBddTheorem `{} name info.type",
                spec.module_name
            );
        }
    }
    out.push('\n');
    for spec in specs {
        for thm in &spec.theorems {
            if spec.module_file {
                push_private_aware_axioms(&mut out, &spec.module_name, thm);
            } else {
                out.push_str("#print axioms ");
                out.push_str(thm);
                out.push('\n');
            }
        }
    }
    out
}

/// In a `module` file a theorem without `public` gets a private name that a plain import cannot
/// resolve, so `#print axioms` would fail. This prints the same line from the private name.
fn push_private_aware_axioms(out: &mut String, module: &str, theorem: &str) {
    let _ = writeln!(
        out,
        "#eval show Lean.CoreM Unit from do
  let target := `{theorem}
  let env ← Lean.getEnv
  let name := if env.contains target then target else Lean.Name.mkNum (`_private ++ `{module}) 0 ++ target
  unless env.contains name do throwError m!\"unknown theorem {{target}}\"
  let axs ← Lean.collectAxioms name
  if axs.isEmpty then
    IO.println s!\"'{{target}}' does not depend on any axioms\"
  else
    IO.println s!\"'{{target}}' depends on axioms: {{axs.toList}}\""
    );
}

pub(crate) fn verify_axiom_output(
    expected_theorems: &[String],
    output: &str,
) -> Result<BTreeMap<String, Vec<String>>, String> {
    let expected_set: BTreeSet<&str> = expected_theorems.iter().map(String::as_str).collect();
    for line in output.lines() {
        let trimmed_line = line.trim();
        for (prefix, label) in [
            (
                "FORBIDDEN_ATTR:",
                "forbidden runtime initializer, export, @[implemented_by], or @[extern] attribute",
            ),
            ("FORBIDDEN_AXIOM:", "forbidden elaborated axiom"),
            (
                "FORBIDDEN_OPAQUE:",
                "forbidden elaborated opaque declaration",
            ),
            (
                "FORBIDDEN_UNSAFE:",
                "forbidden elaborated unsafe declaration",
            ),
        ] {
            if let Some(decl_name) = trimmed_line.strip_prefix(prefix) {
                return Err(format!("{label} on '{}'", decl_name.trim()));
            }
        }
        if trimmed_line.starts_with("VACUOUS_THM:") || trimmed_line.starts_with("INVALID_WIRE:") {
            return Err(trimmed_line.into());
        }
        if let Some(thm_name) = trimmed_line.strip_prefix("ELAB_THM:") {
            // The script prints each name as a JSON string so an escaped name with a newline stays on one line.
            let trimmed = thm_name.trim();
            let decoded =
                serde_json::from_str::<String>(trimmed).unwrap_or_else(|_| trimmed.to_owned());
            let canonical = canonical_lean_name(&decoded).unwrap_or_else(|| decoded.clone());
            if !expected_set.contains(canonical.as_str()) {
                return Err(format!(
                    "elaborated public theorem '{decoded}' is missing from audited Check coverage"
                ));
            }
        }
    }

    let parsed = parse_axiom_lines(output);
    let allowed: BTreeSet<&str> = ALLOWED_AXIOMS.into_iter().collect();
    let mut by_theorem = BTreeMap::new();

    for entry in parsed {
        for ax in &entry.axioms {
            if !allowed.contains(ax.as_str()) {
                return Err(format!(
                    "theorem '{}' uses disallowed axiom '{ax}'",
                    entry.theorem
                ));
            }
        }
        let canonical =
            canonical_lean_name(&entry.theorem).unwrap_or_else(|| entry.theorem.clone());
        by_theorem.insert(canonical, entry.axioms);
    }

    let mut missing = Vec::new();
    for thm in expected_theorems {
        if !by_theorem.contains_key(thm) {
            missing.push(thm.clone());
        }
    }
    if !missing.is_empty() {
        return Err(format!(
            "missing #print axioms output for theorem(s): {}",
            missing.join(", ")
        ));
    }

    Ok(by_theorem)
}

fn parse_axiom_lines(output: &str) -> Vec<ParsedTheoremAxioms> {
    let mut results = Vec::new();
    let mut remaining = output;

    while let Some(quote_start) = remaining.find('\'') {
        let after_start = &remaining[quote_start + 1..];
        let Some((thm, after_thm)) = split_quoted_theorem_header(after_start) else {
            remaining = after_start;
            continue;
        };

        if let Some(after_prefix) = after_thm.strip_prefix(" does not depend on any axioms") {
            results.push(ParsedTheoremAxioms {
                theorem: thm.to_owned(),
                axioms: Vec::new(),
            });
            remaining = after_prefix;
        } else if let Some(after_prefix) = after_thm.strip_prefix(" depends on axioms:") {
            let trimmed = after_prefix.trim_start();
            if let Some(after_open) = trimmed.strip_prefix('[')
                && let Some(close_idx) = after_open.find(']')
            {
                let inside = &after_open[..close_idx];
                let axioms = inside
                    .split(',')
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                    .map(str::to_owned)
                    .collect();
                results.push(ParsedTheoremAxioms {
                    theorem: thm.to_owned(),
                    axioms,
                });
                remaining = &after_open[close_idx + 1..];
            } else {
                remaining = after_thm;
            }
        } else {
            remaining = after_thm;
        }
    }

    results
}

fn split_quoted_theorem_header(after_first_quote: &str) -> Option<(&str, &str)> {
    let mut in_guillemet = false;
    for (idx, ch) in after_first_quote.char_indices() {
        match ch {
            '\n' if !in_guillemet => return None,
            '«' => in_guillemet = true,
            '»' => in_guillemet = false,
            '\'' if !in_guillemet => {
                let rest = &after_first_quote[idx + 1..];
                if rest.starts_with(" depends on axioms:")
                    || rest
                        .strip_prefix(" does not depend on any axioms")
                        .is_some_and(|tail| matches!(tail.chars().next(), None | Some('\n' | '\r')))
                {
                    return Some((&after_first_quote[..idx], rest));
                }
            }
            _ => {}
        }
    }
    None
}

pub(crate) fn bdd_rules(rules: &[String]) -> impl Iterator<Item = (usize, &str, String)> {
    let fallback = rules.is_empty().then_some("Spec invariant");
    rules
        .iter()
        .map(String::as_str)
        .chain(fallback)
        .enumerate()
        .map(|(index, title)| {
            let slug = crate::gherkin::slugify(title, '_');
            let slug = if slug.is_empty() { "invariant" } else { &slug };
            (index + 1, title, format!("rule_{}_{slug}", index + 1))
        })
}

fn strip_bdd(source: &str) -> Result<(String, BTreeMap<usize, &str>), String> {
    let mut annotations = BTreeMap::new();
    let stripped = strip_lean(source, false, |next_line, annotation| {
        annotations.insert(next_line, annotation);
    })?;
    Ok((stripped, annotations))
}

pub(crate) fn bdd_theorem_rules(
    source: &str,
    module: &str,
    rules: &[String],
) -> Result<BTreeSet<usize>, String> {
    let (stripped, annotations) = strip_bdd(source)?;
    let decl_code = restore_escaped_idents(source, &stripped);
    let (theorems, _) = scan_declarations(&decl_code);
    Ok(matched_rules(&annotations, module, rules, &theorems))
}

fn matched_rules(
    annotations: &BTreeMap<usize, &str>,
    module: &str,
    rules: &[String],
    theorems: &[TheoremDecl],
) -> BTreeSet<usize> {
    let prefix = format!("Specs.{module}.");
    let mut candidates = BTreeMap::<usize, BTreeSet<&str>>::new();
    for (index, title, name) in bdd_rules(rules) {
        let expected = format!("{prefix}{name}");
        let annotation = format!("-- Rule {index}: {title}");
        let matches = theorems
            .iter()
            .filter_map(|decl| {
                let previous = annotations.get(&decl.head_line).copied();
                (decl.name.starts_with(&prefix)
                    && (decl.name == expected || previous == Some(annotation.as_str())))
                .then_some(decl.name.as_str())
            })
            .collect();
        candidates.insert(index, matches);
    }
    let mut assigned = BTreeMap::new();
    for index in candidates.keys().copied() {
        assign_rule(index, &candidates, &mut assigned, &mut BTreeSet::new());
    }
    assigned.into_values().collect()
}

fn assign_rule<'a>(
    index: usize,
    candidates: &BTreeMap<usize, BTreeSet<&'a str>>,
    assigned: &mut BTreeMap<&'a str, usize>,
    seen: &mut BTreeSet<&'a str>,
) -> bool {
    for &name in &candidates[&index] {
        if seen.insert(name)
            && assigned
                .get(name)
                .copied()
                .is_none_or(|other| assign_rule(other, candidates, assigned, seen))
        {
            assigned.insert(name, index);
            return true;
        }
    }
    false
}

pub(crate) fn require_bdd_rule_coverage(
    rules: &[String],
    matched: &BTreeSet<usize>,
) -> Result<(), String> {
    for (index, title, name) in bdd_rules(rules) {
        if !matched.contains(&index) {
            return Err(format!(
                "missing a distinct public theorem for Rule {index}: {title} (expected {name} or an immediately preceding rule annotation)"
            ));
        }
    }
    Ok(())
}

pub(crate) fn check_bdd_theorems(
    source: &str,
    module: &str,
    rules: &[String],
) -> Result<(), String> {
    let (stripped, annotations) = strip_bdd(source)?;
    let decl_code = restore_escaped_idents(source, &stripped);
    let (theorems, _) = scan_declarations(&decl_code);
    require_bdd_rule_coverage(
        rules,
        &matched_rules(&annotations, module, rules, &theorems),
    )?;
    for theorem in theorems {
        let name = &theorem.name;
        let offset = theorem.name_offset;
        let range = theorem_conclusion(&stripped[offset..])
            .ok_or_else(|| format!("cannot identify the conclusion of public theorem {name}"))?;
        let range = offset + range.start..offset + range.end;
        if is_trivial_conclusion(&stripped[range.clone()], &source[range]) {
            return Err(format!(
                "public theorem {name} has a tautological conclusion"
            ));
        }
    }
    Ok(())
}

pub(crate) fn line_offsets(source: &str) -> impl Iterator<Item = (usize, &str)> {
    source.split_inclusive('\n').scan(0, |offset, line| {
        let start = *offset;
        *offset += line.len();
        Some((start, line))
    })
}

fn top_level_chars(text: &str) -> impl Iterator<Item = (usize, char)> + '_ {
    let mut depth = 0_usize;
    text.char_indices().filter(move |&(_, ch)| match ch {
        '(' | '[' | '{' => {
            depth += 1;
            false
        }
        ')' | ']' | '}' => {
            depth = depth.saturating_sub(1);
            false
        }
        _ => depth == 0,
    })
}

fn theorem_conclusion(tail: &str) -> Option<std::ops::Range<usize>> {
    let mut start = None;
    for (offset, ch) in top_level_chars(tail) {
        if ch == ':' {
            if tail[offset..].starts_with(":=") {
                return Some(start?..offset);
            }
            start.get_or_insert(offset + 1);
        }
    }
    None
}

fn trim_parens(text: &str) -> &str {
    &text[trim_parens_range(text)]
}

fn trim_parens_range(mut text: &str) -> std::ops::Range<usize> {
    let mut start = text.len() - text.trim_start().len();
    text = text.trim();
    while let Some(inner) = text.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
        let mut depth = 0_usize;
        if inner.chars().any(|ch| match ch {
            '(' => {
                depth += 1;
                false
            }
            ')' => {
                if let Some(next) = depth.checked_sub(1) {
                    depth = next;
                    false
                } else {
                    true
                }
            }
            _ => false,
        }) {
            break;
        }
        start += 1 + inner.len() - inner.trim_start().len();
        text = inner.trim();
    }
    start..start + text.len()
}

fn is_trivial_conclusion(stripped: &str, original: &str) -> bool {
    let range = trim_parens_range(stripped);
    let body = &stripped[range.clone()];
    let original = &original[range];
    if matches!(body, "True" | "Bool.true") {
        return true;
    }
    if (body.starts_with('∀') || body.starts_with("forall "))
        && let Some((comma, _)) = top_level_chars(body).find(|&(_, ch)| ch == ',')
    {
        return is_trivial_conclusion(&body[comma + 1..], &original[comma + 1..]);
    }
    if let Some((i, op)) = top_level_chars(body).find(|&(_, ch)| matches!(ch, '∧' | '∨')) {
        let end = i + op.len_utf8();
        let other = trim_parens(&body[end..]);
        return matches!((op, other), ('∧', "True") | ('∨', "False"))
            && is_trivial_conclusion(&body[..i], &original[..i]);
    }
    for op in ["↔", "≤", "≥", "==", "="] {
        if let Some((i, _)) = top_level_chars(body).find(|&(i, _)| body[i..].starts_with(op)) {
            let end = i + op.len();
            let left = trim_parens(&body[..i]);
            let right = trim_parens(&body[end..]);
            let same_code = left
                .chars()
                .filter(|ch| !ch.is_whitespace())
                .eq(right.chars().filter(|ch| !ch.is_whitespace()));
            let has_masked_literal = original.contains('"')
                || original.char_indices().any(|(i, ch)| {
                    ch == '\'' && !original[..i].chars().next_back().is_some_and(is_ident_char)
                });
            return same_code
                && (!has_masked_literal
                    || trim_parens(&original[..i]) == trim_parens(&original[end..]));
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use std::time::{SystemTime, UNIX_EPOCH};

    use super::*;

    #[test]
    fn root_qualified_theorems_drop_the_enclosing_namespace() {
        let scopes = vec![Scope::Namespace(vec!["Specs".into(), "Basic".into()])];
        assert_eq!(qualify_name(&scopes, "_root_.sound"), "sound");
        assert_eq!(qualify_name(&scopes, "sound"), "Specs.Basic.sound");
    }

    #[test]
    fn a_theorem_named_after_sorry_ax_is_judged_by_its_axioms() {
        let name = "Specs.Demo.«foo sorryAx bar»".to_owned();
        let clean = format!("'{name}' does not depend on any axioms\n");
        verify_axiom_output(std::slice::from_ref(&name), &clean).expect("no axioms used");
        let dirty = format!("'{name}' depends on axioms: [sorryAx]\n");
        let err = verify_axiom_output(&[name], &dirty).expect_err("sorryAx used");
        assert!(err.contains("disallowed axiom 'sorryAx'"), "{err}");
    }

    #[test]
    fn module_file_theorems_are_audited_through_their_private_name() {
        let spec = DiscoveredSpec {
            module_name: "Specs.Basic".into(),
            rel_path: "Specs/Basic.lean".into(),
            theorems: vec!["Specs.Basic.sound".into()],
            example_count: 0,
            module_file: true,
        };
        let script = build_combined_axiom_check_script(&[spec], &BTreeMap::new());
        assert!(
            !script.contains("#print axioms Specs.Basic.sound"),
            "{script}"
        );
        assert!(
            script.contains("Lean.Name.mkNum (`_private ++ `Specs.Basic) 0 ++ target"),
            "{script}"
        );
    }

    fn temp_formal_dir(tag: &str) -> PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos());
        let dir = std::env::temp_dir().join(format!("lean_audit_{tag}_{nanos}"));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("Specs")).expect("create temp Specs dir");
        dir
    }

    #[test]
    fn runtime_attributes_are_forbidden_without_banning_init_identifiers() {
        let project = tempfile::tempdir().expect("create formal fixture");
        let module_dir = project.path().join("Specs");
        fs::create_dir(&module_dir).expect("create spec directory");
        let spec = module_dir.join("Demo.lean");
        let allowed = r#"inductive Phase where | init
def saved (init : Nat) := (Phase.init, init)
def text := "@[init] @[csimp]"
/- attribute [export c_sym] saved -/
"#;
        fs::write(&spec, allowed).expect("write allowed identifiers");
        assert_eq!(scan_forbidden_tokens(project.path()), Ok(()));
        for (code, expected) in [
            (
                "@[init] def fixture : IO Unit := pure ()",
                "forbidden 'init' attribute",
            ),
            (
                "@[builtin_init] def fixture : IO Unit := pure ()",
                "forbidden 'builtin_init' attribute",
            ),
            (
                "@[local init fixture] def value := 0",
                "forbidden 'init' attribute",
            ),
            (
                "@[scoped Lean.init] def fixture : IO Unit := pure ()",
                "forbidden 'init' attribute",
            ),
            ("attribute\n [init] fixture", "forbidden 'init' attribute"),
            (
                "@[export c_sym] def fixture := 0",
                "forbidden 'export' attribute",
            ),
            (
                "@[csimp] theorem fixture : f = g := rfl",
                "forbidden 'csimp' attribute",
            ),
            (
                "builtin_initialize pure ()",
                "forbidden 'builtin_initialize'",
            ),
        ] {
            fs::write(&spec, format!("{allowed}{code}\n")).expect("write forbidden case");
            let err = scan_forbidden_tokens(project.path()).expect_err("reject runtime attribute");
            assert!(err.contains(expected), "{err}");
        }
    }

    #[test]
    fn escaped_identifiers_cannot_hide_attributes_or_corrupt_offsets() {
        let project = tempfile::tempdir().expect("create formal fixture");
        let specs = project.path().join("Specs");
        fs::create_dir(&specs).expect("create spec directory");
        let source = r#"def «mask"» := 0
def «mask/-» := 0
def «mask--» := 0
def «mask
"» := 0
@[«a]b», init] def fixture : IO Unit := pure ()
@[init] private def hiddenInit : IO Unit := pure ()
@[«extern» "bluffproof_private_fixture"] private def hiddenExtern : Nat := 0
"#;
        let stripped =
            strip_lean_comments_and_literals(source).expect("balanced escaped identifiers");
        assert_eq!(stripped.len(), source.len());
        assert_eq!(stripped.lines().count(), source.lines().count());
        assert_eq!(forbidden_attributes(&stripped), [(6, "init"), (7, "init")]);
        assert!(!strip_lean_comments(source).unwrap().contains("mask\""));
        fs::write(specs.join("Escaped.lean"), source).expect("write fixture");
        let err = scan_forbidden_tokens(project.path())
            .expect_err("reject attribute after escaped identifier");
        for expected in [
            ":6: forbidden 'init'",
            ":7: forbidden 'init'",
            ":8: forbidden 'extern'",
        ] {
            assert!(err.contains(expected), "{err}");
        }
        let unterminated = "def «abc";
        for result in [
            strip_lean_comments_and_literals(unterminated),
            strip_lean_comments(unterminated),
        ] {
            assert_eq!(result, Err("unterminated Lean escaped identifier".into()));
        }
    }

    const NON_STDLIB_AUDIT_FIXTURE: &str = r#"import Lean

initialize maskAttribute : Lean.TagAttribute ← Lean.registerTagAttribute `«a]b» "fixture"
@[init] def importedInit : IO Unit := pure ()
"#;

    const SPEC_AUDIT_FIXTURE: &str = r#"import RoundSixSupport

namespace Specs.RoundFive
def «mask"» : Nat := 0
def «mask/-» : Nat := 0
def «mask--» : Nat := 0
def «mask
"» : Nat := 0
@[«a]b», init] def regularInit : IO Unit := pure ()
@[init] private def hiddenInit : IO Unit := pure ()
@[builtin_init] def builtinInit : IO Unit := pure ()
def registeredInit : IO Unit := pure ()
attribute [init] registeredInit
@[export bluffproof_audit_test_fixture] def exportFixture : Nat := 0
def oldFixture : Nat := 0
def newFixture : Nat := 0
@[csimp] theorem simplifiedFixture : oldFixture = newFixture := rfl
private def implementation : Nat := 0
@[implemented_by implementation] private def hiddenReplacement : Nat := 0
@[extern "bluffproof_private_fixture"] private def hiddenExtern : Nat := 0
inductive Phase where | init | done
@[init] def Phase.hijack : IO Unit := pure ()
end Specs.RoundFive
"#;

    /// `lean` from the repository's local toolchain when it is installed, else from `PATH`.
    fn local_lean() -> std::process::Command {
        let workspace = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let local_elan = workspace.join(".elan");
        let local_lean = local_elan.join("bin/lean");
        let mut command = if local_lean.is_file() {
            let mut command = std::process::Command::new(&local_lean);
            command.env("ELAN_HOME", &local_elan);
            command
        } else {
            std::process::Command::new("lean")
        };
        command.current_dir(workspace.join("formal"));
        command
    }

    #[test]
    fn combined_audit_checks_elaborated_runtime_attributes() {
        use std::io::Write as _;
        use std::process::Stdio;

        let lean = local_lean;
        if !lean()
            .arg("--version")
            .output()
            .is_ok_and(|output| output.status.success())
        {
            eprintln!("skipping runtime attribute audit because Lean is unavailable");
            return;
        }
        let project = tempfile::tempdir().expect("create formal fixture");
        let module_dir = project.path().join("Specs");
        fs::create_dir(&module_dir).expect("create module directory");
        for (relative, contents) in [
            ("RoundSixSupport.lean", NON_STDLIB_AUDIT_FIXTURE),
            ("Specs/RoundFive.lean", SPEC_AUDIT_FIXTURE),
        ] {
            let source = project.path().join(relative);
            fs::write(&source, contents).expect("write Lean fixture");
            let compiled = lean()
                .arg("-R")
                .arg(project.path())
                .arg("-o")
                .arg(source.with_extension("olean"))
                .env("LEAN_PATH", project.path())
                .arg(source)
                .output()
                .expect("compile attribute fixture");
            assert!(compiled.status.success(), "{compiled:?}");
        }
        let theorem = "Specs.RoundFive.simplifiedFixture".to_owned();
        let script = build_combined_axiom_check_script(
            &[DiscoveredSpec {
                module_name: "Specs.RoundFive".into(),
                rel_path: "Specs/RoundFive.lean".into(),
                theorems: vec![theorem.clone()],
                example_count: 0,
                module_file: false,
            }],
            &BTreeMap::new(),
        );
        let mut audit = lean()
            .arg("--stdin")
            .env("LEAN_PATH", project.path())
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("run actual combined audit");
        audit
            .stdin
            .take()
            .expect("audit stdin")
            .write_all(script.as_bytes())
            .expect("write audit script");
        let output = audit.wait_with_output().expect("audit finishes");
        assert!(output.status.success(), "{output:?}");
        let stdout = String::from_utf8_lossy(&output.stdout);
        for name in [
            "regularInit",
            "builtinInit",
            "registeredInit",
            "exportFixture",
            "simplifiedFixture",
            "Phase.hijack",
        ] {
            assert!(
                stdout.contains(&format!("FORBIDDEN_ATTR:Specs.RoundFive.{name}")),
                "{stdout}"
            );
        }
        assert!(stdout.contains("FORBIDDEN_ATTR:importedInit"), "{stdout}");
        for name in ["hiddenInit", "hiddenReplacement", "hiddenExtern"] {
            let suffix = format!(".{name}");
            assert!(
                stdout.lines().any(|line| {
                    line.starts_with("FORBIDDEN_ATTR:_private.") && line.ends_with(&suffix)
                }),
                "{stdout}"
            );
        }
        assert!(
            !stdout.contains("FORBIDDEN_UNSAFE:Specs.RoundFive.Phase.ctorIdx"),
            "{stdout}"
        );
        assert!(verify_axiom_output(&[theorem], &stdout).is_err());
    }

    #[test]
    fn strip_handles_nested_strings_inside_interpolations_and_unicode() {
        let src = r#"
-- sorry in line comment
/- nested /- sorry -/ comment -/
def q : Char := '"'
def s1 : String := "sorry inside string"
def label (xs : List String) : String := s!"{String.intercalate ", " xs}"
axiom cheat : False
def s2 : String := s!"value is {sorry}"
theorem bound_α : True := trivial
"#;
        let stripped = strip_lean_comments_and_literals(src).expect("balanced literals");
        assert!(stripped.contains("axiom cheat"));
        assert!(stripped.contains("sorry"));
        assert!(!stripped.contains("inside string"));
        assert!(stripped.contains("theorem bound_α"));
    }

    #[test]
    fn extract_handles_multiline_sections_attributes_and_unicode() {
        let src = r"
namespace Specs.Demo
section Helpers
private theorem helper : True := trivial
@[simp]
theorem
  first_multiline
  : True := trivial
end Helpers
theorem bound_α : True := trivial
example : True := trivial
end Specs.Demo
";
        let (thms, examples) = extract_theorems_and_examples(src);
        assert_eq!(
            thms,
            vec!["Specs.Demo.first_multiline", "Specs.Demo.bound_α"]
        );
        assert_eq!(examples, 1);
    }

    #[test]
    fn scan_and_discover_catch_bypass_vectors() {
        let root = temp_formal_dir("bypass");
        fs::write(
            root.join("Main.lean"),
            "private partial def loop : IO Unit := pure ()\n",
        )
        .unwrap();
        fs::write(
            root.join("Specs/HealthCheck.lean"),
            "namespace Specs.HealthCheck\ntheorem ok : True := trivial\nend Specs.HealthCheck\n",
        )
        .unwrap();

        assert!(scan_forbidden_tokens(&root).is_ok());
        let err = discover_specs(&root, &root.join("Specs"), None)
            .expect_err("HealthCheckCheck missing must fail");
        assert!(err.contains("HealthCheckCheck.lean"));

        fs::write(
            root.join("Specs/HealthCheckCheck.lean"),
            "-- #print axioms Specs.HealthCheck.ok\n",
        )
        .unwrap();
        let err2 = discover_specs(&root, &root.join("Specs"), None)
            .expect_err("commented check target must fail");
        assert!(err2.contains("Specs.HealthCheck.ok"));

        fs::write(
            root.join("Specs/Meta.lean"),
            "set_option debug.skipKernelTC true in\nrun_cmd pure ()\n",
        )
        .unwrap();
        let scan_err = scan_forbidden_tokens(&root).expect_err("metaprogramming must fail");
        assert!(scan_err.contains("set_option"));
        assert!(scan_err.contains("run_cmd"));

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn axiom_parser_handles_primed_names_multiline_and_elaborated_cross_check() {
        let output = "\
ELAB_THM:Specs.Demo.init'
ELAB_THM:Specs.Demo.step_ok
info: Specs/Check.lean:3:0: 'Specs.Demo.init'' does not depend on any axioms
info: Specs/Check.lean:4:0: 'Specs.Demo.step_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
";
        let expected = vec![
            String::from("Specs.Demo.init'"),
            String::from("Specs.Demo.step_ok"),
        ];
        let parsed = verify_axiom_output(&expected, output).expect("standard axioms pass");
        assert_eq!(parsed["Specs.Demo.init'"], Vec::<String>::new());

        let unprinted = format!("ELAB_THM:Specs.Demo.hidden_bug\n{output}");
        let err = verify_axiom_output(&expected, &unprinted)
            .expect_err("unaudited elaborated theorem must fail");
        assert!(err.contains("hidden_bug"));
    }

    #[test]
    fn axiom_parser_rejects_sorry_ax_and_missing_theorems() {
        let bad = "'Specs.Demo.a' depends on axioms: [propext, sorryAx]\n";
        let err = verify_axiom_output(&[String::from("Specs.Demo.a")], bad)
            .expect_err("sorryAx must fail");
        assert!(err.contains("sorryAx"));

        let missing = "'Specs.Demo.a' does not depend on any axioms\n";
        let err = verify_axiom_output(
            &[String::from("Specs.Demo.a"), String::from("Specs.Demo.b")],
            missing,
        )
        .expect_err("missing theorem must fail");
        assert!(err.contains("Specs.Demo.b"));

        for tag in [
            "FORBIDDEN_ATTR:Specs.Demo.evaluate",
            "FORBIDDEN_AXIOM:Specs.Demo.cheat",
            "FORBIDDEN_OPAQUE:Specs.Demo.hidden",
            "FORBIDDEN_UNSAFE:Specs.Demo.escape",
        ] {
            let out = format!("{tag}\n'Specs.Demo.a' does not depend on any axioms\n");
            let err = verify_axiom_output(&[String::from("Specs.Demo.a")], &out)
                .expect_err("elaborated forbidden item must fail");
            assert!(err.contains("Specs.Demo."));
        }
    }

    #[test]
    fn scanner_handles_raw_strings_and_unicode_delimiters() {
        let root = temp_formal_dir("raw-and-delims");
        fs::write(
            root.join("Specs/RawBypass.lean"),
            "def a := r\"\\\"\n@[implemented_by evil] def b : Nat := 1\ndef c := r\"\\\"\n",
        )
        .unwrap();
        let err = scan_forbidden_tokens(&root).expect_err("raw string bypass must be flagged");
        assert!(err.contains("implemented_by"));

        fs::write(
            root.join("Specs/RawBypass.lean"),
            "def ok := r#\"raw \"sorry\" \\\"#\nexample : True := ⟨by native_decide⟩\n",
        )
        .unwrap();
        let err = scan_forbidden_tokens(&root).expect_err("Unicode tuple native_decide must fail");
        assert!(err.contains("native_decide"));
        assert!(!err.contains("sorry"));

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn axiom_parser_handles_unicode_guillemets_and_inner_apostrophes() {
        let thm_uni = "Specs.Demo.«证明»";
        let out_uni = format!("'{thm_uni}' does not depend on any axioms\n");
        let parsed = verify_axiom_output(&[thm_uni.to_owned()], &out_uni)
            .expect("Unicode guillemet theorem should pass");
        assert_eq!(parsed[thm_uni], Vec::<String>::new());

        let tricky = "Specs.Demo.«x' does not depend on any axioms»";
        let out_tricky = format!("'{tricky}' depends on axioms: [propext, sorryAx]\n");
        let err = verify_axiom_output(&[tricky.to_owned()], &out_tricky)
            .expect_err("inner apostrophe inside guillemets must not hide sorryAx");
        assert!(err.contains("sorryAx"), "{err}");

        let clean_tricky = format!("'{tricky}' does not depend on any axioms\n");
        let parsed_clean = verify_axiom_output(&[tricky.to_owned()], &clean_tricky)
            .expect("inner apostrophe clean theorem should pass");
        assert_eq!(parsed_clean[tricky], Vec::<String>::new());
    }
}
