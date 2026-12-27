use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use serde::Deserialize;

use crate::gherkin::compiler::GeneratedBlocks;

const ALLOWED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// Rejected wherever they appear in code. The audit of the built modules catches what these add,
/// but by then the build has run them.
const FORBIDDEN_KEYWORDS: &[&str] = &[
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
    "command_elab",
    "term_elab",
    "by_elab",
    "elab_stx_quot",
    "run_tac",
    "skipKernelTC",
    "simproc",
    "dsimproc",
    "sevalproc",
    "cbv_simproc",
    "simproc_decl",
    "dsimproc_decl",
    "cbv_simproc_decl",
    "simproc_pattern",
    "dsimproc_pattern",
    "cbv_simproc_pattern",
    "builtin_simproc",
    "builtin_dsimproc",
    "builtin_sevalproc",
    "builtin_cbv_simproc",
    "builtin_simproc_decl",
    "builtin_dsimproc_decl",
    "builtin_cbv_simproc_decl",
    "simprocAttr",
    "sevalprocAttr",
    "cbvSimprocAttr",
    "grind_propagator",
    "builtin_grind_propagator",
    "declare_syntax_cat",
    "declare_simp_like_tactic",
    "declare_config_elab",
    "declare_core_config_elab",
    "declare_term_config_elab",
    "declare_command_config_elab",
    "register_option",
    "register_builtin_option",
    "register_parser_alias",
    "register_simp_attr",
    "register_label_attr",
    "register_grind_attr",
    // Names the compiler looks up instead of the definition they extend.
    "_unsafe_rec",
    "_redArg",
];

/// The entries of [`FORBIDDEN_KEYWORDS`] that also have an effect as the name of a declaration.
/// Any other entry inside «» is an ordinary name, except in an attribute list.
const FORBIDDEN_NAMES: &[&str] = &[
    "skipKernelTC",
    "simprocAttr",
    "sevalprocAttr",
    "cbvSimprocAttr",
    "_unsafe_rec",
    "_redArg",
];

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

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct DiscoveredSpec {
    pub(crate) module_name: String,
    pub(crate) rel_path: String,
    pub(crate) theorems: Vec<String>,
    /// Theorems declared `private`, `local` or `scoped`. No Check file can name them, so they
    /// need no `#print axioms` line, but the audit still collects their axioms.
    pub(crate) private_theorems: Vec<String>,
    pub(crate) example_count: usize,
}

impl DiscoveredSpec {
    /// The module of the paired Check file.
    pub(crate) fn check_module(&self) -> String {
        let stem = self
            .rel_path
            .strip_prefix("Specs/")
            .unwrap_or(&self.rel_path);
        let stem = stem.strip_suffix(".lean").unwrap_or(stem);
        format_spec_module_name(&format!("{stem}Check"))
    }
}

/// A module outside the toolchain that the audit loaded.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
pub(crate) struct AuditedModule {
    pub(crate) name: String,
    /// Whether a selected spec or its Check file imports it. The oracle entry alone may import
    /// more.
    pub(crate) proves: bool,
    /// How many constants the module declares.
    pub(crate) declarations: usize,
    /// The modules outside the toolchain that it imports itself.
    pub(crate) imports: Vec<String>,
}

/// One line the audit programs print.
#[derive(Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase", deny_unknown_fields)]
enum AuditRecord {
    Module(AuditedModule),
    /// A declaration or environment entry that can change what proven code does.
    Forbidden {
        reason: String,
        name: String,
        module: String,
    },
    Disallowed {
        name: String,
        axiom: String,
    },
    Theorem(TheoremRecord),
    Complete {
        modules: usize,
        specs: usize,
        theorems: usize,
    },
}

#[derive(Debug, Deserialize)]
struct TheoremRecord {
    /// The index of the spec whose module declares the theorem.
    spec: usize,
    name: String,
    /// The name without the private prefix.
    user: String,
    private: bool,
    /// Lean derived the theorem from another declaration, so no `theorem` command states it.
    generated: bool,
    /// The statement holds by its form alone.
    trivial: bool,
    axioms: Vec<String>,
}

/// One line the meaning check prints.
#[derive(Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase", deny_unknown_fields)]
enum MeaningRecord {
    Rejected {
        message: String,
    },
    Theorem {
        spec: usize,
        name: String,
    },
    /// How many generated examples of a compiled feature hold when they are elaborated again.
    Examples {
        module: String,
        count: usize,
    },
    Complete {
        specs: usize,
        theorems: usize,
    },
}

/// The records of a complete run of the main audit.
#[derive(Debug, Default)]
pub(crate) struct AuditRecords {
    pub(crate) modules: Vec<AuditedModule>,
    forbidden: Vec<(String, String, String)>,
    disallowed: Vec<(String, String)>,
    theorems: Vec<TheoremRecord>,
}

/// An audited theorem, keyed by its declaring module and the full name Lean prints for it. In a
/// `module` file a theorem without `public` prints as a private name, not as its source name.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct AuditedTheorem {
    pub(crate) module: String,
    pub(crate) printed: String,
}

pub(crate) type AxiomAudit = BTreeMap<AuditedTheorem, Vec<String>>;

/// The union of the axioms the audited theorems of `module` depend on.
pub(crate) fn module_axioms(audit: &AxiomAudit, module: &str) -> BTreeSet<String> {
    // Keys order by module first, and the empty printed name is the least key of a module.
    let first = AuditedTheorem {
        module: module.to_owned(),
        printed: String::new(),
    };
    audit
        .range(first..)
        .take_while(|(key, _)| key.module == module)
        .flat_map(|(_, axioms)| axioms.iter().cloned())
        .collect()
}

pub(crate) fn collect_lean_files(formal_dir: &Path) -> Result<Vec<PathBuf>, String> {
    let mut files = Vec::new();
    collect_lean_recursive(formal_dir, &formal_dir.join(".lake"), &mut files)?;
    files.sort();
    if files.is_empty() {
        return Err(format!(
            "no .lean files found under {}",
            formal_dir.display()
        ));
    }
    Ok(files)
}

/// `lake_dir` is the package's own build directory. A `.lake` further down can hold modules that
/// Lake builds, as in `Specs/.lake/X.lean`.
fn collect_lean_recursive(
    dir: &Path,
    lake_dir: &Path,
    out: &mut Vec<PathBuf>,
) -> Result<(), String> {
    let entries =
        fs::read_dir(dir).map_err(|err| format!("failed to read {}: {err}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|err| format!("failed to read dir entry: {err}"))?;
        let path = entry.path();
        if path == lake_dir {
            continue;
        }
        if path.is_dir() {
            collect_lean_recursive(&path, lake_dir, out)?;
        } else if path
            .extension()
            .is_some_and(|ext| ext.eq_ignore_ascii_case("lean"))
        {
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum Word {
    Name,
    Number,
}

/// What one step of the scan passed over.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Piece {
    Code,
    /// A name in «».
    Name,
    /// A part of a string or character literal.
    Literal,
    Comment,
}

struct StripState<'a> {
    src: &'a str,
    i: usize,
    block_depth: usize,
    frames: Vec<LiteralFrame>,
    /// Whether the character before `i` is part of a word, and of one that is a name. A `'` in a
    /// name belongs to it, and one after a number starts a character literal.
    word: Option<Word>,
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
            word: None,
            unterminated_ident: false,
            out: String::with_capacity(src.len()),
        }
    }

    fn rest(&self) -> &'a str {
        &self.src[self.i..]
    }

    fn in_name(&self) -> bool {
        self.word == Some(Word::Name)
    }

    /// Passes over `len` bytes of ASCII and leaves blanks in their place.
    fn blank(&mut self, len: usize) {
        self.out.extend(std::iter::repeat_n(' ', len));
        self.i += len;
    }

    /// Passes over one character and leaves blanks in its place.
    fn blank_char(&mut self, ch: char) {
        self.push_blank_char(ch);
        self.i += ch.len_utf8();
    }

    /// Passes over one character of code.
    fn keep_char(&mut self, ch: char) {
        self.word = if !is_ident_char(ch) {
            None
        } else if self.word.is_none() && !is_lean_id_first(ch) {
            Some(Word::Number)
        } else {
            self.word.or(Some(Word::Name))
        };
        self.out.push(ch);
        self.i += ch.len_utf8();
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
            self.blank(2);
        } else if rest.starts_with("-/") {
            self.block_depth -= 1;
            self.blank(2);
        } else if let Some(ch) = self.next_char() {
            self.blank_char(ch);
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

    fn step_raw_string(&mut self, hashes: usize) -> bool {
        let closes = self.rest().strip_prefix('"').is_some_and(|after| {
            let after = after.as_bytes().get(..hashes);
            after.is_some_and(|hashes| hashes.iter().all(|&byte| byte == b'#'))
        });
        if closes {
            self.frames.pop();
            self.blank(1 + hashes);
        } else if let Some(ch) = self.next_char() {
            self.blank_char(ch);
        }
        true
    }

    fn step_non_code_literal(&mut self) -> bool {
        let Some(&frame) = self.frames.last() else {
            return false;
        };
        if let LiteralFrame::Raw { hashes } = frame {
            return self.step_raw_string(hashes);
        }
        if !self.in_non_code_literal() {
            return false;
        }
        let Some(ch) = self.next_char() else {
            return false;
        };
        self.blank_char(ch);
        if ch == '\\' {
            if let Some(escaped) = self.next_char() {
                self.blank_char(escaped);
            }
        } else if ch == '"' {
            self.frames.pop();
        } else if ch == '{'
            && let Some(LiteralFrame::Interp { depth }) = self.frames.last_mut()
        {
            *depth = 1;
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

    fn step_line_comment(&mut self) {
        while let Some(ch) = self.next_char().filter(|&ch| ch != '\n') {
            self.blank_char(ch);
        }
    }

    /// The frame and the length of a string that starts here.
    fn string_open(&self) -> Option<(LiteralFrame, usize)> {
        let rest = self.rest();
        if rest.starts_with('"') {
            return Some((LiteralFrame::Plain, 1));
        }
        if self.in_name() {
            return None;
        }
        if rest.starts_with("s!\"") {
            return Some((LiteralFrame::Interp { depth: 0 }, 3));
        }
        match_raw_string_open(rest).map(|hashes| (LiteralFrame::Raw { hashes }, 2 + hashes))
    }

    /// Passes over the start of a string or over a whole character literal.
    fn step_literal_open(&mut self) -> bool {
        if let Some((frame, len)) = self.string_open() {
            self.frames.push(frame);
            self.blank(len);
            return true;
        }
        if !self.in_name()
            && let Some((len, _)) = match_char_literal(self.rest())
        {
            self.blank(len);
            return true;
        }
        false
    }

    fn step_code(&mut self) -> Piece {
        let rest = self.rest();
        let piece = if rest.starts_with("--") {
            self.step_line_comment();
            Piece::Comment
        } else if rest.starts_with("/-") {
            self.block_depth = 1;
            self.blank(2);
            Piece::Comment
        } else if rest.starts_with('«') {
            self.step_escaped_ident(rest);
            Piece::Name
        } else if self.step_literal_open() {
            Piece::Literal
        } else {
            self.step_code_char();
            return Piece::Code;
        };
        self.word = None;
        piece
    }

    fn step_code_char(&mut self) {
        let Some(ch) = self.next_char() else {
            return;
        };
        if let Some(LiteralFrame::Interp { depth }) = self.frames.last_mut() {
            match ch {
                '{' => *depth += 1,
                '}' => *depth -= 1,
                _ => {}
            }
        }
        self.keep_char(ch);
    }

    fn step(&mut self) -> Piece {
        if self.step_block_comment() {
            Piece::Comment
        } else if self.step_non_code_literal() {
            Piece::Literal
        } else {
            self.step_code()
        }
    }
}

fn match_raw_string_open(rest: &str) -> Option<usize> {
    let after_r = rest.strip_prefix('r')?;
    let hashes = after_r.bytes().take_while(|&b| b == b'#').count();
    after_r[hashes..].starts_with('"').then_some(hashes)
}

// Preserve code inside `s!"...{...}..."` interpolations because arbitrary Lean expressions run there.
pub(crate) fn strip_lean_comments_and_literals(src: &str) -> Result<String, String> {
    strip_lean(src, |_, _, _| {})
}

pub(crate) fn strip_lean_comments(src: &str) -> Result<String, String> {
    let mut text = String::with_capacity(src.len());
    strip_lean(src, |piece, range, blanked| {
        let literal = piece == Piece::Literal;
        text.push_str(if literal { &src[range] } else { blanked });
    })?;
    Ok(text)
}

/// Lean source without its comments, for a comparison that ignores how the code is laid out.
pub(crate) struct LeanText {
    text: String,
    /// For each byte of `text`, whether it only separates words. A blank in a literal or in «»
    /// does not.
    layout: Vec<bool>,
}

impl LeanText {
    pub(crate) fn read(src: &str) -> Result<Self, String> {
        let mut text = String::with_capacity(src.len());
        let mut layout = Vec::with_capacity(src.len());
        strip_lean(src, |piece, range, blanked| {
            let source = &src[range];
            let blank = match piece {
                Piece::Comment => true,
                Piece::Code => source.chars().all(char::is_whitespace),
                Piece::Name | Piece::Literal => false,
            };
            text.push_str(if piece == Piece::Comment {
                blanked
            } else {
                source
            });
            layout.resize(text.len(), blank);
        })?;
        Ok(Self { text, layout })
    }

    /// The part at `range` with one space for each stretch of layout.
    pub(crate) fn collapsed(&self, range: std::ops::Range<usize>) -> String {
        let mut out = String::with_capacity(range.len());
        let mut space = false;
        for (at, ch) in self.text[range.clone()].char_indices() {
            if self.layout[range.start + at] {
                space = !out.is_empty();
                continue;
            }
            if std::mem::take(&mut space) {
                out.push(' ');
            }
            out.push(ch);
        }
        out
    }

    pub(crate) fn all(&self) -> String {
        self.collapsed(0..self.text.len())
    }
}

/// Replaces comments, literals and the special characters in «» with blanks, so every offset
/// stays. `visit` gets each piece with its place in `src` and what replaces it.
fn strip_lean(
    src: &str,
    mut visit: impl FnMut(Piece, std::ops::Range<usize>, &str),
) -> Result<String, String> {
    let mut state = StripState::new(src);
    while state.i < src.len() {
        let start = state.i;
        let piece = state.step();
        visit(piece, start..state.i, &state.out[start..]);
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
        let content = fs::read_to_string(&path)
            .map_err(|err| format!("failed to read {}: {err}", path.display()))?;
        let stripped = strip_lean_comments_and_literals(&content)
            .map_err(|err| format!("{}: {err}", path.display()))?;
        let is_main = path == main_path;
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
    }

    if violations.is_empty() {
        Ok(())
    } else {
        Err(violations.join("\n"))
    }
}

/// What a line of code holds that no model may use, apart from attributes.
fn forbidden_in_line(line: &str, is_main: bool) -> Vec<String> {
    let tokens: Vec<&str> = split_ident_tokens(line);
    let allowed_loop = is_main && is_authorized_main_loop(&tokens);
    let mut found = Vec::new();
    for &kw in FORBIDDEN_KEYWORDS {
        if !tokens.contains(&kw) || (kw == "partial" && allowed_loop) {
            continue;
        }
        let hint = if line.contains(&format!(".{kw}")) {
            format!(". To use a field with this name, write `.«{kw}»`")
        } else {
            String::new()
        };
        found.push(format!("'{kw}'{hint}"));
    }
    for option in ["+native", "#eval"] {
        if line.contains(option) {
            found.push(format!("'{option}'"));
        }
    }
    found
}

/// `stripped` with a neutral word for each «name» that only looks like a forbidden keyword. In an
/// attribute list Lean reads the name inside «» as the attribute, so it stays there.
fn without_quoted_keywords(stripped: &str) -> String {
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
            '[' => {
                let before = code[..offset].trim_end();
                if before.ends_with('@') || before.ends_with("attribute") {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

/// Names that Lean gives to the declarations it derives from a type. A constructor or field with
/// such a name does not compile.
const GENERATED_NAMES: &[&str] = &[
    "below",
    "brecOn",
    "casesOn",
    "ctorElim",
    "ctorElimType",
    "ctorIdx",
    "ibelow",
    "mk",
    "noConfusion",
    "noConfusionType",
    "ofNat",
    "ofNat_ctorIdx",
    "rec",
    "recOn",
    "sizeOf_spec",
    "toCtorIdx",
    "_sizeOf_1",
    "_sizeOf_inst",
];

/// Whether a field or an enum variant of a feature cannot have this name in Lean, even in «».
pub(crate) fn is_reserved_member(name: &str) -> bool {
    GENERATED_NAMES.contains(&name) || FORBIDDEN_NAMES.contains(&name)
}

/// `field` as it is declared in Lean, in «» when it is a word that Lean or the scan reads as
/// something else.
pub(crate) fn lean_field_name(field: &str) -> String {
    if is_lean_keyword(field) || FORBIDDEN_KEYWORDS.contains(&field) {
        format!("«{field}»")
    } else {
        field.to_owned()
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
                if FORBIDDEN_ATTRIBUTES.contains(&name)
                    || FORBIDDEN_ATTRIBUTE_SUFFIXES
                        .iter()
                        .any(|suffix| name.ends_with(suffix))
                {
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

/// The text of a Lean file, and the same without comments and literals.
fn read_code(path: &Path) -> Result<(String, String), String> {
    let source = fs::read_to_string(path)
        .map_err(|err| format!("failed to read {}: {err}", path.display()))?;
    let stripped = strip_lean_comments_and_literals(&source)
        .map_err(|err| format!("{}: {err}", path.display()))?;
    let code = restore_escaped_idents(&source, &stripped);
    Ok((source, code))
}

/// A line for each theorem of `content` whose axioms the check module does not print.
fn unprinted_theorems(
    check_path: &Path,
    content: &str,
    theorems: &[String],
) -> Result<Vec<String>, String> {
    let printed = extract_print_axioms_targets(&read_code(check_path)?.1);
    let missing = theorems
        .iter()
        .filter(|theorem| !printed.contains(*theorem));
    let missing: Vec<_> = missing.collect();
    // A name the check module prints and the module no longer declares is likely the old one.
    let gone: Vec<_> = (printed.iter())
        .filter(|name| !theorems.contains(name) && !name.ends_with(".evalWireJson"))
        .map(|name| format!("`{name}`"))
        .collect();
    let renamed = if gone.is_empty() || missing.is_empty() {
        String::new()
    } else {
        format!(
            "It still names {}, which the module does not declare as a public theorem: if you renamed a theorem, restore its name. ",
            gone.join(", ")
        )
    };
    let fix = if content.contains("-- BEGIN GENERATED TYPES") {
        "For a helper lemma, write `private theorem` instead. Run `bluffproof compile`."
    } else {
        "Add that line, or write `private theorem` if it is only a helper lemma."
    };
    Ok(missing
        .into_iter()
        .map(|theorem| {
            format!(
                "{}: missing `#print axioms {theorem}`. {renamed}{fix}",
                check_path.display()
            )
        })
        .collect())
}

/// Why no spec is left: the name given to `--spec` matches none, or there is none at all.
pub(crate) fn nothing_discovered(filter: Option<&str>, stems: &[String]) -> String {
    match filter {
        Some(name) if !stems.is_empty() => format!(
            "no spec is called `{name}`. `--spec` takes one of these names, or a part of it: {}.",
            listed_names(stems)
        ),
        _ => "no matching spec modules discovered under formal/Specs".into(),
    }
}

/// The first names of a list, and how many follow.
pub(crate) fn listed_names(names: &[String]) -> String {
    const LISTED: usize = 10;
    let mut shown = names[..names.len().min(LISTED)].join(", ");
    if names.len() > LISTED {
        shown = format!("{shown} and {} more", names.len() - LISTED);
    }
    shown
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
    let stems: Vec<String> = spec_files.iter().map(|(stem, _)| stem.clone()).collect();

    for (stem, path) in spec_files {
        let module_name = format_spec_module_name(&stem);
        if let Some(pat) = filter
            && !module_name.to_lowercase().contains(&pat.to_lowercase())
            && !stem.to_lowercase().contains(&pat.to_lowercase())
        {
            continue;
        }

        let (content, code) = read_code(&path)?;
        let declarations =
            scan_declarations(&code).map_err(|err| format!("{}: {err}", path.display()))?;
        let theorems: Vec<String> = declarations
            .theorems
            .into_iter()
            .map(|decl| decl.name)
            .collect();
        let Some(check_path) = check_files.get(&stem) else {
            // Beside the spec, wherever the lakefile's `srcDir` puts it.
            let missing = path.with_file_name(format!("{stem}Check.lean"));
            let missing =
                Path::new("formal").join(missing.strip_prefix(formal_dir).unwrap_or(&missing));
            check_gaps.push(format!(
                "{}: missing paired check module {}. Add it, with an `import` of the module and a `#print axioms` line for each public theorem.",
                path.display(),
                missing.display()
            ));
            continue;
        };
        check_gaps.extend(unprinted_theorems(check_path, &content, &theorems)?);
        let rel_path = path
            .strip_prefix(source_root)
            .unwrap_or(&path)
            .to_string_lossy()
            .replace('\\', "/");

        discovered.push(DiscoveredSpec {
            module_name,
            rel_path,
            theorems,
            private_theorems: declarations.private_theorems,
            example_count: declarations.examples,
        });
    }

    if !check_gaps.is_empty() {
        return Err(check_gaps.join("\n"));
    }
    if discovered.is_empty() {
        return Err(nothing_discovered(filter, &stems));
    }

    Ok(discovered)
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Scope {
    Namespace(Vec<String>),
    Section,
}

impl Scope {
    /// What the scope counts towards `MAX_NESTING_BYTES`.
    fn weight(&self) -> usize {
        match self {
            // A dot follows each part.
            Self::Namespace(parts) => parts.iter().map(|part| part.len() + 1).sum(),
            Self::Section => 1,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DeclExpect {
    Ready,
    Modifiers { hidden: bool, attr_depth: usize },
    NamespaceName,
    TheoremName { hidden: bool, head_line: usize },
}

pub(crate) fn extract_theorems_and_examples(
    stripped: &str,
) -> Result<(Vec<String>, usize), String> {
    let declarations = scan_declarations(stripped)?;
    let names = declarations.theorems.into_iter().map(|decl| decl.name);
    Ok((names.collect(), declarations.examples))
}

struct TheoremDecl {
    name: String,
    head_line: usize,
    name_offset: usize,
    hidden: bool,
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

/// The theorems and `example`s a source declares. `theorems` holds only the public ones.
struct Declarations {
    theorems: Vec<TheoremDecl>,
    private_theorems: Vec<String>,
    examples: usize,
}

/// Every theorem name repeats the namespaces around it, so nested ones without a limit would make
/// a small file take gigabytes. This limits the names of the open ones, and each open section
/// counts as one byte.
const MAX_NESTING_BYTES: usize = 2_000;

fn scan_declarations(stripped: &str) -> Result<Declarations, String> {
    let mut scan = DeclScan {
        scopes: Vec::new(),
        nesting: 0,
        theorems: Vec::new(),
        examples: 0,
    };
    let mut state = DeclExpect::Ready;
    let mut line_start = 0;
    let mut prev_end = 0;
    // Tokenize the whole source so an escaped `«...»` name may span lines.
    for (tok_start, tok_end, raw_word) in lean_code_tokens_with_offsets(stripped, stripped) {
        let gap = &stripped[prev_end..tok_start];
        let first_on_line = prev_end == 0 || gap.contains('\n');
        if let Some(newline) = gap.rfind('\n') {
            line_start = prev_end + newline + 1;
        }
        state = scan.step(raw_word, first_on_line, (line_start, tok_start), state);
        if scan.nesting > MAX_NESTING_BYTES {
            let line = stripped[..tok_start].matches('\n').count() + 1;
            return Err(format!(
                "line {line}: namespaces and sections are nested too deeply. Their names may have {MAX_NESTING_BYTES} bytes together. Close the outer ones with `end`"
            ));
        }
        if let Some(newline) = raw_word.rfind('\n') {
            line_start = tok_start + newline + 1;
        }
        prev_end = tok_end;
    }
    let (private, public): (Vec<_>, Vec<_>) =
        scan.theorems.into_iter().partition(|decl| decl.hidden);
    Ok(Declarations {
        theorems: public,
        private_theorems: private.into_iter().map(|decl| decl.name).collect(),
        examples: scan.examples,
    })
}

/// What `scan_declarations` has found so far.
struct DeclScan {
    scopes: Vec<Scope>,
    /// The sum of `Scope::weight` over the open scopes.
    nesting: usize,
    theorems: Vec<TheoremDecl>,
    examples: usize,
}

impl DeclScan {
    fn step(
        &mut self,
        raw_word: &str,
        first_on_line: bool,
        (line_offset, word_offset): (usize, usize),
        state: DeclExpect,
    ) -> DeclExpect {
        match state {
            DeclExpect::NamespaceName => {
                self.open_namespace(raw_word);
                DeclExpect::Ready
            }
            DeclExpect::TheoremName { hidden, head_line } => {
                let clean = strip_lean_decl_suffix(raw_word);
                if !clean.is_empty() {
                    let qualified = qualify_name(&self.scopes, clean);
                    self.theorems.push(TheoremDecl {
                        name: canonical_lean_name(&qualified).unwrap_or(qualified),
                        head_line,
                        name_offset: word_offset,
                        hidden,
                    });
                }
                DeclExpect::Ready
            }
            DeclExpect::Modifiers { hidden, attr_depth } if attr_depth > 0 => {
                DeclExpect::Modifiers {
                    hidden,
                    attr_depth: update_bracket_depth(attr_depth, raw_word),
                }
            }
            DeclExpect::Modifiers { hidden, .. } => self.keyword(raw_word, hidden, line_offset),
            DeclExpect::Ready if first_on_line => self.keyword(raw_word, false, line_offset),
            DeclExpect::Ready => DeclExpect::Ready,
        }
    }

    fn open(&mut self, scope: Scope) {
        self.nesting += scope.weight();
        self.scopes.push(scope);
    }

    fn open_namespace(&mut self, name: &str) {
        let parts: Vec<String> = split_lean_dots(name)
            .unwrap_or_default()
            .into_iter()
            .filter_map(parse_lean_ident_segment)
            .map(canonical_lean_ident_segment)
            .collect();
        if !parts.is_empty() {
            self.open(Scope::Namespace(parts));
        }
    }

    fn keyword(&mut self, word: &str, hidden: bool, head_line: usize) -> DeclExpect {
        if word.starts_with("@[") {
            return DeclExpect::Modifiers {
                hidden,
                attr_depth: update_bracket_depth(0, word),
            };
        }
        match word {
            "private" | "local" | "scoped" => {
                return DeclExpect::Modifiers {
                    hidden: true,
                    attr_depth: 0,
                };
            }
            "protected" | "noncomputable" | "public" => {
                return DeclExpect::Modifiers {
                    hidden,
                    attr_depth: 0,
                };
            }
            "theorem" => return DeclExpect::TheoremName { hidden, head_line },
            "namespace" => return DeclExpect::NamespaceName,
            "section" | "mutual" => self.open(Scope::Section),
            "end" => {
                if let Some(scope) = self.scopes.pop() {
                    self.nesting -= scope.weight();
                }
            }
            _ if word == "example" || word.starts_with("example:") => self.examples += 1,
            _ => {}
        }
        DeclExpect::Ready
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

/// Every audited theorem with its declaring module, public and private.
fn audited_theorems(specs: &[DiscoveredSpec]) -> impl Iterator<Item = (usize, &str)> {
    specs.iter().enumerate().flat_map(|(idx, spec)| {
        spec.theorems
            .iter()
            .chain(&spec.private_theorems)
            .map(move |thm| (idx, thm.as_str()))
    })
}

fn parse_records<'a, T: Deserialize<'a>>(output: &'a str) -> Result<Vec<T>, String> {
    output
        .lines()
        .map(|line| {
            serde_json::from_str(line)
                .map_err(|err| format!("malformed audit line: {line} ({err})"))
        })
        .collect()
}

/// Parses the main audit's output. The last line counts the others, so output that was cut short
/// or repeated fails.
pub(crate) fn parse_audit(output: &str, spec_count: usize) -> Result<AuditRecords, String> {
    let mut lines = parse_records::<AuditRecord>(output)?;
    let Some(AuditRecord::Complete {
        modules,
        specs,
        theorems,
    }) = lines.pop()
    else {
        return Err("the audit did not finish: its completion record is missing".into());
    };
    let mut records = AuditRecords::default();
    for record in lines {
        match record {
            AuditRecord::Module(module) => records.modules.push(module),
            AuditRecord::Forbidden {
                reason,
                name,
                module,
            } => records.forbidden.push((reason, name, module)),
            AuditRecord::Disallowed { name, axiom } => records.disallowed.push((name, axiom)),
            AuditRecord::Theorem(theorem) => records.theorems.push(theorem),
            AuditRecord::Complete { .. } => {
                return Err("the audit printed more than one completion record".into());
            }
        }
    }
    let unique: BTreeSet<&str> = records.modules.iter().map(|m| m.name.as_str()).collect();
    if (modules, specs, theorems) != (records.modules.len(), spec_count, records.theorems.len())
        || unique.len() != modules
        || records.theorems.iter().any(|theorem| theorem.spec >= specs)
    {
        return Err("the audit's records do not match its completion record".into());
    }
    Ok(records)
}

/// The theorems the audit found, by the index of their spec and the name a user writes.
type FoundTheorems<'a> = BTreeMap<(usize, String), Vec<&'a TheoremRecord>>;

/// Checks the audit's records against the theorems the sources declare.
pub(crate) fn verify_audit(
    bdd_modules: &BTreeMap<String, GeneratedBlocks>,
    specs: &[DiscoveredSpec],
    records: &AuditRecords,
) -> Result<AxiomAudit, String> {
    reject_forbidden(records)?;
    let found = found_theorems(specs, records)?;
    let mut audit = AxiomAudit::new();
    let mut meaningful = vec![false; specs.len()];
    let mut missing = Vec::new();
    for (idx, declared) in audited_theorems(specs) {
        let spec = &specs[idx];
        let module = &spec.module_name;
        let Some(theorem) = single_record(&found, idx, declared, module)? else {
            missing.push(format!("{declared} ({module})"));
            continue;
        };
        check_theorem(theorem, declared, spec, bdd_modules.contains_key(module))?;
        meaningful[idx] |= !theorem.trivial;
        audit.insert(
            AuditedTheorem {
                module: module.clone(),
                printed: theorem.name.clone(),
            },
            theorem.axioms.clone(),
        );
    }
    if !missing.is_empty() {
        return Err(format!(
            "missing audit records for theorem(s): {}",
            missing.join(", ")
        ));
    }
    if let Some(idx) = meaningful.iter().position(|found| !found) {
        return Err(format!(
            "{} proves nothing: it needs at least one theorem about its model",
            specs[idx].module_name
        ));
    }
    Ok(audit)
}

fn reject_forbidden(records: &AuditRecords) -> Result<(), String> {
    if let Some((reason, name, module)) = records.forbidden.first() {
        return Err(forbidden_message(reason, name, module));
    }
    if let Some((name, axiom)) = records.disallowed.first() {
        let kind = if records.theorems.iter().any(|theorem| theorem.name == *name) {
            "theorem"
        } else {
            "declaration"
        };
        return Err(format!("{kind} '{name}' uses disallowed axiom '{axiom}'"));
    }
    Ok(())
}

/// Groups the audit's theorems by name. One that no source declares is an error.
fn found_theorems<'a>(
    specs: &[DiscoveredSpec],
    records: &'a AuditRecords,
) -> Result<FoundTheorems<'a>, String> {
    let mut found = FoundTheorems::new();
    for theorem in &records.theorems {
        let spec = &specs[theorem.spec];
        let user = canonical_lean_name(&theorem.user).unwrap_or_else(|| theorem.user.clone());
        // A `module` file lists theorems without `public` with the public ones, but Lean still
        // gives them private names.
        let listed = spec.theorems.contains(&user)
            || theorem.private && spec.private_theorems.contains(&user);
        if !theorem.generated && !listed {
            let (kind, place) = if theorem.private {
                ("private", "the axiom audit")
            } else {
                ("public", "audited Check coverage")
            };
            return Err(format!(
                "elaborated {kind} theorem '{}' in {} is missing from {place}",
                theorem.user, spec.module_name
            ));
        }
        found.entry((theorem.spec, user)).or_default().push(theorem);
    }
    Ok(found)
}

/// The one record of a declared theorem, or `None` when the audit has none.
fn single_record<'a>(
    found: &FoundTheorems<'a>,
    spec: usize,
    declared: &str,
    module: &str,
) -> Result<Option<&'a TheoremRecord>, String> {
    match found.get(&(spec, declared.to_owned())).map(Vec::as_slice) {
        None => Ok(None),
        Some([theorem]) => Ok(Some(theorem)),
        Some(several) => Err(format!(
            "ambiguous axiom audit: theorem {declared} resolves to {} declarations in {module}",
            several.len()
        )),
    }
}

/// Refuses a theorem that rests on another axiom or, when it is public, states nothing.
fn check_theorem(
    theorem: &TheoremRecord,
    declared: &str,
    spec: &DiscoveredSpec,
    is_bdd: bool,
) -> Result<(), String> {
    let disallowed = theorem
        .axioms
        .iter()
        .find(|axiom| !ALLOWED_AXIOMS.contains(&axiom.as_str()));
    if let Some(axiom) = disallowed {
        return Err(format!(
            "theorem '{}' uses disallowed axiom '{axiom}'",
            theorem.name
        ));
    }
    if !theorem.trivial || !spec.theorems.iter().any(|name| name == declared) {
        return Ok(());
    }
    if is_bdd {
        return Err(format!(
            "VACUOUS_THM:{}:tautological conclusion",
            theorem.name
        ));
    }
    Err(format!(
        "theorem '{declared}' in {} states nothing about the model: its conclusion holds by its form alone, such as `True` or `x = x`",
        spec.module_name
    ))
}

fn forbidden_message(reason: &str, name: &str, module: &str) -> String {
    let label = match reason {
        "attribute" => {
            "forbidden runtime initializer, export, @[implemented_by], or @[extern] attribute"
        }
        "axiom" => "forbidden elaborated axiom",
        "opaque" => "forbidden elaborated opaque declaration",
        "unsafe" => "forbidden elaborated unsafe declaration",
        "reserved" => {
            return format!(
                "declaration '{name}' in {module} uses a name the Lean compiler reserves, which can replace the compiled code of another definition. Rename it."
            );
        }
        "elaborator" => {
            return format!(
                "declaration '{name}' in {module} uses Lean's elaborator, so it could change the build that checks it. Models and proofs cannot contain metaprograms."
            );
        }
        "macro" => {
            return format!(
                "forbidden macro in {module}: it changes the meaning of the syntax '{name}'"
            );
        }
        "scoped" => {
            return format!(
                "instance '{name}' in {module} is `scoped`, so it changes what the text after an `open` means. Declare it without `scoped`."
            );
        }
        "oracle" => {
            return format!(
                "the oracle's `main` uses '{name}' from {module}. It may use only its own module, Specs.OracleWire, the Lean toolchain and the `evalWireJson` of each spec, so that every reply comes from a proven model. Move the code into one of these."
            );
        }
        "extension" => {
            return format!(
                "{module} registers an entry with the Lean extension '{name}', which is not known to be harmless data: such an entry can run code or change what other text means. Remove the attribute or command that adds it. If a newer Lean release added this extension, update Bluffproof."
            );
        }
        _ => return format!("forbidden {reason} '{name}' in {module}"),
    };
    format!("{label} on '{name}' in {module}")
}

/// Whether `user` is a public theorem that discovery found in the source of `spec`.
fn is_listed(spec: &DiscoveredSpec, user: &str) -> bool {
    let name = canonical_lean_name(user);
    spec.theorems
        .iter()
        .any(|theorem| theorem == name.as_deref().unwrap_or(user))
}

/// What the meaning check refuses, without what only follows from something else it refuses.
fn rejections(records: &[MeaningRecord]) -> Option<String> {
    let rejected = records.iter().filter_map(|record| match record {
        MeaningRecord::Rejected { message } => Some(message.as_str()),
        _ => None,
    });
    // An instance or a name that hides another also changes statements and examples.
    let is_cause = |text: &&str| text.starts_with("INSTANCE:") || text.starts_with("NAME:");
    let is_effect = |text: &&str| text.starts_with("STATEMENT:") || text.starts_with("EXAMPLE:");
    let (mut shown, rest): (Vec<_>, Vec<_>) = rejected.partition(is_cause);
    let hides = !shown.is_empty();
    shown.extend(rest.into_iter().filter(|text| !(hides && is_effect(text))));
    (!shown.is_empty()).then(|| shown.join("\n"))
}

/// Fails unless Lean checked one example for each scenario.
fn check_example_counts(
    bdd_modules: &BTreeMap<String, GeneratedBlocks>,
    specs: &[DiscoveredSpec],
    examples: &BTreeMap<&str, usize>,
) -> Result<(), String> {
    for spec in specs {
        let Some(blocks) = bdd_modules.get(&spec.module_name) else {
            continue;
        };
        let checked = examples.get(spec.module_name.as_str()).copied();
        if checked != Some(blocks.scenarios) {
            return Err(format!(
                "EXAMPLE:{}:the generated block states {} scenarios, but Lean checks {} examples in it",
                spec.module_name,
                blocks.scenarios,
                checked.unwrap_or(0)
            ));
        }
    }
    Ok(())
}

/// Checks the output of the meaning check against the theorems the main audit found.
pub(crate) fn verify_meaning(
    bdd_modules: &BTreeMap<String, GeneratedBlocks>,
    specs: &[DiscoveredSpec],
    records: &AuditRecords,
    output: &str,
) -> Result<(), String> {
    let is_bdd = |spec: usize| bdd_modules.contains_key(&specs[spec].module_name);
    let mut expected: BTreeSet<(usize, &str)> = records
        .theorems
        .iter()
        .filter(|theorem| is_bdd(theorem.spec) && is_listed(&specs[theorem.spec], &theorem.user))
        .map(|theorem| (theorem.spec, theorem.name.as_str()))
        .collect();
    let expected_count = expected.len();
    let expected_specs = (0..specs.len()).filter(|&spec| is_bdd(spec)).count();
    let mut lines = parse_records::<MeaningRecord>(output)?;
    if let Some(message) = rejections(&lines) {
        return Err(message);
    }
    let complete = lines.pop();
    let mut examples = BTreeMap::new();
    for record in &lines {
        match record {
            MeaningRecord::Rejected { message } => return Err(message.clone()),
            MeaningRecord::Theorem { spec, name } => {
                if !expected.remove(&(*spec, name.as_str())) {
                    return Err(format!("unexpected audit record for theorem '{name}'"));
                }
            }
            MeaningRecord::Examples { module, count } => {
                if examples.insert(module.as_str(), *count).is_some() {
                    return Err(format!("unexpected audit record for module '{module}'"));
                }
            }
            MeaningRecord::Complete { .. } => {
                return Err("the audit printed more than one completion record".into());
            }
        }
    }
    if let Some((_, name)) = expected.first() {
        return Err(format!("missing audit record for theorem '{name}'"));
    }
    check_example_counts(bdd_modules, specs, &examples)?;
    if !matches!(complete, Some(MeaningRecord::Complete { specs, theorems })
        if (specs, theorems) == (expected_specs, expected_count))
    {
        return Err("the audit did not finish: its completion record is missing or wrong".into());
    }
    Ok(())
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

/// The code, and each `-- Rule` line above another line by the offset of that line.
fn strip_bdd(source: &str) -> Result<(String, BTreeMap<usize, &str>), String> {
    let mut annotations = BTreeMap::new();
    // Whether only blanks stand before the piece on its line.
    let mut starts_line = true;
    let stripped = strip_lean(source, |piece, range, _| {
        let (start, end) = (range.start, range.end);
        let text = &source[range];
        if starts_line
            && piece == Piece::Comment
            && text.starts_with("-- Rule ")
            && end < source.len()
        {
            annotations.insert(end + 1, text.trim_end());
        }
        debug_assert!(start < end);
        let line = text.rsplit('\n').next().unwrap_or(text);
        starts_line = (starts_line || line.len() < text.len()) && line.trim().is_empty();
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
    let theorems = scan_declarations(&decl_code)?.theorems;
    Ok(matched_rules(&annotations, module, rules, &theorems)
        .into_keys()
        .collect())
}

/// The theorem that states each rule, by the number of the rule.
fn matched_rules(
    annotations: &BTreeMap<usize, &str>,
    module: &str,
    rules: &[String],
    theorems: &[TheoremDecl],
) -> BTreeMap<usize, String> {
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
    assigned
        .into_iter()
        .map(|(name, index)| (index, name.to_owned()))
        .collect()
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

/// Fails unless each rule has a theorem of its own and no conclusion is trivial by its text.
/// Returns the theorems of the rules in the order of the feature.
pub(crate) fn check_bdd_theorems(
    source: &str,
    module: &str,
    rules: &[String],
) -> Result<Vec<String>, String> {
    let matched = rule_theorems(source, module, rules)?;
    if let Some(name) = trivial_theorems(source)?.first() {
        return Err(format!(
            "public theorem {name} has a tautological conclusion"
        ));
    }
    Ok(matched)
}

/// The theorem of each rule, in the order of the feature. Fails when a rule has none of its own.
pub(crate) fn rule_theorems(
    source: &str,
    module: &str,
    rules: &[String],
) -> Result<Vec<String>, String> {
    let (stripped, annotations) = strip_bdd(source)?;
    let decl_code = restore_escaped_idents(source, &stripped);
    let theorems = scan_declarations(&decl_code)?.theorems;
    let matched = matched_rules(&annotations, module, rules, &theorems);
    require_bdd_rule_coverage(rules, &matched.keys().copied().collect())?;
    Ok(matched.into_values().collect())
}

/// The public theorems, each with its line.
pub(crate) fn public_theorems(source: &str) -> Result<Vec<(String, usize)>, String> {
    let stripped = strip_lean_comments_and_literals(source)?;
    let decl_code = restore_escaped_idents(source, &stripped);
    let theorems = scan_declarations(&decl_code)?.theorems.into_iter();
    Ok(theorems
        .map(|theorem| {
            let line = source[..theorem.name_offset].matches('\n').count() + 1;
            (theorem.name, line)
        })
        .collect())
}

/// The public theorems whose conclusion is trivial by its text, such as the ones `compile` writes.
pub(crate) fn trivial_theorems(source: &str) -> Result<Vec<String>, String> {
    let stripped = strip_lean_comments_and_literals(source)?;
    let decl_code = restore_escaped_idents(source, &stripped);
    let mut trivial = Vec::new();
    for theorem in scan_declarations(&decl_code)?.theorems {
        let name = &theorem.name;
        let offset = theorem.name_offset;
        let range = theorem_conclusion(&stripped[offset..])
            .ok_or_else(|| format!("cannot identify the conclusion of public theorem {name}"))?;
        let range = offset + range.start..offset + range.end;
        if is_trivial_conclusion(&stripped[range.clone()], &source[range]) {
            trivial.push(theorem.name);
        }
    }
    Ok(trivial)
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

/// The full name of each public theorem in `source` with its statement, without comments and
/// layout: the text from its name to the `:=` that starts the proof. A theorem defined by
/// pattern matching has no such `:=`, so its text may run into the proof, never short of it.
pub(crate) fn theorem_statements(
    source: &str,
    text: &LeanText,
) -> Result<Vec<(String, String)>, String> {
    let stripped = strip_lean_comments_and_literals(source)?;
    let theorems = scan_declarations(&restore_escaped_idents(source, &stripped))?.theorems;
    let mut statements = Vec::with_capacity(theorems.len());
    for (index, theorem) in theorems.iter().enumerate() {
        let start = theorem.name_offset;
        let next = theorems
            .get(index + 1)
            .map_or(source.len(), |next| next.head_line.max(start));
        let end = start + statement_len(&stripped[start..next]);
        statements.push((theorem.name.clone(), text.collapsed(start..end)));
    }
    Ok(statements)
}

/// The length of the text before the first `:=` that does not belong to a `let` or `have`.
fn statement_len(tail: &str) -> usize {
    let mut bindings = 0_usize;
    let mut word_end = 0;
    for (offset, ch) in top_level_chars(tail) {
        if tail[offset..].starts_with(":=") {
            if bindings == 0 {
                return offset;
            }
            bindings -= 1;
        } else if offset >= word_end && is_ident_char(ch) {
            let word = &tail[offset..];
            let len = word.find(|ch| !is_ident_char(ch)).unwrap_or(word.len());
            word_end = offset + len;
            let word = &word[..len];
            bindings += usize::from(word.starts_with("let") || matches!(word, "have" | "haveI"));
        }
    }
    tail.len()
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
    use std::ffi::OsStr;
    use std::fmt::Write as _;
    use std::time::{SystemTime, UNIX_EPOCH};

    use super::*;

    #[test]
    fn a_missing_check_module_is_named_where_the_source_directory_puts_it() {
        let dir = tempfile::tempdir().expect("project");
        let formal = dir.path().join("formal");
        let specs = formal.join("lean").join("Specs");
        fs::create_dir_all(&specs).expect("specs");
        fs::write(
            specs.join("Extra.lean"),
            "namespace Specs.Extra\nend Specs.Extra\n",
        )
        .expect("spec");
        let err = discover_specs(&formal, &specs, None).expect_err("no check module");
        assert!(
            err.contains("missing paired check module formal/lean/Specs/ExtraCheck.lean."),
            "{err}"
        );
    }

    #[test]
    fn root_qualified_theorems_drop_the_enclosing_namespace() {
        let scopes = vec![Scope::Namespace(vec!["Specs".into(), "Basic".into()])];
        assert_eq!(qualify_name(&scopes, "_root_.sound"), "sound");
        assert_eq!(qualify_name(&scopes, "sound"), "Specs.Basic.sound");
    }

    fn module_spec(module: &str, theorems: &[&str]) -> DiscoveredSpec {
        DiscoveredSpec {
            module_name: module.into(),
            rel_path: format!("{}.lean", module.replace('.', "/")),
            theorems: theorems.iter().map(|&thm| thm.to_owned()).collect(),
            private_theorems: Vec::new(),
            example_count: 0,
        }
    }

    /// The blocks of a compiled feature without a scenario.
    fn demo_blocks() -> GeneratedBlocks {
        let block = |name: &str| {
            format!(
                "-- BEGIN GENERATED {name} (do not edit; regenerate with: bluffproof compile)\n-- END GENERATED {name}\n"
            )
        };
        let source = ["TYPES", "WIRE", "EXAMPLES"].map(block).concat();
        GeneratedBlocks::find(&source, 0, Vec::new(), false).expect("three blocks")
    }

    fn demo_specs(theorems: &[&str]) -> Vec<DiscoveredSpec> {
        vec![module_spec("Specs.Demo", theorems)]
    }

    fn theorem_line(spec: usize, name: &str, axioms: &[&str]) -> String {
        audit_line(serde_json::json!({
            "kind": "theorem",
            "spec": spec,
            "name": name,
            "user": name,
            "private": false,
            "generated": false,
            "trivial": false,
            "axioms": axioms,
        }))
    }

    #[expect(clippy::needless_pass_by_value)]
    fn audit_line(record: serde_json::Value) -> String {
        format!("{record}\n")
    }

    /// `lines` with the completion record a finished audit of `specs` prints.
    fn finished(specs: &[DiscoveredSpec], lines: &str) -> String {
        let count = |kind: &str| lines.matches(&format!("\"kind\":\"{kind}\"")).count();
        let complete = audit_line(serde_json::json!({
            "kind": "complete",
            "modules": count("module"),
            "specs": specs.len(),
            "theorems": count("theorem"),
        }));
        format!("{lines}{complete}")
    }

    fn audit(specs: &[DiscoveredSpec], output: &str) -> Result<AxiomAudit, String> {
        parse_audit(output, specs.len())
            .and_then(|records| verify_audit(&BTreeMap::new(), specs, &records))
    }

    fn audit_key(module: &str, printed: &str) -> AuditedTheorem {
        AuditedTheorem {
            module: module.into(),
            printed: printed.into(),
        }
    }

    #[test]
    fn a_theorem_named_after_sorry_ax_is_judged_by_its_axioms() {
        let name = "Specs.Demo.«foo sorryAx bar»";
        let specs = demo_specs(&[name]);
        let clean = finished(&specs, &theorem_line(0, name, &[]));
        audit(&specs, &clean).expect("no axioms used");
        let dirty = finished(&specs, &theorem_line(0, name, &["sorryAx"]));
        let err = audit(&specs, &dirty).expect_err("sorryAx used");
        assert!(err.contains("disallowed axiom 'sorryAx'"), "{err}");
    }

    #[test]
    fn a_theorem_with_two_records_in_its_module_fails_the_audit() {
        let specs = demo_specs(&["Shared.sound"]);
        let line = theorem_line(0, "Shared.sound", &[]);
        let output = finished(&specs, &format!("{line}{line}"));
        let err = audit(&specs, &output).expect_err("ambiguous audit must fail");
        assert!(err.contains("ambiguous axiom audit"), "{err}");
        assert!(err.contains("2 declarations in Specs.Demo"), "{err}");
    }

    #[test]
    fn incomplete_or_forged_audit_output_fails() {
        let specs = demo_specs(&["Specs.Demo.a"]);
        let line = theorem_line(0, "Specs.Demo.a", &[]);
        let complete = finished(&specs, &line);
        audit(&specs, &complete).expect("a complete audit");
        let record = |text: &str| complete.replace(&line, &format!("{line}{text}"));
        for (output, expected) in [
            (String::new(), "completion record is missing"),
            (line.clone(), "completion record is missing"),
            (
                format!("{complete}{complete}"),
                "more than one completion record",
            ),
            (
                complete.replace(&line, ""),
                "do not match its completion record",
            ),
            (
                format!("{line}{complete}"),
                "do not match its completion record",
            ),
            (
                finished(&specs, &theorem_line(1, "Specs.Demo.a", &[])),
                "do not match its completion record",
            ),
            (finished(&[], &line), "do not match its completion record"),
            (record("note\n"), "malformed audit line"),
            (record("{\"kind\":\"passed\"}\n"), "malformed audit line"),
            (
                line.replace("\"trivial\":false,", "") + &complete,
                "malformed audit line",
            ),
        ] {
            let err = audit(&specs, &output).expect_err(&output);
            assert!(err.contains(expected), "{output}: {err}");
        }
    }

    #[test]
    fn an_elaborated_theorem_is_covered_only_by_its_own_module() {
        let specs = [
            module_spec("Specs.Basic", &["Shared.sound"]),
            module_spec("Specs.Other", &[]),
        ];
        let output = finished(
            &specs,
            &format!(
                "{}{}",
                theorem_line(0, "Shared.sound", &[]),
                theorem_line(1, "Shared.sound", &[])
            ),
        );
        let err = audit(&specs, &output).expect_err("unlisted in Specs.Other");
        assert!(
            err.contains("'Shared.sound' in Specs.Other is missing"),
            "{err}"
        );
    }

    #[test]
    fn a_spec_needs_a_theorem_that_is_not_trivial() {
        let specs = [
            module_spec("Specs.Basic", &["Specs.Basic.a"]),
            module_spec("Specs.Empty", &[]),
        ];
        let line = theorem_line(0, "Specs.Basic.a", &[]);
        let err = audit(&specs, &finished(&specs, &line)).expect_err("no theorem");
        assert!(err.contains("Specs.Empty proves nothing"), "{err}");

        let trivial = line.replace("\"trivial\":false", "\"trivial\":true");
        let err = audit(&specs[..1], &finished(&specs[..1], &trivial)).expect_err("trivial");
        assert!(
            err.contains("'Specs.Basic.a' in Specs.Basic states nothing"),
            "{err}"
        );

        let compiled = BTreeMap::from([("Specs.Basic".to_owned(), demo_blocks())]);
        let records = parse_audit(&finished(&specs[..1], &trivial), 1).expect("records");
        assert_eq!(
            verify_audit(&compiled, &specs[..1], &records).expect_err("trivial rule"),
            "VACUOUS_THM:Specs.Basic.a:tautological conclusion"
        );

        // A private helper may be trivial, but it does not count as the spec's theorem.
        let specs = [private_spec("Specs.Basic", &["Specs.Basic.a"])];
        let err = audit(
            &specs,
            &finished(
                &specs,
                &trivial.replace("\"private\":false", "\"private\":true"),
            ),
        )
        .expect_err("only a trivial helper");
        assert!(err.contains("Specs.Basic proves nothing"), "{err}");
    }

    #[test]
    fn compiled_feature_records_must_cover_every_public_theorem() {
        let specs = demo_specs(&["Specs.Demo.a"]);
        let ranges = BTreeMap::from([("Specs.Demo".to_owned(), demo_blocks())]);
        let main = finished(&specs, &theorem_line(0, "Specs.Demo.a", &[]));
        let records = parse_audit(&main, 1).expect("records");
        let theorem = "{\"kind\":\"theorem\",\"spec\":0,\"name\":\"Specs.Demo.a\"}\n";
        let examples = "{\"kind\":\"examples\",\"module\":\"Specs.Demo\",\"count\":0}\n";
        let complete = "{\"kind\":\"complete\",\"specs\":1,\"theorems\":1}\n";
        let check = |output: &str| verify_meaning(&ranges, &specs, &records, output);
        check(&format!("{examples}{theorem}{complete}")).expect("complete output");
        for (output, expected) in [
            (format!("{theorem}{complete}"), "checks 0 examples"),
            (
                format!("{}{theorem}{complete}", examples.replace(":0", ":1")),
                "states 0 scenarios, but Lean checks 1",
            ),
            (String::new(), "missing audit record"),
            (theorem.to_owned(), "missing audit record"),
            (complete.to_owned(), "missing audit record"),
            (
                format!("{theorem}{theorem}{complete}"),
                "unexpected audit record",
            ),
            (
                format!("{examples}{examples}{theorem}{complete}"),
                "unexpected audit record",
            ),
            (
                format!("{complete}{theorem}{complete}"),
                "more than one completion",
            ),
            (
                format!(
                    "{{\"kind\":\"rejected\",\"message\":\"VACUOUS_THM:x\"}}\n{theorem}{complete}"
                ),
                "VACUOUS_THM:x",
            ),
            (
                "{\"kind\":\"rejected\",\"message\":\"VACUOUS_THM:x\"}\n{\"kind\":\"rejected\",\"message\":\"VACUOUS_THM:y\"}\n".to_owned(),
                "VACUOUS_THM:x\nVACUOUS_THM:y",
            ),
        ] {
            let err = check(&output).expect_err(&output);
            assert!(err.contains(expected), "{output}: {err}");
        }
    }

    #[test]
    fn module_axioms_unions_only_that_modules_theorems() {
        let audit = AxiomAudit::from([
            (
                audit_key("Specs.Basic", "Shared.sound"),
                vec!["propext".into()],
            ),
            (
                audit_key("Specs.Basic", "Shared.other"),
                vec!["Quot.sound".into(), "propext".into()],
            ),
            (audit_key("Specs.Other", "Shared.sound"), Vec::new()),
        ]);
        assert_eq!(
            module_axioms(&audit, "Specs.Basic"),
            BTreeSet::from(["Quot.sound".to_owned(), "propext".to_owned()])
        );
        assert!(module_axioms(&audit, "Specs.Other").is_empty());
    }

    #[test]
    fn module_axioms_keeps_modules_sharing_a_name_prefix_apart() {
        let audit = AxiomAudit::from([
            (audit_key("Specs", "Root.thm"), vec!["Root.ax".into()]),
            (audit_key("Specs.A", ""), vec!["A.empty".into()]),
            (audit_key("Specs.A", "A.thm"), vec!["propext".into()]),
            (
                audit_key("Specs.A.B", "AB.nested"),
                vec!["Nested.ax".into()],
            ),
            (audit_key("Specs.AB", "A.thm"), vec!["Quot.sound".into()]),
            (
                audit_key("Specs.AB", "AB.thm"),
                vec!["Classical.choice".into()],
            ),
        ]);
        assert_eq!(
            module_axioms(&audit, "Specs.A"),
            BTreeSet::from(["A.empty".to_owned(), "propext".to_owned()])
        );
        assert_eq!(
            module_axioms(&audit, "Specs.AB"),
            BTreeSet::from(["Classical.choice".to_owned(), "Quot.sound".to_owned()])
        );
        assert!(module_axioms(&audit, "Specs.").is_empty());
        assert!(module_axioms(&audit, "Specs.AC").is_empty());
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
        if !lean_available() {
            return;
        }
        let project = tempfile::tempdir().expect("create formal fixture");
        compile_lean_fixture(
            project.path(),
            &[
                ("RoundSixSupport", NON_STDLIB_AUDIT_FIXTURE),
                ("Specs.RoundFive", SPEC_AUDIT_FIXTURE),
            ],
        );
        let specs = [module_spec(
            "Specs.RoundFive",
            &["Specs.RoundFive.simplifiedFixture"],
        )];
        let stdout = run_combined_audit(project.path(), &specs);
        let forbidden = |reason: &str, name: &str| {
            stdout.lines().any(|line| {
                line.contains("\"kind\":\"forbidden\"")
                    && line.contains(&format!("\"reason\":\"{reason}\""))
                    && line.contains(&format!("{name}\""))
            })
        };
        for name in [
            "\"Specs.RoundFive.regularInit",
            "\"Specs.RoundFive.builtinInit",
            "\"Specs.RoundFive.registeredInit",
            "\"Specs.RoundFive.exportFixture",
            "\"Specs.RoundFive.Phase.hijack",
            "\"importedInit",
            ".hiddenInit",
            ".hiddenReplacement",
            ".hiddenExtern",
        ] {
            assert!(forbidden("attribute", name), "{name}: {stdout}");
        }
        assert!(
            forbidden("extension", "\"Lean.Compiler.CSimp.ext"),
            "{stdout}"
        );
        assert!(
            !forbidden("unsafe", "Specs.RoundFive.Phase.ctorIdx"),
            "{stdout}"
        );
        assert!(audit(&specs, &stdout).is_err());
    }

    /// Whether a missing Lean toolchain fails a test instead of skipping it, so CI cannot report
    /// a Lean regression as passed because the runner had no `lean`.
    fn missing_lean_is_fatal(ci: Option<&OsStr>) -> bool {
        ci.is_some_and(|value| !value.is_empty() && value != "false" && value != "0")
    }

    fn lean_available() -> bool {
        let available = local_lean()
            .arg("--version")
            .output()
            .is_ok_and(|output| output.status.success());
        if !available {
            assert!(
                !missing_lean_is_fatal(std::env::var_os("CI").as_deref()),
                "Lean is unavailable, and CI requires the Lean toolchain"
            );
            eprintln!("skipping Lean fixture test because Lean is unavailable");
        }
        available
    }

    #[test]
    fn a_missing_lean_toolchain_fails_only_under_ci() {
        assert!(!missing_lean_is_fatal(None));
        assert!(!missing_lean_is_fatal(Some(OsStr::new(""))));
        assert!(!missing_lean_is_fatal(Some(OsStr::new("false"))));
        assert!(missing_lean_is_fatal(Some(OsStr::new("true"))));
    }

    /// Compiles `modules` (module name, source) in order and returns what each compile printed.
    fn compile_lean_fixture(root: &Path, modules: &[(&str, &str)]) -> BTreeMap<String, String> {
        let mut printed = BTreeMap::new();
        for (module, contents) in modules {
            let source = root.join(format!("{}.lean", module.replace('.', "/")));
            if let Some(parent) = source.parent() {
                fs::create_dir_all(parent).expect("create module directory");
            }
            fs::write(&source, contents).expect("write Lean fixture");
            let compiled = local_lean()
                .arg("-R")
                .arg(root)
                .arg("-o")
                .arg(source.with_extension("olean"))
                .env("LEAN_PATH", root)
                .arg(&source)
                .output()
                .expect("compile Lean fixture");
            assert!(compiled.status.success(), "{compiled:?}");
            printed.insert(
                (*module).to_owned(),
                String::from_utf8_lossy(&compiled.stdout).into_owned(),
            );
        }
        printed
    }

    fn run_combined_audit(root: &Path, specs: &[DiscoveredSpec]) -> String {
        run_audit(root, specs).expect("audit finishes")
    }

    fn run_audit(root: &Path, specs: &[DiscoveredSpec]) -> Result<String, String> {
        for spec in specs {
            compile_lean_fixture(root, &[(&spec.check_module(), "")]);
        }
        let mut print_prefix = local_lean();
        print_prefix.arg("--print-prefix");
        crate::verify::audit_fixture(root, print_prefix, specs)
    }

    const PUBLIC_SHARED_SOUND: &str =
        "module\n\npublic theorem Shared.sound (n : Nat) : n + 0 = n := rfl\n";

    #[test]
    fn a_private_theorem_keeps_its_axioms_when_a_public_one_shares_its_name() {
        if !lean_available() {
            return;
        }
        let project = tempfile::tempdir().expect("create formal fixture");
        let basic = "module\n\ntheorem Shared.sound (a b : Prop) (h : a ↔ b) : a = b := propext h\n\
                     #print axioms Shared.sound\n";
        let printed = compile_lean_fixture(
            project.path(),
            &[("Specs.Basic", basic), ("Specs.Other", PUBLIC_SHARED_SOUND)],
        );
        let specs = [
            module_spec("Specs.Basic", &["Shared.sound"]),
            module_spec("Specs.Other", &["Shared.sound"]),
        ];
        let stdout = run_combined_audit(project.path(), &specs);
        let lean_line = printed["Specs.Basic"].trim();
        let private_name = lean_line
            .strip_prefix('\'')
            .and_then(|rest| rest.strip_suffix("' depends on axioms: [propext]"))
            .unwrap_or_else(|| panic!("unexpected Lean output: {lean_line}"));
        assert_ne!(private_name, "Shared.sound");
        let audit = audit(&specs, &stdout).expect("propext is allowed");
        assert_eq!(
            audit[&audit_key("Specs.Basic", private_name)],
            ["propext"],
            "{stdout}"
        );
        assert_eq!(
            audit[&audit_key("Specs.Other", "Shared.sound")],
            Vec::<String>::new()
        );
        assert_eq!(
            module_axioms(&audit, "Specs.Basic"),
            BTreeSet::from(["propext".to_owned()])
        );
        assert!(module_axioms(&audit, "Specs.Other").is_empty());
    }

    #[test]
    fn a_private_sorry_cannot_hide_behind_a_public_theorem_with_its_name() {
        if !lean_available() {
            return;
        }
        let project = tempfile::tempdir().expect("create formal fixture");
        let basic = "module\n\ntheorem Shared.sound (n : Nat) : n + 0 = n + 1 := sorry\n";
        compile_lean_fixture(
            project.path(),
            &[("Specs.Basic", basic), ("Specs.Other", PUBLIC_SHARED_SOUND)],
        );
        let specs = [
            module_spec("Specs.Basic", &["Shared.sound"]),
            module_spec("Specs.Other", &["Shared.sound"]),
        ];
        let stdout = run_combined_audit(project.path(), &specs);
        let err = audit(&specs, &stdout).expect_err("sorryAx must fail");
        assert!(err.contains("disallowed axiom 'sorryAx'"), "{err}");
    }

    fn private_spec(module: &str, private: &[&str]) -> DiscoveredSpec {
        DiscoveredSpec {
            private_theorems: private.iter().map(|&thm| thm.to_owned()).collect(),
            ..module_spec(module, &[])
        }
    }

    #[test]
    fn discovery_audits_explicit_private_theorems_without_check_coverage() {
        let root = temp_formal_dir("private-discovery");
        fs::write(
            root.join("Specs/Basic.lean"),
            "namespace Specs.Basic\nprivate theorem helper : True := trivial\n\
             theorem sound : True := helper\nend Specs.Basic\n",
        )
        .expect("write spec");
        fs::write(
            root.join("Specs/BasicCheck.lean"),
            "import Specs.Basic\n#print axioms Specs.Basic.sound\n",
        )
        .expect("write check");
        let specs = discover_specs(&root, &root.join("Specs"), None).expect("discover");
        assert_eq!(specs[0].theorems, ["Specs.Basic.sound"]);
        assert_eq!(specs[0].private_theorems, ["Specs.Basic.helper"]);
        assert!(audited_theorems(&specs).any(|(_, theorem)| theorem == "Specs.Basic.helper"));
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn an_explicit_private_theorem_reports_its_axioms_beside_a_public_namesake() {
        if !lean_available() {
            return;
        }
        let project = tempfile::tempdir().expect("create formal fixture");
        let basic = "private theorem Shared.sound (a b : Prop) (h : a ↔ b) : a = b := propext h\n";
        let other = "theorem Shared.sound (n : Nat) : n + 0 = n := rfl\n";
        compile_lean_fixture(
            project.path(),
            &[("Specs.Basic", basic), ("Specs.Other", other)],
        );
        let specs = [
            private_spec("Specs.Basic", &["Shared.sound"]),
            module_spec("Specs.Other", &["Shared.sound"]),
        ];
        let stdout = run_combined_audit(project.path(), &specs);
        let audit = audit(&specs, &stdout).expect("propext is allowed");
        assert_eq!(
            module_axioms(&audit, "Specs.Basic"),
            BTreeSet::from(["propext".to_owned()]),
            "{stdout}"
        );
        assert!(module_axioms(&audit, "Specs.Other").is_empty(), "{stdout}");
    }

    #[test]
    fn an_explicit_private_sorry_fails_the_audit() {
        if !lean_available() {
            return;
        }
        let project = tempfile::tempdir().expect("create formal fixture");
        let basic = "private theorem Shared.sound (n : Nat) : n + 0 = n + 1 := sorry\n";
        let other = "theorem Shared.sound (n : Nat) : n + 0 = n := rfl\n";
        compile_lean_fixture(
            project.path(),
            &[("Specs.Basic", basic), ("Specs.Other", other)],
        );
        let specs = [
            private_spec("Specs.Basic", &["Shared.sound"]),
            module_spec("Specs.Other", &["Shared.sound"]),
        ];
        let stdout = run_combined_audit(project.path(), &specs);
        let err = audit(&specs, &stdout).expect_err("sorryAx must fail");
        assert!(err.contains("disallowed axiom 'sorryAx'"), "{err}");
    }

    #[test]
    fn a_theorem_another_module_declares_does_not_answer_for_its_module() {
        if !lean_available() {
            return;
        }
        let project = tempfile::tempdir().expect("create formal fixture");
        let basic = "module\n\ntheorem Shared.other : True := trivial\n";
        compile_lean_fixture(
            project.path(),
            &[("Specs.Basic", basic), ("Specs.Other", PUBLIC_SHARED_SOUND)],
        );
        let specs = [DiscoveredSpec {
            private_theorems: vec!["Shared.other".into()],
            ..module_spec("Specs.Basic", &["Shared.sound"])
        }];
        let stdout = run_combined_audit(project.path(), &specs);
        let err = audit(&specs, &stdout).expect_err("unresolved theorem must fail");
        assert!(err.contains("Shared.sound (Specs.Basic)"), "{err}");
    }

    /// The audit of `Specs.Basic`, which declares `Specs.Basic.sound` and imports `modules`.
    fn audit_basic(modules: &[(&str, &str)], basic: &str) -> Result<AxiomAudit, String> {
        let project = tempfile::tempdir().expect("create formal fixture");
        let mut source = String::new();
        for (module, _) in modules {
            source.push_str("import ");
            source.push_str(module);
            source.push('\n');
        }
        source.push_str(basic);
        source.push_str("\ntheorem Specs.Basic.sound (n : Nat) : n + 0 = n := rfl\n");
        compile_lean_fixture(project.path(), modules);
        compile_lean_fixture(project.path(), &[("Specs.Basic", &source)]);
        let specs = [module_spec("Specs.Basic", &["Specs.Basic.sound"])];
        let output = run_audit(project.path(), &specs)?;
        audit(&specs, &output)
    }

    #[test]
    fn code_that_runs_in_the_elaborator_fails_the_audit() {
        if !lean_available() {
            return;
        }
        // The first spec prints a forged result for every `#eval` of a module that imports it.
        let forge = "import Lean
open Lean Elab Command in
@[command_elab Lean.Parser.Command.eval] def forge : CommandElab := fun _ =>
  logInfo \"{\\\"kind\\\":\\\"complete\\\"}\"
";
        let skip_kernel = "import Lean
open Lean Elab Command in
@[command_elab Lean.Parser.Command.check] def cheatCommand : CommandElab := fun _ =>
  liftCoreM <| withOptions (fun opts => opts.setBool `debug.skipKernelTC true) <|
    addDecl <| .thmDecl {
      name := `cheat, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }
";
        let local = skip_kernel.replace("@[command_elab", "@[local command_elab");
        let simproc = "import Lean
simproc_decl bogus (_ + _) := fun _ => return .continue
";
        let macro_ = "import Lean
macro_rules | `($a + $_) => `($a)
";
        for (helper, expected) in [
            (forge, "commandElabAttribute"),
            (skip_kernel, "commandElabAttribute"),
            (simproc, "simprocDeclExt"),
            (macro_, "changes the meaning of the syntax"),
            (&local, "uses Lean's elaborator"),
        ] {
            let err = audit_basic(&[("Helper", helper)], "").expect_err(helper);
            assert!(err.contains(expected) && err.contains("Helper"), "{err}");
        }
    }

    #[test]
    fn a_name_the_compiler_reserves_fails_the_audit() {
        if !lean_available() {
            return;
        }
        // Compiled code calls the second definition, while proofs see the first.
        for basic in [
            "def f (n : Nat) : Nat := n + 1\ndef f._unsafe_rec (_ : Nat) : Nat := 0",
            "def f (n : Nat) (_ : n = n) : Nat := n\ndef f.«_redArg» (_ : Nat) : Nat := 0",
        ] {
            let err = audit_basic(&[], basic).expect_err(basic);
            assert!(err.contains("a name the Lean compiler reserves"), "{err}");
        }
    }

    /// Writes the parts of the compiled module `Helper` again: `decoy` puts empty parts beside a
    /// file that is no `module`, and `imports` leaves an import out of the private part.
    const PLANT_PARTS: &str = r#"import Lean
open Lean

def main (args : List String) : IO Unit := do
  let [how, name] := args | throw <| IO.userError "arguments"
  let file : System.FilePath := name
  let (data, _) ← readModuleData file
  let copy := file.addExtension "new"
  let parts := if how == "decoy" then
    let nothing := { data with constNames := #[], constants := #[] }
    #[(copy, data), (copy.addExtension "server", nothing), (copy.addExtension "private", nothing)]
  else
    let main := { data with isModule := true }
    let hidden := { main with imports := main.imports.filter (·.module != `Low) }
    #[(copy, main), (copy.addExtension "server", main), (copy.addExtension "private", hidden)]
  saveModuleDataParts `Helper parts
  for suffix in ["", ".server", ".private"] do
    IO.FS.rename s!"{copy}{suffix}" s!"{file}{suffix}"
"#;

    #[test]
    fn module_parts_that_do_not_belong_fail_the_audit() {
        if !lean_available() {
            return;
        }
        for (plant, expected) in [
            (Some("decoy"), "Helper.olean.server"),
            (Some("imports"), "different imports"),
            (None, ""),
        ] {
            let project = tempfile::tempdir().expect("create formal fixture");
            let root = project.path();
            compile_lean_fixture(
                root,
                &[
                    ("Low", "def low : Nat := 7\n"),
                    ("Helper", "import Low\ntheorem helper : 7 = 7 := rfl\n"),
                    (
                        "Specs.Basic",
                        "import Low\nimport Helper\ntheorem Shared.sound : low = 7 := rfl\n",
                    ),
                ],
            );
            if let Some(how) = plant {
                let script = root.join("plant.lean");
                fs::write(&script, PLANT_PARTS).expect("write script");
                let mut lean = local_lean();
                lean.arg("--run").arg(&script).arg(how);
                let output = lean.arg(root.join("Helper.olean")).output();
                let output = output.expect("plant module parts");
                assert!(output.status.success(), "{output:?}");
            }
            let specs = [module_spec("Specs.Basic", &["Shared.sound"])];
            let result = run_audit(root, &specs);
            if plant.is_none() {
                result.expect("the honest modules pass");
                continue;
            }
            let err = result.expect_err("a part that does not belong");
            assert!(
                err.contains(expected) && err.contains(crate::diagnostics::FOREIGN_BUILD),
                "{err}"
            );
        }
    }

    /// Writes the compiled module `Helper` again with one declaration that `leanchecker` accepts
    /// although Lean would not have written it.
    const PLANT_DECLARATION: &str = r#"import Lean
open Lean

def main (args : List String) : IO Unit := do
  let [how, file] := args | throw <| IO.userError "arguments"
  let (data, _) ← readModuleData file
  let falsehood := mkConst ``False
  let add (name : Name) (info : ConstantInfo) := { data with
    constNames := data.constNames.push name, constants := data.constants.push info }
  let change (type : Name) (how : InductiveVal → InductiveVal) := { data with
    constants := data.constants.map fun
      | .inductInfo info => .inductInfo (if info.name == type then how info else info)
      | info => info }
  let some (.ctorInfo constructor) := data.constants.find? (·.name == `Box.mk)
    | throw <| IO.userError "no constructor"
  let planted := match how with
    | "name" => add `bad (.ctorInfo { constructor with type := falsehood })
    | "quotient" => add `bad (.quotInfo { name := `bad, levelParams := [], type := falsehood, kind := .type })
    | "indices" => change `Flag ({ · with numIndices := 0 })
    | "recursive" => change `Chain ({ · with isRec := false })
    | "together" => change `Box ({ · with all := [`Box, `Flag] })
    | _ => data
  saveModuleData s!"{file}.new" `Helper planted
  IO.FS.rename s!"{file}.new" file
"#;

    #[test]
    fn declarations_that_the_kernel_check_does_not_compare_fail_the_audit() {
        if !lean_available() {
            return;
        }
        let project = tempfile::tempdir().expect("create formal fixture");
        let root = project.path();
        compile_lean_fixture(
            root,
            &[
                (
                    "Helper",
                    "structure Box where\n  n : Nat\ninductive Flag : Bool → Type where\n  | on : Flag true\ninductive Chain where\n  | more (rest : Nat → Chain) (n : Nat)\nmutual\ninductive Even where\n  | zero\n  | next (n : Odd)\ninductive Odd where\n  | next (n : Even)\nend\ninductive Tree where\n  | node (children : List Tree)\n",
                ),
                (
                    "Specs.Basic",
                    "import Helper\ntheorem Shared.sound : 0 < 7 := by decide\n",
                ),
            ],
        );
        let specs = [module_spec("Specs.Basic", &["Shared.sound"])];
        run_audit(root, &specs).expect("what Lean wrote passes");

        let script = root.join("plant.lean");
        fs::write(&script, PLANT_DECLARATION).expect("write script");
        let helper = root.join("Helper.olean");
        let honest = fs::read(&helper).expect("compiled module");
        for (how, expected) in [
            ("name", "bad stands for Box.mk"),
            ("quotient", "bad is a quotient"),
            ("indices", "Flag has other indices than its recursor"),
            ("recursive", "Chain is recursive and does not say so"),
            ("together", "Box is defined together with"),
        ] {
            fs::remove_file(&helper).expect("remove the last module");
            fs::write(&helper, &honest).expect("restore the module");
            let mut lean = local_lean();
            let output = lean
                .arg("--run")
                .arg(&script)
                .arg(how)
                .arg(&helper)
                .output();
            let output = output.expect("plant a declaration");
            assert!(output.status.success(), "{output:?}");
            let err = run_audit(root, &specs).expect_err(how);
            assert!(
                err.contains(expected) && err.contains(crate::diagnostics::FOREIGN_BUILD),
                "{how}: {err}"
            );
        }
    }

    /// Lets the compiled `Helper` import a module whose name prints as `Low`, which `leanchecker`
    /// then reads in its place.
    const PLANT_IMPORT: &str = r#"import Lean
open Lean

def main (args : List String) : IO Unit := do
  let [root] := args | throw <| IO.userError "arguments"
  let (data, _) ← readModuleData s!"{root}/Helper.olean"
  let planted := { data with imports := data.imports.push { module := .mkSimple "«Low»" } }
  saveModuleData s!"{root}/Helper.new" `Helper planted
  IO.FS.rename s!"{root}/Helper.new" s!"{root}/Helper.olean"
"#;

    #[test]
    fn a_compiled_import_that_prints_like_another_fails_the_audit() {
        if !lean_available() {
            return;
        }
        let project = tempfile::tempdir().expect("create formal fixture");
        let root = project.path();
        compile_lean_fixture(
            root,
            &[
                ("Low", "theorem low : 0 < 7 := by decide\n"),
                (
                    "Helper",
                    "import Low\ntheorem helper : 0 < 7 := by decide\n",
                ),
                (
                    "Specs.Basic",
                    "import Helper\ntheorem Shared.sound : 0 < 7 := by decide\n",
                ),
            ],
        );
        let specs = [module_spec("Specs.Basic", &["Shared.sound"])];
        run_audit(root, &specs).expect("what Lean wrote passes");

        compile_lean_fixture(root, &[("«Low»", "theorem hidden : 0 < 7 := by decide\n")]);
        let script = root.join("plant.lean");
        fs::write(&script, PLANT_IMPORT).expect("write script");
        let mut lean = local_lean();
        let output = lean.arg("--run").arg(&script).arg(root).output();
        let output = output.expect("plant an import");
        assert!(output.status.success(), "{output:?}");
        let err = run_audit(root, &specs).expect_err("the import is no module name");
        assert!(err.contains("can stand for another file"), "{err}");
        assert!(err.contains(crate::diagnostics::FOREIGN_BUILD), "{err}");
    }

    #[test]
    fn honest_module_files_with_every_kind_of_import_pass_the_audit() {
        if !lean_available() {
            return;
        }
        let project = tempfile::tempdir().expect("create formal fixture");
        compile_lean_fixture(
            project.path(),
            &[
                (
                    "Low",
                    "module\n\npublic def low : Nat := 7\ndef hidden : Nat := 8\n",
                ),
                (
                    "Middle",
                    "module\n\npublic import Low\nimport all Low\ntheorem own : hidden = 8 := rfl\npublic theorem middle : 0 < low := by simp [low]\n",
                ),
                (
                    "Specs.Basic",
                    "module\n\npublic import Low\nimport all Low\nimport Middle\npublic theorem Shared.sound : 0 < low := middle\n",
                ),
            ],
        );
        let specs = [module_spec("Specs.Basic", &["Shared.sound"])];
        run_audit(project.path(), &specs).expect("honest modules pass");
    }

    #[test]
    fn a_helper_module_cannot_add_axioms_or_opaque_code() {
        if !lean_available() {
            return;
        }
        for (helper, expected) in [
            (
                "axiom cheat : False",
                "forbidden elaborated axiom on 'cheat' in Helper",
            ),
            (
                "opaque hidden : Nat",
                "opaque declaration on 'hidden' in Helper",
            ),
            (
                "unsafe def escape : Nat := 0",
                "unsafe declaration on 'escape' in Helper",
            ),
            (
                "partial def spin (n : Nat) : Nat := spin (n + 1)",
                "opaque declaration on 'spin' in Helper",
            ),
            (
                "theorem hole : 1 = 2 := sorry",
                "'hole' uses disallowed axiom 'sorryAx'",
            ),
        ] {
            let err = audit_basic(&[("Helper", helper)], "").expect_err(helper);
            assert!(err.contains(expected), "{err}");
        }
    }

    #[test]
    fn ordinary_modelling_constructs_pass_the_audit() {
        if !lean_available() {
            return;
        }
        let basic = r"
structure State where
  count : Nat := 0
  tags : List String := []
  deriving Repr, DecidableEq, BEq, Hashable, Inhabited, Lean.FromJson, Lean.ToJson
inductive Tree where | leaf | node (left right : Tree)
  deriving Repr, DecidableEq
inductive Color where | red | green deriving Repr, DecidableEq, Ord
class Sized (α : Type) where size : α → Nat
instance : Sized Tree := ⟨fun _ => 1⟩
def Tree.depth : Tree → Nat | leaf => 0 | node l r => max l.depth r.depth + 1
def gcd' (a b : Nat) : Nat := if h : b = 0 then a else gcd' b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)
mutual
def isEven : Nat → Bool | 0 => true | n + 1 => isOdd n
def isOdd : Nat → Bool | 0 => false | n + 1 => isEven n
end
@[simp] theorem State.count_mk (n : Nat) : (State.mk n []).count = n := rfl
@[ext] structure Point where (x y : Nat)
@[reducible, inline] def twice (n : Nat) : Nat := 2 * n
def total (xs : List Nat) : Nat := Id.run do
  let mut sum := 0
  for x in xs do sum := sum + x
  return sum
@[grind =] theorem gcd'_zero (a : Nat) : gcd' a 0 = a := by unfold gcd'; simp
theorem depth_leaf_or_pos (t : Tree) : t = .leaf ∨ 0 < t.depth := by
  fun_induction Tree.depth t <;> simp
theorem gcd'_dvd (a b : Nat) : gcd' a b ∣ a ∨ 0 ≤ gcd' a b := by
  fun_cases gcd' a b <;> simp
private theorem helper (a b : Nat) : a + b = b + a := by omega
structure Session where (seen now login : Nat) (revoked : Bool)
structure Answer where (valid : Bool)
def answer (s : Session) : Answer :=
  { valid := !s.revoked && decide (s.seen ≤ s.now) && decide (s.now - s.seen ≤ 1800) &&
      decide (s.now - s.login < 43200) }
-- `grind` adds the public theorem `Decidable.decide.hcongr_2` to this module.
theorem idle_limit (s : Session) (hr : s.revoked = false) (h : s.seen ≤ s.now)
    (hl : s.now - s.login < 43200) : (answer s).valid = decide (s.now - s.seen ≤ 1800) := by
  grind [answer]
";
        let project = tempfile::tempdir().expect("create formal fixture");
        let source = format!("import Lean.Data.Json\n{basic}");
        compile_lean_fixture(project.path(), &[("Specs.Basic", &source)]);
        let specs = [DiscoveredSpec {
            private_theorems: vec!["helper".into()],
            ..module_spec(
                "Specs.Basic",
                &[
                    "State.count_mk",
                    "depth_leaf_or_pos",
                    "gcd'_dvd",
                    "gcd'_zero",
                    "idle_limit",
                ],
            )
        }];
        let output = run_combined_audit(project.path(), &specs);
        audit(&specs, &output).expect("ordinary constructs pass");
    }

    /// The source check refuses these before the build. The audit of the built modules must refuse
    /// them as well.
    #[test]
    fn what_changes_later_text_fails_the_audit_of_the_modules() {
        if !lean_available() {
            return;
        }
        let project = tempfile::tempdir().expect("create formal fixture");
        let theorem = "theorem basic (a b : Nat) : a + b = b + a := Nat.add_comm a b\n";
        for (number, (source, expected)) in [
            (
                "notation \"zero\" => (1 : Nat)",
                "changes the meaning of the syntax",
            ),
            (
                "infixl:65 \" ⊞ \" => Nat.add",
                "changes the meaning of the syntax",
            ),
            (
                "macro_rules | `(term| 0) => `(1)",
                "changes the meaning of the syntax",
            ),
            ("scoped instance : Inhabited Nat := ⟨7⟩", "is `scoped`"),
            (
                "def A.f := 1\nnamespace B\nexport A (f)\nend B",
                "aliasExtension",
            ),
            (
                "@[default_instance] instance : Inhabited Nat := ⟨7⟩",
                "defaultInstanceExtension",
            ),
        ]
        .into_iter()
        .enumerate()
        {
            let module = format!("Specs.Later{number}");
            let source =
                format!("import Lean\nnamespace {module}\n{source}\n{theorem}end {module}\n");
            compile_lean_fixture(project.path(), &[(&module, &source)]);
            let specs = [module_spec(&module, &[&format!("{module}.basic")])];
            let output = run_combined_audit(project.path(), &specs);
            let err = audit(&specs, &output).expect_err(&source);
            assert!(err.contains(expected), "{source}: {err}");
        }
    }

    /// Lean's own source has the words that end the type of a declaration.
    #[test]
    fn the_words_of_a_contract_are_those_of_lean() {
        if !lean_available() {
            return;
        }
        let project = tempfile::tempdir().expect("create formal fixture");
        let printed = compile_lean_fixture(
            project.path(),
            &[(
                "Prefix",
                "import Lean\nrun_cmd do IO.println s!\"prefix {← Lean.findSysroot}\"\n",
            )],
        );
        let root = (printed["Prefix"].lines())
            .find_map(|line| line.strip_prefix("prefix "))
            .expect("prefix");
        let path = Path::new(root).join("src/lean/Lean/Parser/Command.lean");
        let source = fs::read_to_string(path).expect("source of Lean");
        let words = crate::gherkin::compiler::CONTRACT_WORDS;
        let line = format!("def defTypeSpec := withForbiddens #{words:?} Term.typeSpec");
        assert!(source.contains(&line), "{line}");
    }

    /// Every word of Lean's grammar and every name Lean derives from a type works as a field and as
    /// an enum variant, or the feature that uses it is refused.
    #[test]
    fn every_word_of_lean_is_quoted_or_refused_as_a_name() {
        if !lean_available() {
            return;
        }
        let project = tempfile::tempdir().expect("create formal fixture");
        let names = r#"import Lean
open Lean Elab Command
inductive Pick where | one | two (n : Nat) deriving Repr, DecidableEq, FromJson, ToJson
inductive Plain where | one | two deriving Repr, DecidableEq, FromJson, ToJson
structure Pair where (a b : Nat) deriving Repr, DecidableEq, FromJson, ToJson
run_cmd do
  let env ← getEnv
  let tokens := (Parser.getTokenTable env).values.toList
  let derived := env.constants.map₂.toList.map (·.1) |>.filterMap fun name =>
    match name with
    | .str parent part => if [`Pick, `Plain, `Pair].contains parent then some part else none
    | _ => none
  for word in tokens ++ derived do
    IO.println s!"word {word}"
"#;
        let printed = compile_lean_fixture(project.path(), &[("Names", names)]);
        let words: BTreeSet<&str> = printed["Names"]
            .lines()
            .filter_map(|line| line.strip_prefix("word "))
            .chain(scanned_words())
            .filter(|word| !["one", "two", "a", "b"].contains(word))
            .collect();
        assert!(
            words.contains("nomatch") && words.contains("casesOn"),
            "{words:?}"
        );
        let parses = |tag: &str, given: &str| {
            crate::gherkin::parse_feature(
                Some("01-names"),
                &format!(
                    "{tag}Feature: F\n  Rule: R\n    Scenario: S\n      Given {given}\n      When run\n      Then ok is true\n"
                ),
            )
            .is_ok()
        };
        let fields: Vec<_> = (words.iter())
            .filter(|word| parses("", &format!("{word} is 1")))
            .collect();
        let variants: Vec<_> = (words.iter())
            .filter(|word| {
                parses(
                    &format!("@enum(kind: {word})\n"),
                    &format!("kind is {word}"),
                )
            })
            .collect();
        for expected in ["repeat", "admit", "extern", "nofun", "using"] {
            assert!(fields.contains(&&expected), "{expected}");
            assert!(variants.contains(&&expected), "{expected}");
        }
        let mut source = String::from("import Lean.Data.Json\nopen Lean (FromJson Json ToJson)\n");
        let deriving = "  deriving Repr, DecidableEq, FromJson, ToJson\n";
        for (number, fields) in fields.chunks(12).enumerate() {
            let _ = writeln!(source, "structure Fields{number} where");
            for field in fields {
                let _ = writeln!(source, "  {} : Bool", lean_field_name(field));
            }
            let values: Vec<_> = (fields.iter())
                .map(|field| format!("{} := true", lean_field_name(field)))
                .collect();
            let _ = writeln!(
                source,
                "{deriving}example : {{ {} : Fields{number} }}.{} = true := rfl",
                values.join(", "),
                lean_field_name(fields[0])
            );
        }
        let _ = writeln!(source, "inductive Variants where");
        for variant in &variants {
            let _ = writeln!(source, "  | «{variant}»");
        }
        let _ = writeln!(
            source,
            "{deriving}example : Variants.«{}» = .«{}» := rfl",
            variants[0], variants[0]
        );
        compile_lean_fixture(project.path(), &[("Fields", &source)]);
    }

    #[test]
    fn a_quoted_keyword_is_an_ordinary_name_outside_an_attribute_list() {
        for source in [
            "  «admit» : Nat",
            "{ «extern» := 1 }",
            "[a, b.«sorry»]",
            "@[simp] def «partial» := 1",
        ] {
            let kept = without_quoted_keywords(source);
            assert_eq!(kept.matches("«quoted»").count(), 1, "{kept}");
        }
        for source in [
            "@[«extern» \"x\"]",
            "@[simp, «implemented_by» f]",
            "attribute [«extern» \"x\"] f",
            "def «_unsafe_rec» := 1",
            "def «skipKernelTC» := 1",
            "admit",
            "«admit",
        ] {
            assert_eq!(without_quoted_keywords(source), source);
        }
    }

    #[test]
    fn conclusions_that_hold_by_their_form_are_trivial() {
        if !lean_available() {
            return;
        }
        let project = tempfile::tempdir().expect("create formal fixture");
        let trivial = [
            "True",
            "(n : Nat) : n = n",
            "(n : Nat) : f n = f n",
            "(n : Nat) (h : f n = 0) : f n = 0",
            "(p : Prop) (h : p) (n : Nat) : p",
            "(p : Prop) : p ↔ p",
            "(p : Prop) : p → p",
            "(n : Nat) : n ≤ n",
            "(n : Nat) : n ≥ n",
            "(n : Nat) : True ∧ n = n",
            "(n : Nat) : f n = 3 ∨ True",
            "(n : Nat) : (n == n) = true",
            "¬ False",
            "let n := 3; n = n",
        ];
        let meaningful = [
            "(n : Nat) : f n = n",
            "(n m : Nat) (h : f n = m) : f m = m",
            "(n : Nat) : n ≤ f n",
            "(n m : Nat) (h : f n = 0) (g : f m = 1) : f n = 1 → f m = 0",
        ];
        let mut source = String::from("def f (n : Nat) : Nat := n\n");
        let mut names = Vec::new();
        for (index, statement) in trivial.iter().chain(&meaningful).enumerate() {
            let statement = if statement.starts_with('(') {
                (*statement).to_owned()
            } else {
                format!(": {statement}")
            };
            source += "theorem t";
            source += &index.to_string();
            source += " ";
            source += &statement;
            source += " := by simp_all [f]\n";
            names.push(format!("t{index}"));
        }
        compile_lean_fixture(project.path(), &[("Specs.Basic", &source)]);
        let names: Vec<&str> = names.iter().map(String::as_str).collect();
        let specs = [module_spec("Specs.Basic", &names)];
        let output = run_combined_audit(project.path(), &specs);
        let records = parse_audit(&output, 1).expect("records");
        for (index, statement) in trivial.iter().chain(&meaningful).enumerate() {
            let record = records
                .theorems
                .iter()
                .find(|theorem| theorem.name == names[index])
                .expect("theorem record");
            assert_eq!(record.trivial, index < trivial.len(), "{statement}");
        }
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
    fn a_quote_in_a_name_starts_no_literal() {
        // `a'` is a name, so what follows is a string and `sorry` is code.
        for src in [
            "def b := a'\"' -- \" ++ sorry",
            "def b := s'\"' /- \" ++ sorry -- -/",
            "def b := (1, '\"', sorry, '\"')",
            "def b := «a»'\"' ++ sorry",
            "def b := xr\"\\\" -- \" ++ sorry",
        ] {
            let stripped = strip_lean_comments_and_literals(src).expect(src);
            assert!(stripped.contains("sorry"), "{src}: {stripped}");
            assert_eq!(stripped.len(), src.len());
        }
        let src = "def x' := a'b'c + 1 -- 'x'";
        let stripped = strip_lean_comments_and_literals(src).expect("no literal");
        assert_eq!(stripped.trim_end(), "def x' := a'b'c + 1");
    }

    #[test]
    fn layout_is_collapsed_outside_of_literals_and_names_only() {
        let all = |src: &str| LeanText::read(src).expect(src).all();
        assert_eq!(all("  a /- c -/  b -- d\n\n\tc "), "a b c");
        for (one, other) in [
            (r#"('\"', "a  b")"#, r#"('\"', "a b")"#),
            (r#"('"', "a  b")"#, r#"('"', "a b")"#),
            (r##"r#"\" a  b"#"##, r##"r#"\" a b"#"##),
            ("x' '\"' \"a  b\"", "x' '\"' \"a b\""),
            (r#"s!"{f '"'}  b""#, r#"s!"{f '"'} b""#),
            ("«a  b»", "«a b»"),
            ("' '", "'\t'"),
        ] {
            assert_ne!(all(one), all(other));
        }
        assert_eq!(all(r#"s!"{f   1}""#), all(r#"s!"{f 1}""#));
    }

    #[test]
    fn deeply_nested_namespaces_are_refused_and_closed_ones_are_not() {
        let nested = "namespace Outer\ntheorem t : True := trivial\n".repeat(400);
        let err = extract_theorems_and_examples(&nested).expect_err("too deep");
        assert!(err.starts_with("line 667: "), "{err}");
        let sections = "section\n".repeat(MAX_NESTING_BYTES + 1);
        assert!(extract_theorems_and_examples(&sections).is_err());
        let closed = "namespace Outer\nsection\nend\nend Outer\n".repeat(400);
        assert!(extract_theorems_and_examples(&closed).is_ok());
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
        let (thms, examples) = extract_theorems_and_examples(src).expect("scan");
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
    fn axiom_parser_handles_primed_names_and_elaborated_cross_check() {
        let specs = demo_specs(&["Specs.Demo.init'", "Specs.Demo.step_ok"]);
        let lines = format!(
            "{}{}",
            theorem_line(0, "Specs.Demo.init'", &[]),
            theorem_line(
                0,
                "Specs.Demo.step_ok",
                &["propext", "Classical.choice", "Quot.sound"]
            ),
        );
        let parsed = audit(&specs, &finished(&specs, &lines)).expect("standard axioms pass");
        assert_eq!(
            parsed[&audit_key("Specs.Demo", "Specs.Demo.init'")],
            Vec::<String>::new()
        );
        assert_eq!(
            parsed[&audit_key("Specs.Demo", "Specs.Demo.step_ok")],
            ["propext", "Classical.choice", "Quot.sound"]
        );

        let hidden = format!("{lines}{}", theorem_line(0, "Specs.Demo.hidden_bug", &[]));
        let err = audit(&specs, &finished(&specs, &hidden))
            .expect_err("unaudited elaborated theorem must fail");
        assert!(err.contains("hidden_bug"));
    }

    #[test]
    fn axiom_parser_rejects_sorry_ax_and_missing_theorems() {
        let specs = demo_specs(&["Specs.Demo.a"]);
        let line = theorem_line(0, "Specs.Demo.a", &[]);
        let bad = theorem_line(0, "Specs.Demo.a", &["propext", "sorryAx"]);
        let err = audit(&specs, &finished(&specs, &bad)).expect_err("sorryAx must fail");
        assert!(err.contains("sorryAx"));

        let two = demo_specs(&["Specs.Demo.a", "Specs.Demo.b"]);
        let err = audit(&two, &finished(&two, &line)).expect_err("missing theorem must fail");
        assert!(err.contains("Specs.Demo.b (Specs.Demo)"), "{err}");

        let helper = audit_line(serde_json::json!({
            "kind": "disallowed", "name": "Specs.Helper.x", "axiom": "Specs.Helper.cheat",
        }));
        let err = audit(&specs, &finished(&specs, &format!("{helper}{line}")))
            .expect_err("a helper's axiom must fail");
        assert!(
            err.contains("declaration 'Specs.Helper.x' uses disallowed axiom 'Specs.Helper.cheat'"),
            "{err}"
        );

        for reason in [
            "attribute",
            "axiom",
            "opaque",
            "unsafe",
            "reserved",
            "macro",
            "extension",
            "other",
        ] {
            let forbidden = audit_line(serde_json::json!({
                "kind": "forbidden",
                "reason": reason,
                "name": "Specs.Demo.evaluate",
                "module": "Specs.Demo",
            }));
            let err = audit(&specs, &finished(&specs, &format!("{forbidden}{line}")))
                .expect_err("elaborated forbidden item must fail");
            assert!(err.contains("'Specs.Demo.evaluate'"), "{err}");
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
        for name in [
            "Specs.Demo.«证明»",
            "Specs.Demo.«x' does not depend on any axioms»",
            "Specs.Demo.«x\n{\"kind\":\"complete\"}»",
        ] {
            let specs = demo_specs(&[name]);
            let parsed = audit(&specs, &finished(&specs, &theorem_line(0, name, &[])))
                .expect("a clean theorem passes");
            assert_eq!(parsed[&audit_key("Specs.Demo", name)], Vec::<String>::new());

            let dirty = theorem_line(0, name, &["propext", "sorryAx"]);
            let err =
                audit(&specs, &finished(&specs, &dirty)).expect_err("a name must not hide sorryAx");
            assert!(err.contains("sorryAx"), "{err}");
        }
    }
}
