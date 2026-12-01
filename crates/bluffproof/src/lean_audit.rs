use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};

/// Standard Lean axioms permitted for proved specifications.
const ALLOWED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// Forbidden keywords or attributes across `formal/**/*.lean`.
const FORBIDDEN_KEYWORDS: [&str; 20] = [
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
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct DiscoveredSpec {
    pub(crate) module_name: String,
    pub(crate) rel_path: String,
    pub(crate) theorems: Vec<String>,
    pub(crate) example_count: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ParsedTheoremAxioms {
    theorem: String,
    axioms: Vec<String>,
}

/// Collects all `.lean` source files under `formal/` while excluding build artifacts under `.lake/`.
///
/// # Errors
///
/// Returns an error if `formal/Specs` is missing or no `.lean` source files are found.
pub(crate) fn collect_lean_files(formal_dir: &Path) -> Result<Vec<PathBuf>, String> {
    let specs_dir = formal_dir.join("Specs");
    if !specs_dir.is_dir() {
        return Err(format!(
            "Lean spec directory not found: {}",
            specs_dir.display()
        ));
    }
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
    out: String,
}

impl<'a> StripState<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            src,
            i: 0,
            block_depth: 0,
            frames: Vec::new(),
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
            .is_some_and(is_ident_char)
    }

    fn next_char(&self) -> Option<char> {
        self.rest().chars().next()
    }

    fn push_blank_char(&mut self, ch: char) {
        if ch == '\n' {
            self.out.push('\n');
        } else {
            self.out.push(' ');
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

    fn step_code(&mut self) {
        let rest = self.rest();
        if rest.starts_with("--") {
            while let Some(ch) = self.next_char() {
                if ch == '\n' {
                    break;
                }
                self.out.push(' ');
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
            self.out.extend(std::iter::repeat_n(' ', char_len.1));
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

/// Replaces Lean comments, string/raw-string literals, and char literals with spaces,
/// while preserving Lean code inside `s!"...{...}..."` interpolations (including nested strings)
/// and line breaks.
///
/// # Errors
///
/// Returns an error if a block comment or string literal remains unterminated at EOF.
pub(crate) fn strip_lean_comments_and_literals(src: &str) -> Result<String, String> {
    let mut state = StripState::new(src);
    while state.i < src.len() {
        if state.step_block_comment() || state.step_non_code_literal() {
            continue;
        }
        state.step_code();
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

fn is_authorized_main_loop(tokens: &[&str]) -> bool {
    let valid_prefix = tokens.starts_with(&["private", "partial", "def", "loop"])
        || tokens.starts_with(&["partial", "def", "loop"]);
    valid_prefix && tokens.iter().filter(|&&tok| tok == "partial").count() == 1
}

/// Scans `formal/**/*.lean` (excluding `.lake/`) for forbidden placeholders, kernel bypasses,
/// or metaprogramming escape hatches.
///
/// # Errors
///
/// Returns an error listing every forbidden construct occurrence with file and line number.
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
    }

    if violations.is_empty() {
        Ok(())
    } else {
        Err(violations.join("\n"))
    }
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

fn is_ident_char(ch: char) -> bool {
    ch.is_alphanumeric() || matches!(ch, '_' | '\'' | '!' | '?')
}

/// Discovers every spec module under `formal/Specs/` (excluding `OracleWire.lean` and paired
/// `*Check.lean` modules), extracts all public theorem full names and checked example counts,
/// and verifies paired `*Check.lean` coverage.
///
/// # Errors
///
/// Returns an error if reading files fails or any spec module lacks a complete `*Check.lean`.
pub(crate) fn discover_specs(
    formal_dir: &Path,
    filter: Option<&str>,
) -> Result<Vec<DiscoveredSpec>, String> {
    let files = collect_lean_files(formal_dir)?;
    let specs_root = formal_dir.join("Specs");

    let mut stem_to_path: BTreeMap<String, PathBuf> = BTreeMap::new();
    for path in files {
        let Ok(rel_under_specs) = path.strip_prefix(&specs_root) else {
            continue;
        };
        let rel_str = rel_under_specs.to_string_lossy().replace('\\', "/");
        if let Some(stem) = rel_str.strip_suffix(".lean")
            && stem != "OracleWire"
        {
            stem_to_path.insert(stem.to_owned(), path);
        }
    }

    let mut check_files: BTreeMap<String, PathBuf> = BTreeMap::new();
    let mut spec_files: Vec<(String, PathBuf)> = Vec::new();
    for (stem, path) in &stem_to_path {
        if let Some(base_stem) = stem.strip_suffix("Check")
            && stem_to_path.contains_key(base_stem)
        {
            check_files.insert(base_stem.to_owned(), path.clone());
        } else {
            spec_files.push((stem.clone(), path.clone()));
        }
    }

    let mut discovered = Vec::new();
    let mut check_gaps = Vec::new();

    for (stem, path) in spec_files {
        let module_name = format!("Specs.{}", stem.replace('/', "."));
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
        let (theorems, example_count) = extract_theorems_and_examples(&stripped);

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
        let printed = extract_print_axioms_targets(&check_stripped);
        for thm in &theorems {
            if !printed.contains(thm) {
                check_gaps.push(format!(
                    "{}: missing `#print axioms {thm}`",
                    check_path.display()
                ));
            }
        }
        let rel_path = path
            .strip_prefix(formal_dir)
            .unwrap_or(&path)
            .to_string_lossy()
            .replace('\\', "/");

        discovered.push(DiscoveredSpec {
            module_name,
            rel_path,
            theorems,
            example_count,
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
    TheoremName { hidden: bool },
}

/// Extracts public `theorem` full names (tracking `namespace`/`section`/`end` across newlines)
/// and checked `example` counts from comment/string-stripped Lean source.
#[must_use]
pub(crate) fn extract_theorems_and_examples(stripped: &str) -> (Vec<String>, usize) {
    let mut scopes: Vec<Scope> = Vec::new();
    let mut state = DeclExpect::Ready;
    let mut theorems = Vec::new();
    let mut example_count = 0_usize;

    for raw_line in stripped.lines() {
        let trimmed = raw_line.trim_start();
        if trimmed.is_empty() {
            continue;
        }
        for (word_idx, raw_word) in trimmed.split_whitespace().enumerate() {
            state = step_decl_token(
                raw_word,
                word_idx,
                state,
                &mut scopes,
                &mut theorems,
                &mut example_count,
            );
        }
    }

    (theorems, example_count)
}

fn step_decl_token(
    raw_word: &str,
    word_idx: usize,
    state: DeclExpect,
    scopes: &mut Vec<Scope>,
    theorems: &mut Vec<String>,
    example_count: &mut usize,
) -> DeclExpect {
    match state {
        DeclExpect::NamespaceName => {
            let parts: Vec<String> = raw_word
                .split('.')
                .filter(|s| !s.is_empty())
                .map(str::to_owned)
                .collect();
            if !parts.is_empty() {
                scopes.push(Scope::Namespace(parts));
            }
            DeclExpect::Ready
        }
        DeclExpect::TheoremName { hidden } => {
            let base = raw_word.split(".{").next().unwrap_or(raw_word);
            let clean = base.split([':', '(', '{', '[']).next().unwrap_or("");
            if !hidden && !clean.is_empty() {
                theorems.push(qualify_name(scopes, clean));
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
            handle_decl_keyword(raw_word, hidden, scopes, example_count)
        }
        DeclExpect::Ready => {
            if word_idx != 0 {
                return DeclExpect::Ready;
            }
            handle_decl_keyword(raw_word, false, scopes, example_count)
        }
    }
}

fn handle_decl_keyword(
    word: &str,
    hidden: bool,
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
        "protected" | "noncomputable" => DeclExpect::Modifiers {
            hidden,
            attr_depth: 0,
        },
        "theorem" => DeclExpect::TheoremName { hidden },
        "namespace" => DeclExpect::NamespaceName,
        "section" => {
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
    for line in stripped.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("#print") {
            let rest = rest.trim_start();
            if let Some(after_axioms) = rest.strip_prefix("axioms") {
                let name = after_axioms.split_whitespace().next().unwrap_or("");
                if !name.is_empty() {
                    targets.insert(name.to_owned());
                }
            }
        }
    }
    targets
}

/// Builds a combined Lean snippet that imports all discovered specs, cross-checks all
/// elaborated public theorems in the compiled `.olean` headers alongside forbidden
/// compiler/axiom attributes, and prints `#print axioms` for every declared public theorem.
#[must_use]
pub(crate) fn build_combined_axiom_check_script(specs: &[DiscoveredSpec]) -> String {
    let mut out = String::from("import Lean\n");
    for spec in specs {
        out.push_str("import ");
        out.push_str(&spec.module_name);
        out.push('\n');
    }
    out.push_str("\n#eval show Lean.Meta.MetaM Unit from do\n");
    out.push_str("  let env ← Lean.getEnv\n");
    for spec in specs {
        out.push_str("  if let some modIdx := env.getModuleIdx? `");
        out.push_str(&spec.module_name);
        out.push_str(" then\n");
        out.push_str("    for name in env.header.moduleData[modIdx.toNat]!.constNames do\n");
        out.push_str("      if !name.isInternalDetail then\n");
        out.push_str("        let isInductAux := match env.find? name.getPrefix with\n");
        out.push_str("          | some (.inductInfo _) | some (.ctorInfo _) => true\n");
        out.push_str("          | _ => false\n");
        out.push_str("        if !isInductAux then\n");
        out.push_str("          if (Lean.Compiler.getImplementedBy? env name).isSome || Lean.isExtern env name then\n");
        out.push_str("            IO.println s!\"FORBIDDEN_ATTR:{name}\"\n");
        out.push_str("          match env.find? name with\n");
        out.push_str(
            "          | some (.axiomInfo _) => IO.println s!\"FORBIDDEN_AXIOM:{name}\"\n",
        );
        out.push_str(
            "          | some (.opaqueInfo _) => IO.println s!\"FORBIDDEN_OPAQUE:{name}\"\n",
        );
        out.push_str("          | some info => if info.isUnsafe then IO.println s!\"FORBIDDEN_UNSAFE:{name}\"\n");
        out.push_str("          | none => pure ()\n");
        out.push_str("      if !Lean.isPrivateName name && !name.isInternalDetail then\n");
        out.push_str("        if let some (.thmInfo _) := env.find? name then\n");
        out.push_str("          let isAuto := match env.find? name.getPrefix with\n");
        out.push_str("            | some (.inductInfo _) | some (.ctorInfo _) => true\n");
        out.push_str("            | _ => let leaf := name.getString!; leaf.startsWith \"eq_\" || leaf.startsWith \"_\"\n");
        out.push_str("          if !isAuto then\n");
        out.push_str("            IO.println s!\"ELAB_THM:{name}\"\n");
    }
    out.push('\n');
    for spec in specs {
        for thm in &spec.theorems {
            out.push_str("#print axioms ");
            out.push_str(thm);
            out.push('\n');
        }
    }
    out
}

/// Verifies every elaborated non-auto public theorem in the compiled modules was discovered and
/// audited, rejects elaborated forbidden declarations/attributes, and parses `#print axioms` output
/// ensuring zero disallowed axioms or `sorryAx`.
///
/// # Errors
///
/// Returns an error if `sorryAx` appears, a forbidden declaration/attribute is elaborated, an
/// elaborated public theorem escaped syntactic discovery, any disallowed axiom appears, or any
/// expected theorem lacks an axiom report.
pub(crate) fn verify_axiom_output(
    expected_theorems: &[String],
    output: &str,
) -> Result<BTreeMap<String, Vec<String>>, String> {
    if output.contains("sorryAx") {
        return Err(String::from("sorryAx detected in Lean axiom audit output"));
    }

    let expected_set: BTreeSet<&str> = expected_theorems.iter().map(String::as_str).collect();
    for line in output.lines() {
        let trimmed_line = line.trim();
        for (prefix, label) in [
            (
                "FORBIDDEN_ATTR:",
                "forbidden @[implemented_by] or @[extern] attribute",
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
        if let Some(thm_name) = trimmed_line.strip_prefix("ELAB_THM:") {
            let trimmed = thm_name.trim();
            if !expected_set.contains(trimmed) {
                return Err(format!(
                    "elaborated public theorem '{trimmed}' is missing from audited Check coverage"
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
        by_theorem.insert(entry.theorem, entry.axioms);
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
    let bytes = after_first_quote.as_bytes();
    for (idx, &b) in bytes.iter().enumerate() {
        if b == b'\n' {
            return None;
        }
        if b == b'\'' {
            let rest = &after_first_quote[idx + 1..];
            if rest.starts_with(" depends on axioms:")
                || rest.starts_with(" does not depend on any axioms")
            {
                return Some((&after_first_quote[..idx], rest));
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use std::time::{SystemTime, UNIX_EPOCH};

    use super::*;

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
        let err = discover_specs(&root, None).expect_err("HealthCheckCheck missing must fail");
        assert!(err.contains("HealthCheckCheck.lean"));

        fs::write(
            root.join("Specs/HealthCheckCheck.lean"),
            "-- #print axioms Specs.HealthCheck.ok\n",
        )
        .unwrap();
        let err2 = discover_specs(&root, None).expect_err("commented check target must fail");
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
}
