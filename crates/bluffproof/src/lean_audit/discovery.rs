use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use super::DiscoveredSpec;
use super::strip::{LeanText, restore_escaped_idents, strip_lean_comments_and_literals};
use super::tokens::{
    canonical_lean_ident_segment, canonical_lean_name, format_spec_module_name, is_ident_char,
    lean_code_tokens_with_offsets, parse_lean_ident_segment, split_lean_dots,
    strip_lean_decl_suffix,
};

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

fn is_lean_file(path: &Path) -> bool {
    path.extension()
        .is_some_and(|ext| ext.eq_ignore_ascii_case("lean"))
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
        } else if is_lean_file(&path) {
            out.push(path);
        }
    }
    Ok(())
}

/// Spec files with their stems, and each spec stem's paired `<Stem>Check` file.
type PairedSpecFiles = (Vec<(String, PathBuf)>, BTreeMap<String, PathBuf>);

fn collect_spec_stems(
    formal_dir: &Path,
    specs_root: &Path,
) -> Result<BTreeMap<String, PathBuf>, String> {
    let mut stem_to_path = BTreeMap::new();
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
    Ok(stem_to_path)
}

fn pair_spec_files(formal_dir: &Path, specs_root: &Path) -> Result<PairedSpecFiles, String> {
    let stem_to_path = collect_spec_stems(formal_dir, specs_root)?;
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
    let missing: Vec<_> = theorems
        .iter()
        .filter(|theorem| !printed.contains(*theorem))
        .collect();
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

fn spec_matches_filter(module_name: &str, stem: &str, filter: Option<&str>) -> bool {
    let Some(pat) = filter else {
        return true;
    };
    let pat = pat.to_lowercase();
    module_name.to_lowercase().contains(&pat) || stem.to_lowercase().contains(&pat)
}

fn discover_single_spec(
    formal_dir: &Path,
    source_root: &Path,
    stem: &str,
    path: &Path,
    check_path: Option<&PathBuf>,
    check_gaps: &mut Vec<String>,
) -> Result<Option<DiscoveredSpec>, String> {
    let module_name = format_spec_module_name(stem);
    let (content, code) = read_code(path)?;
    let declarations =
        scan_declarations(&code).map_err(|err| format!("{}: {err}", path.display()))?;
    let theorems: Vec<String> = declarations
        .theorems
        .into_iter()
        .map(|decl| decl.name)
        .collect();
    let Some(check_path) = check_path else {
        // Beside the spec, wherever the lakefile's `srcDir` puts it.
        let missing = path.with_file_name(format!("{stem}Check.lean"));
        let missing =
            Path::new("formal").join(missing.strip_prefix(formal_dir).unwrap_or(&missing));
        check_gaps.push(format!(
            "{}: missing paired check module {}. Add it, with an `import` of the module and a `#print axioms` line for each public theorem.",
            path.display(),
            missing.display()
        ));
        return Ok(None);
    };
    check_gaps.extend(unprinted_theorems(check_path, &content, &theorems)?);
    let rel_path = path
        .strip_prefix(source_root)
        .unwrap_or(path)
        .to_string_lossy()
        .replace('\\', "/");

    Ok(Some(DiscoveredSpec {
        module_name,
        rel_path,
        theorems,
        private_theorems: declarations.private_theorems,
        example_count: declarations.examples,
    }))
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
        if !spec_matches_filter(&module_name, &stem, filter) {
            continue;
        }
        if let Some(spec) = discover_single_spec(
            formal_dir,
            source_root,
            &stem,
            &path,
            check_files.get(&stem),
            &mut check_gaps,
        )? {
            discovered.push(spec);
        }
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
pub(super) enum Scope {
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

pub(super) struct TheoremDecl {
    pub(super) name: String,
    pub(super) head_line: usize,
    pub(super) name_offset: usize,
    hidden: bool,
}

/// The theorems and `example`s a source declares. `theorems` holds only the public ones.
pub(super) struct Declarations {
    pub(super) theorems: Vec<TheoremDecl>,
    pub(super) private_theorems: Vec<String>,
    pub(super) examples: usize,
}

/// Every theorem name repeats the namespaces around it, so nested ones without a limit would make
/// a small file take gigabytes. This limits the names of the open ones, and each open section
/// counts as one byte.
pub(super) const MAX_NESTING_BYTES: usize = 2_000;

pub(super) fn scan_declarations(stripped: &str) -> Result<Declarations, String> {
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
    fn record_theorem(
        &mut self,
        raw_word: &str,
        head_line: usize,
        word_offset: usize,
        hidden: bool,
    ) {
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
    }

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
                self.record_theorem(raw_word, head_line, word_offset, hidden);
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

    fn scope_or_example(&mut self, word: &str) {
        match word {
            "section" | "mutual" => self.open(Scope::Section),
            "end" => {
                if let Some(scope) = self.scopes.pop() {
                    self.nesting -= scope.weight();
                }
            }
            _ if word == "example" || word.starts_with("example:") => self.examples += 1,
            _ => {}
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
            other => {
                self.scope_or_example(other);
                DeclExpect::Ready
            }
        }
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

pub(super) fn qualify_name(scopes: &[Scope], leaf: &str) -> String {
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

fn has_masked_literal(original: &str) -> bool {
    original.contains('"')
        || original.char_indices().any(|(i, ch)| {
            ch == '\'' && !original[..i].chars().next_back().is_some_and(is_ident_char)
        })
}

fn is_trivial_comparison(body: &str, original: &str) -> bool {
    for op in ["↔", "≤", "≥", "==", "="] {
        if let Some((i, _)) = top_level_chars(body).find(|&(i, _)| body[i..].starts_with(op)) {
            let end = i + op.len();
            let left = trim_parens(&body[..i]);
            let right = trim_parens(&body[end..]);
            let same_code = left
                .chars()
                .filter(|ch| !ch.is_whitespace())
                .eq(right.chars().filter(|ch| !ch.is_whitespace()));
            return same_code
                && (!has_masked_literal(original)
                    || trim_parens(&original[..i]) == trim_parens(&original[end..]));
        }
    }
    false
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
    is_trivial_comparison(body, original)
}
