use std::borrow::Cow;
use std::cell::{Cell, RefCell};
use std::collections::HashSet;
use std::env;
use std::ffi::OsStr;
use std::fs;
use std::io::{self, Read};
use std::ops::Range;
use std::os::unix::ffi::OsStrExt as _;
use std::path::{Path, PathBuf};
use std::rc::Rc;

use serde_json::{Value, json};

use super::guard::{self, Guard, Scope};
use super::{fingerprint, ignored_path, session_baseline, stamp_matches, write_session};
use crate::gherkin::compiler::{exists_or_symlink, has_generated_markers, protected_blocks};
use crate::gherkin::openspec;
use crate::plan::compare_entry;
use crate::repository::{Repository, TreeKind, join, within};
use crate::spec_diff::{git_failure, records};
use crate::verify::{canonical_target, find_repo_root, parity_suites_exist};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Agent {
    Claude,
    Codex,
    Antigravity,
}

impl std::str::FromStr for Agent {
    type Err = String;

    fn from_str(agent: &str) -> Result<Self, String> {
        match agent {
            "claude" => Ok(Self::Claude),
            "codex" => Ok(Self::Codex),
            "antigravity" => Ok(Self::Antigravity),
            _ => Err(format!(
                "unknown --agent {agent:?}; expected claude, codex, or antigravity"
            )),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Event {
    SessionStart,
    PreToolUse,
    PostToolUse,
    Stop,
}

impl std::str::FromStr for Event {
    type Err = String;

    fn from_str(event: &str) -> Result<Self, String> {
        match event {
            "SessionStart" => Ok(Self::SessionStart),
            "PreToolUse" => Ok(Self::PreToolUse),
            "PostToolUse" => Ok(Self::PostToolUse),
            "Stop" => Ok(Self::Stop),
            _ => Err(format!(
                "unknown --event {event:?}; expected SessionStart, PreToolUse, PostToolUse, or Stop"
            )),
        }
    }
}

fn read_payload() -> Result<Value, String> {
    let mut stdin = String::new();
    io::stdin()
        .read_to_string(&mut stdin)
        .map_err(|err| format!("reading hook input: {err}"))?;
    let text = if stdin.trim().is_empty() {
        "{}"
    } else {
        &stdin
    };
    serde_json::from_str(text).map_err(|err| format!("invalid hook input: {err}"))
}

/// One event for a project.
struct Call<'p> {
    root: &'p Path,
    /// Where the agent works, which may be below the root.
    directory: &'p Path,
    agent: Agent,
    payload: &'p Value,
}

impl<'p> Call<'p> {
    fn key(&self) -> &'p str {
        session_key(self.payload)
    }

    /// Whether the session has a baseline, so that a missing guard record was lost.
    fn known(&self) -> bool {
        matches!(session_baseline(self.root, self.key()), Ok(Some(_)))
    }

    fn guard(&self, lost: bool) -> Option<Guard<'p>> {
        let approved = spec_edits_approved();
        Guard::open(self.root, self.payload, self.key(), approved, lost)
    }

    fn session_start(&self) {
        let source = string_at(self.payload, &["source"]);
        let known = self.known();
        if let Err(error) = write_session(self.root, self.key(), source) {
            eprintln!("warning: could not record Bluffproof session: {error}");
        }
        guard::prune(self.root);
        if let Some(mut guard) = self.guard(known) {
            if self.key() == NO_SESSION && source == Some("startup") {
                guard.restart();
            }
            guard.save();
        }
        println!("{{}}");
    }

    /// `guarded` is false for a directory with only the wrapper, which has no project to keep a
    /// record in.
    fn before_tool(&self, guarded: bool) -> i32 {
        let known = self.known();
        let mut guard = guarded.then(|| self.guard(known)).flatten();
        if let Some(guard) = &mut guard {
            guard.settle();
        }
        let action = pre_tool(self.root, self.directory, self.agent, self.payload);
        if let Some(mut guard) = guard {
            if let HookAction::Ask(_, scope) = &action {
                guard.expect(scope.clone());
            }
            guard.save();
        }
        match action {
            HookAction::Json(response) | HookAction::Ask(response, _) => {
                println!("{response}");
                0
            }
            HookAction::DenyCodex(reason) => {
                eprintln!("{reason}");
                2
            }
        }
    }

    fn after_tool(&self) {
        // PreToolUse starts a record, so a call without one lost it on the way.
        let guard = self.guard(true);
        let response = post_tool(self.root, self.directory, self.agent, self.payload, guard);
        println!("{response}");
    }
}

fn has_spec_project(root: &Path) -> bool {
    crate::verify::has_formal_lakefile(root)
        || root.join("specs").is_dir()
        || !matches!(openspec::configured(root), Ok(None))
}

pub(crate) fn run_hook(cwd: &Path, agent: Agent, event: Option<Event>) -> i32 {
    let payload = match read_payload() {
        Ok(payload) => payload,
        Err(err) => {
            eprintln!("error: {err}");
            return 2;
        }
    };
    let event = event.or_else(|| {
        string_at(&payload, &["hook_event_name", "hookEventName", "event"])
            .and_then(|event| event.parse().ok())
    });
    let directory = string_at(&payload, &["cwd"])
        .or_else(|| payload.pointer("/workspacePaths/0").and_then(Value::as_str))
        .map_or_else(|| cwd.to_path_buf(), |path| cwd.join(path));
    let directory = fs::canonicalize(&directory).unwrap_or(directory);
    let root = find_repo_root(&directory);
    let has_project = has_spec_project(&root);
    let root = if has_project {
        Some(root)
    } else if event == Some(Event::PreToolUse) {
        directory
            .ancestors()
            .find(|dir| dir.join(super::WRAPPER_PATH).is_file())
            .map(Path::to_path_buf)
    } else {
        None
    };
    let Some(root) = root else {
        println!("{}", allow_output(agent, event));
        return 0;
    };
    let call = Call {
        root: &root,
        directory: &directory,
        agent,
        payload: &payload,
    };
    match event {
        Some(Event::SessionStart) => call.session_start(),
        Some(Event::PreToolUse) => return call.before_tool(has_project),
        Some(Event::PostToolUse) => call.after_tool(),
        Some(Event::Stop) => return stop(&root, agent, &payload),
        None => println!("{{}}"),
    }
    0
}

/// Set by the user in the environment the agent starts from.
fn spec_edits_approved() -> bool {
    env::var("BLUFFPROOF_ALLOW_SPEC_EDIT").as_deref() == Ok("1")
}

enum HookAction {
    Json(Value),
    /// A prompt whose approval covers the protected files in the scope.
    Ask(Value, Scope),
    DenyCodex(String),
}

fn allow_output(agent: Agent, event: Option<Event>) -> Value {
    match (agent, event) {
        (Agent::Antigravity, Some(Event::PreToolUse)) => json!({"decision": "allow"}),
        (Agent::Antigravity, Some(Event::Stop)) => json!({"decision": "stop"}),
        _ => json!({}),
    }
}

fn string_at<'a>(object: &'a Value, keys: &[&str]) -> Option<&'a str> {
    keys.iter()
        .find_map(|key| object.get(key).and_then(Value::as_str))
}

/// The session key of a payload that names no session.
const NO_SESSION: &str = "default";

fn session_key(payload: &Value) -> &str {
    string_at(
        payload,
        &[
            "session_id",
            "sessionId",
            "conversation_id",
            "conversationId",
            "thread_id",
            "threadId",
        ],
    )
    .unwrap_or(NO_SESSION)
}

fn tool_input(payload: &Value) -> &Value {
    payload
        .get("tool_input")
        .unwrap_or_else(|| &payload["toolCall"]["args"])
}

fn command(input: &Value) -> Option<&str> {
    string_at(input, &["command", "CommandLine"])
}

fn direct_target(input: &Value) -> Option<&str> {
    string_at(
        input,
        &["file_path", "path", "TargetFile", "Path", "AbsolutePath"],
    )
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Kind {
    Lean,
    Feature,
    Wire,
    Entrypoint,
    Hook,
    Config,
}

fn is_shell_var_name(name: &str) -> bool {
    let mut bytes = name.bytes();
    bytes
        .next()
        .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

const MAX_SHELL_EXPANSION_DEPTH: usize = 8;

/// The hook's own environment stands in for the agent shell's, except for the directory
/// variables, which change as the command runs.
fn lookup_shell_var(cwd: &Path, name: &str) -> Option<String> {
    match name {
        "PWD" => Some(cwd.to_string_lossy().into_owned()),
        "OLDPWD" => None,
        _ => env::var(name).ok(),
    }
}

/// Byte offset of the `}` closing a `${` whose body starts `rest`. Only a nested `${` opens a
/// level: Bash reads a bare `{` inside the braces literally, as in `${X:-{}`. Every return is
/// an ASCII position, so stepping by bytes cannot split a character.
fn matching_brace(rest: &str) -> Option<usize> {
    let bytes = rest.as_bytes();
    let mut depth = 1usize;
    let mut quote = None;
    let mut i = 0;
    while i < bytes.len() {
        let byte = bytes[i];
        if quote == Some(b'\'') {
            if byte == b'\'' {
                quote = None;
            }
        } else if byte == b'\\' {
            i += 1;
        } else if quote == Some(b'"') {
            if byte == b'"' {
                quote = None;
            }
        } else if matches!(byte, b'\'' | b'"') {
            quote = Some(byte);
        } else if bytes[i..].starts_with(b"${") {
            depth += 1;
            i += 1;
        } else if byte == b'}' {
            depth -= 1;
            if depth == 0 {
                return Some(i);
            }
        }
        i += 1;
    }
    None
}

/// What a shell word expansion could not pin down.
#[derive(Default)]
struct ExpandFlags {
    /// An unquoted `*` or `?`.
    wildcard: bool,
    /// A variable, command substitution or tilde form the hook cannot resolve.
    unresolved: bool,
    /// An unquoted `[` or `{`, so a bracket or brace expansion the hook does not expand.
    complex: bool,
}

fn expand_braced_var(
    cwd: &Path,
    expr: &str,
    depth: usize,
    allow_unresolved: bool,
    flags: &mut ExpandFlags,
) -> Option<String> {
    let var_len = expr
        .bytes()
        .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
        .count();
    let lhs = &expr[..var_len];
    if !is_shell_var_name(lhs) {
        return None;
    }
    let tail = &expr[var_len..];
    if tail.is_empty() {
        return lookup_shell_var(cwd, lhs);
    }
    if let Some(fallback) = tail.strip_prefix(":-") {
        return match lookup_shell_var(cwd, lhs) {
            Some(val) if !val.is_empty() => Some(val),
            _ => expand_shell_fragment_inner(cwd, fallback, depth + 1, allow_unresolved, flags),
        };
    }
    if let Some(fallback) = tail.strip_prefix('-') {
        return match lookup_shell_var(cwd, lhs) {
            Some(val) => Some(val),
            None => expand_shell_fragment_inner(cwd, fallback, depth + 1, allow_unresolved, flags),
        };
    }
    None
}

fn mark_unresolved(allow_unresolved: bool, flags: &mut ExpandFlags) -> Option<()> {
    if !allow_unresolved {
        return None;
    }
    flags.unresolved = true;
    Some(())
}

fn skip_backtick_subst(bytes: &[u8], mut i: usize) -> usize {
    i += 1;
    while i < bytes.len() {
        if bytes[i] == b'\\' && i + 1 < bytes.len() {
            i += 2;
        } else if bytes[i] == b'`' {
            return i + 1;
        } else {
            i += 1;
        }
    }
    bytes.len()
}

fn skip_paren_subst(bytes: &[u8], mut i: usize) -> usize {
    let mut depth = 1usize;
    i += 2;
    while i < bytes.len() && depth > 0 {
        if bytes[i] == b'\\' && i + 1 < bytes.len() {
            i += 2;
            continue;
        }
        match bytes[i] {
            b'(' => depth += 1,
            b')' => depth -= 1,
            _ => {}
        }
        i += 1;
    }
    i
}

fn expand_dollar(
    cwd: &Path,
    rest: &str,
    i: &mut usize,
    depth: usize,
    allow_unresolved: bool,
    out: &mut String,
    flags: &mut ExpandFlags,
) -> Option<()> {
    let bytes = rest.as_bytes();
    match bytes.get(*i + 1) {
        Some(b'(') => {
            mark_unresolved(allow_unresolved, flags)?;
            *i = skip_paren_subst(bytes, *i);
        }
        Some(b'{') => {
            let Some(rel_end) = matching_brace(&rest[*i + 2..]) else {
                // An unterminated `${` swallows the rest of the word.
                *i = bytes.len();
                return mark_unresolved(allow_unresolved, flags);
            };
            let expr = &rest[*i + 2..*i + 2 + rel_end];
            *i += 2 + rel_end + 1;
            if let Some(val) = expand_braced_var(cwd, expr, depth, allow_unresolved, flags) {
                out.push_str(&val);
            } else {
                mark_unresolved(allow_unresolved, flags)?;
            }
        }
        Some(&first) if first.is_ascii_alphabetic() || first == b'_' => {
            let mut end = *i + 2;
            while end < bytes.len() && (bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_') {
                end += 1;
            }
            if let Some(val) = lookup_shell_var(cwd, &rest[*i + 1..end]) {
                out.push_str(&val);
            } else {
                mark_unresolved(allow_unresolved, flags)?;
            }
            *i = end;
        }
        Some(&sig)
            if sig.is_ascii_digit()
                || matches!(sig, b'@' | b'*' | b'?' | b'#' | b'-' | b'$' | b'!') =>
        {
            mark_unresolved(allow_unresolved, flags)?;
            *i += 2;
        }
        Some(b'"') => *i += 1,
        _ => {
            out.push('$');
            *i += 1;
        }
    }
    Some(())
}

struct ExpandedWord {
    text: String,
    flags: ExpandFlags,
}

/// Copies the body of an ANSI-C `$'...'` word starting at `i` and returns the offset after the
/// closing quote. Escapes such as `\x57` are not decoded, so they leave the word unresolved.
fn expand_ansi_quote(
    rest: &str,
    mut i: usize,
    out: &mut String,
    flags: &mut ExpandFlags,
) -> Option<usize> {
    let bytes = rest.as_bytes();
    while i < bytes.len() && bytes[i] != b'\'' {
        let skip = usize::from(bytes[i] == b'\\');
        let ch = rest[i + skip..].chars().next()?;
        flags.unresolved |= skip == 1 && !matches!(ch, '\'' | '\\' | '"');
        out.push(ch);
        i += skip + ch.len_utf8();
    }
    Some(i + 1)
}

/// Expands a leading tilde. `~+` is the working directory. `~-` (the previous directory) and
/// `~user` depend on state the hook cannot see.
fn expand_tilde<'f>(
    cwd: &Path,
    fragment: &'f str,
    allow_unresolved: bool,
    out: &mut String,
    flags: &mut ExpandFlags,
) -> Option<&'f str> {
    let Some(after) = fragment.strip_prefix('~') else {
        return Some(fragment);
    };
    let name_len = after.find('/').unwrap_or(after.len());
    let rest = &after[name_len..];
    match &after[..name_len] {
        "" => out.push_str(&env::var("HOME").ok()?),
        "+" => out.push_str(&cwd.to_string_lossy()),
        _ => {
            mark_unresolved(allow_unresolved, flags)?;
            return Some(rest);
        }
    }
    Some(rest)
}

fn expand_shell_fragment_inner(
    cwd: &Path,
    fragment: &str,
    depth: usize,
    allow_unresolved: bool,
    flags: &mut ExpandFlags,
) -> Option<String> {
    if depth > MAX_SHELL_EXPANSION_DEPTH {
        return None;
    }
    let mut expanded = String::with_capacity(fragment.len());
    let rest = if depth == 0 {
        expand_tilde(cwd, fragment, allow_unresolved, &mut expanded, flags)?
    } else {
        fragment
    };
    let bytes = rest.as_bytes();
    let mut i = 0;
    let mut quote: Option<char> = None;
    while i < bytes.len() {
        let ch_b = bytes[i];
        if quote != Some('\'') && ch_b == b'\\' {
            let next = rest[i + 1..].chars().next();
            if quote == Some('"')
                && !next.is_some_and(|c| matches!(c, '"' | '\\' | '$' | '`' | '\n'))
            {
                expanded.push('\\');
                i += 1;
            } else if let Some(c) = next {
                if c != '\n' {
                    expanded.push(c);
                }
                i += 1 + c.len_utf8();
            } else {
                i += 1;
            }
            continue;
        }
        if quote == Some(ch_b as char) {
            quote = None;
            i += 1;
            continue;
        }
        if quote.is_none() && matches!(ch_b, b'\'' | b'"') {
            if ch_b == b'\'' && opens_ansi_quote(bytes, i) {
                expanded.pop();
                i = expand_ansi_quote(rest, i + 1, &mut expanded, flags)?;
            } else {
                quote = Some(ch_b as char);
                i += 1;
            }
            continue;
        }
        if quote != Some('\'') && ch_b == b'`' {
            mark_unresolved(allow_unresolved, flags)?;
            i = skip_backtick_subst(bytes, i);
            continue;
        }
        if quote != Some('\'') && ch_b == b'$' && bytes.get(i + 1) != Some(&b'\'') {
            expand_dollar(
                cwd,
                rest,
                &mut i,
                depth,
                allow_unresolved,
                &mut expanded,
                flags,
            )?;
            continue;
        }
        if quote.is_none() {
            flags.wildcard |= matches!(ch_b, b'*' | b'?');
            flags.complex |= matches!(ch_b, b'[' | b'{');
        }
        let ch = rest[i..].chars().next()?;
        expanded.push(ch);
        i += ch.len_utf8();
    }
    Some(expanded)
}

fn expand_shell_word(cwd: &Path, raw: &str, allow_unresolved: bool) -> Option<ExpandedWord> {
    let mut flags = ExpandFlags::default();
    let text = expand_shell_fragment_inner(cwd, raw, 0, allow_unresolved, &mut flags)?;
    Some(ExpandedWord { text, flags })
}

/// Whether the `'` at `i` opens an ANSI-C `$'...'` quote. It must follow an odd run of unescaped
/// `$`, because `$$` is the shell's PID and `\$` is a literal dollar.
fn opens_ansi_quote(bytes: &[u8], i: usize) -> bool {
    let run = bytes[..i].iter().rev().take_while(|&&b| b == b'$').count();
    let escaped = run > 0 && i > run && bytes[i - run - 1] == b'\\';
    (run - usize::from(escaped)) % 2 == 1
}

struct ClassifiedTarget {
    kind: Kind,
    path: PathBuf,
    lexical: PathBuf,
}

fn lexical_path(path: &Path) -> PathBuf {
    let mut lexical = PathBuf::new();
    for part in path.components() {
        if part == std::path::Component::ParentDir {
            lexical.pop();
        } else {
            lexical.push(part);
        }
    }
    lexical
}

fn literal_path_kind(root: &Path, path: &Path) -> Option<ClassifiedTarget> {
    let lexical = lexical_path(path);
    let canonical = canonical_target(path);
    let canonical_specs = std::cell::OnceCell::new();
    let relative_kind = |candidate: &Path| {
        candidate
            .strip_prefix(root)
            .ok()
            .and_then(|rel| classify_path(root, rel))
            .or_else(|| {
                let specs = canonical_specs
                    .get_or_init(|| fs::canonicalize(root.join("specs")).ok())
                    .as_deref()?;
                let tail = candidate.strip_prefix(specs).ok()?;
                classify_path(root, &Path::new("specs").join(tail))
            })
    };
    let lexical_kind = relative_kind(&lexical);
    let canonical_kind = canonical.as_deref().and_then(relative_kind);
    match (lexical_kind, canonical_kind, canonical) {
        (lexical_kind, Some(kind), Some(resolved)) if lexical_kind <= Some(kind) => {
            Some(ClassifiedTarget {
                kind,
                path: resolved,
                lexical,
            })
        }
        (Some(kind), _, _) => Some(ClassifiedTarget {
            kind,
            path: lexical.clone(),
            lexical,
        }),
        _ => None,
    }
}

fn direct_path_kind(root: &Path, cwd: &Path, name: &str) -> Option<ClassifiedTarget> {
    literal_path_kind(root, &cwd.join(name))
}

/// Matches without regard to case, because on a case-insensitive volume
/// `.claude/Settings.local.json` is `.claude/settings.local.json`. On a case-sensitive volume
/// this can deny a distinct file, which is the safe side.
fn classify_path(root: &Path, relative: &Path) -> Option<Kind> {
    let folded = relative.to_string_lossy().to_lowercase();
    classify_folded_path(root, Path::new(&folded))
}

fn classify_folded_path(root: &Path, relative: &Path) -> Option<Kind> {
    if is_hook_file(relative) {
        Some(Kind::Hook)
    } else if relative == Path::new(".bluffproof.toml") {
        Some(Kind::Config)
    } else if is_entrypoint(root, relative) {
        Some(Kind::Entrypoint)
    } else if guard::is_in_feature_dir(relative) || openspec::is_verified_spec(root, relative) {
        Some(Kind::Feature)
    } else {
        lean_kind(relative)
    }
}

fn is_hook_file(relative: &Path) -> bool {
    const HOOK_ENDS_WITH: [&str; 5] = [
        super::WRAPPER_PATH,
        ".claude/settings.json",
        ".claude/settings.local.json",
        ".codex/hooks.json",
        ".agents/hooks.json",
    ];
    const EXTRA_HOOK_EXACT: [&str; 6] = [
        "target/debug/bluffproof",
        "target/release/bluffproof",
        super::STAMP,
        "formal/.lake/bluffproof-session.json",
        super::SESSION,
        super::SESSION_LOCK,
    ];
    relative.starts_with(guard::GUARD_DIR)
        || HOOK_ENDS_WITH.iter().any(|name| relative.ends_with(name))
        || EXTRA_HOOK_EXACT
            .iter()
            .any(|name| relative == Path::new(name))
}

fn is_entrypoint(root: &Path, relative: &Path) -> bool {
    use crate::gherkin::compiler::{SpecsDirState, specs_dir_state};
    [
        "formal/main.lean",
        "formal/specs.lean",
        "formal/lakefile.toml",
    ]
    .iter()
    .any(|name| relative == Path::new(name))
        && specs_dir_state(root) != SpecsDirState::Empty
}

fn lean_kind(relative: &Path) -> Option<Kind> {
    if relative == Path::new("formal/specs/oraclewire.lean") {
        return Some(Kind::Wire);
    }
    let is_lean = relative.extension().is_some_and(|ext| ext == "lean");
    (is_lean && relative.starts_with("formal/specs")).then_some(Kind::Lean)
}

fn protected_lean(path: &Path) -> bool {
    fs::read_to_string(path).map_or_else(|_| exists_or_symlink(path), |s| has_generated_markers(&s))
}

fn direct_edit_preserves_generated(path: &Path, input: &Value) -> bool {
    let Ok(source) = fs::read_to_string(path) else {
        return !exists_or_symlink(path);
    };
    if !has_generated_markers(&source) {
        return true;
    }
    let replacement = if let Some(edits) = input.get("edits").and_then(Value::as_array) {
        edits.iter().try_fold(source.clone(), |current, edit| {
            simulate_edit(&current, edit)
        })
    } else {
        simulate_edit(&source, input)
    };
    preserves_generated(&source, replacement.as_deref())
}

fn preserves_generated(source: &str, replacement: Option<&str>) -> bool {
    protected_blocks(source)
        .ok()
        .flatten()
        .is_some_and(|before| {
            replacement.and_then(|after| protected_blocks(after).ok().flatten()) == Some(before)
        })
}

fn simulate_edit(source: &str, input: &Value) -> Option<String> {
    if let Some(content) = string_at(input, &["content", "Content", "CodeContent", "FileContent"]) {
        return Some(content.into());
    }
    let old = string_at(input, &["Target", "TargetContent", "old_string"])?;
    let new = string_at(input, &["Replacement", "ReplacementContent", "new_string"])?;
    if old.is_empty() || !source.contains(old) {
        return None;
    }
    let all = input.get("replace_all").and_then(Value::as_bool) == Some(true)
        || input.get("AllowMultiple").and_then(Value::as_bool) == Some(true);
    Some(if all {
        source.replace(old, new)
    } else {
        source.replacen(old, new, 1)
    })
}

const RUN_COMPILE: &str = "Update the feature with human approval, then run `bluffproof compile`. If this session cannot show the human a prompt, ask them to make the edit.";
const ENTRYPOINT_EDIT: &str =
    "Keep generated formal entrypoints intact; run 'bluffproof compile' instead.";
const GENERATED_EDIT: &str = "Edit the feature and run `bluffproof compile` to update generated Lean. Edit the model and proofs outside the generated regions.";

fn decision(agent: Agent, action: &str, reason: &str) -> HookAction {
    if agent == Agent::Codex && action == "deny" {
        return HookAction::DenyCodex(reason.to_owned());
    }
    if agent == Agent::Antigravity {
        return HookAction::Json(json!({"decision": action, "reason": reason}));
    }
    HookAction::Json(json!({"hookSpecificOutput": {
        "hookEventName": "PreToolUse",
        "permissionDecision": action,
        "permissionDecisionReason": reason
    }}))
}

const UNSURE_EDIT: &str = "Bluffproof cannot tell which files this command changes. Confirm it leaves generated Lean, feature specs, OracleWire, the formal entrypoints and the hooks alone.";

/// Codex has no way to ask, so a question becomes a denial there.
fn ask_decision(agent: Agent, reason: &str) -> HookAction {
    let action = match agent {
        Agent::Codex => "deny",
        Agent::Claude => "ask",
        Agent::Antigravity => "force_ask",
    };
    decision(agent, action, reason)
}

/// Attaches what an approval covers. A denial, as for Codex, has nothing to approve.
fn approvable(action: HookAction, scope: Scope) -> HookAction {
    match action {
        HookAction::Json(response) => HookAction::Ask(response, scope),
        other => other,
    }
}

fn feature_edit_decision(agent: Agent) -> HookAction {
    approvable(ask_decision(agent, RUN_COMPILE), Scope::Features)
}

/// A file tool changes one file, so its approval covers no other feature.
fn feature_file_decision(root: &Path, agent: Agent, target: &ClassifiedTarget) -> HookAction {
    let scope = [&target.path, &target.lexical]
        .into_iter()
        .find_map(|path| path.strip_prefix(root).ok()?.to_str())
        .map_or(Scope::Features, |path| {
            Scope::Feature(path.replace('\\', "/"))
        });
    approvable(ask_decision(agent, RUN_COMPILE), scope)
}

pub(super) fn is_feature(root: &Path, relative: &Path) -> bool {
    classify_path(root, relative) == Some(Kind::Feature)
}

// `.bluffproof.toml` can switch the hook's unsure answer to allow, so a change to it always asks,
// whatever that setting says.
const CONFIG_EDIT: &str = "Changing .bluffproof.toml changes how Bluffproof verifies this project and how this hook answers. Confirm the change.";

fn config_edit_decision(agent: Agent) -> HookAction {
    approvable(ask_decision(agent, CONFIG_EDIT), Scope::Config)
}

fn unsure_decision(root: &Path, agent: Agent) -> HookAction {
    match crate::config::Config::hook_unsure_action(root) {
        crate::config::UnsureAction::Allow => {
            HookAction::Json(allow_output(agent, Some(Event::PreToolUse)))
        }
        crate::config::UnsureAction::Ask => ask_decision(agent, UNSURE_EDIT),
    }
}

fn is_patch_tool(name: &str) -> bool {
    matches!(name, "apply_patch" | "applypatch")
}

fn is_apply_patch_payload(payload: &Value) -> bool {
    string_at(payload, &["tool_name", "toolName"]).is_some_and(is_patch_tool)
}

fn extend_patch_kinds(kinds: &mut Vec<Kind>, root: &Path, cwd: &Path, patch: &str) {
    kinds.extend(
        patch_edits(patch)
            .iter()
            .filter_map(|edit| direct_path_kind(root, cwd, edit.name))
            .map(|target| target.kind),
    );
}

fn allow(agent: Agent) -> HookAction {
    HookAction::Json(allow_output(agent, Some(Event::PreToolUse)))
}

fn pre_tool(root: &Path, cwd: &Path, agent: Agent, payload: &Value) -> HookAction {
    let input = tool_input(payload);
    let approved = spec_edits_approved();
    let is_apply_patch = is_apply_patch_payload(payload);
    let patches = native_patches(payload);
    let has_patches = !patches.is_empty();
    if let Some(result) = patches
        .into_iter()
        .find_map(|patch| patch_decision(root, cwd, agent, patch, approved))
    {
        return result;
    }
    let shell_cmd = command(input);
    if has_patches && direct_target(input).is_none() && (is_apply_patch || shell_cmd.is_none()) {
        return allow(agent);
    }
    let analysis = shell_cmd.map(|cmd| analyze_shell(root, cwd, cmd));
    let mut doubt = Doubt::default();
    for patch in analysis.iter().flat_map(|analyzed| &analyzed.patches) {
        if let Some(result) = patch_decision(root, &patch.dir, agent, &patch.text, approved) {
            if !patch.uncertain {
                return result;
            }
            doubt.forced = true;
        }
    }
    if let Some(result) = direct_target(input)
        .and_then(|path| direct_path_kind(root, cwd, path))
        .and_then(|target| direct_edit_decision(root, agent, &target, input, approved))
    {
        return result;
    }
    match (analysis, shell_cmd) {
        (Some(analyzed), Some(cmd)) if !is_apply_patch => {
            let shell = ShellContext {
                root,
                cwd,
                agent,
                approved,
            };
            shell_decision(&shell, cmd, &analyzed, doubt)
        }
        _ => allow(agent),
    }
}

/// The answer for a file tool that writes `target`, or `None` when it creates a file that needs
/// no approval.
fn direct_edit_decision(
    root: &Path,
    agent: Agent,
    target: &ClassifiedTarget,
    input: &Value,
    approved: bool,
) -> Option<HookAction> {
    let new = !exists_or_symlink(&target.path);
    Some(match target.kind {
        Kind::Hook => decision(agent, "deny", HOOK_EDIT),
        Kind::Wire => decision(agent, "deny", WIRE_EDIT),
        Kind::Entrypoint => decision(agent, "deny", ENTRYPOINT_EDIT),
        Kind::Config => config_edit_decision(agent),
        Kind::Lean | Kind::Feature if new => return None,
        Kind::Lean if !direct_edit_preserves_generated(&target.path, input) => {
            decision(agent, "deny", GENERATED_EDIT)
        }
        Kind::Feature if !approved => feature_file_decision(root, agent, target),
        Kind::Lean | Kind::Feature => allow(agent),
    })
}

/// Why a shell command may need a question rather than an answer.
#[derive(Default)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "each one is a separate doubt"
)]
struct Doubt {
    /// It edits an existing feature spec.
    feature: bool,
    /// It edits the configuration.
    config: bool,
    /// The hook lost track of a path that may be protected, whatever the command mentions.
    forced: bool,
    /// The command does something the hook does not model. It only matters when the command
    /// could reach a protected file.
    gated: bool,
}

struct ShellContext<'p> {
    root: &'p Path,
    cwd: &'p Path,
    agent: Agent,
    approved: bool,
}

/// Denies a proven write to a protected file, asks when the hook cannot tell, and allows the
/// rest.
fn shell_decision(
    shell: &ShellContext<'_>,
    command: &str,
    analyzed: &ShellAnalysis<'_>,
    mut doubt: Doubt,
) -> HookAction {
    let agent = shell.agent;
    doubt.gated |= analyzed.runs_script || analyzed.unseen_code;
    doubt.forced |= analyzed.lost;
    let denied = statement_verdicts(shell, analyzed, &mut doubt)
        .or_else(|| heredoc_program_verdicts(shell.root, analyzed, shell.approved, &mut doubt));
    if let Some(reason) = denied {
        return decision(agent, "deny", reason);
    }
    if doubt.feature {
        feature_edit_decision(agent)
    } else if doubt.config || (mentions_config(command) && (doubt.forced || doubt.gated)) {
        config_edit_decision(agent)
    } else if doubt.forced || (doubt.gated && reaches_protected(shell, command, analyzed)) {
        unsure_decision(shell.root, agent)
    } else {
        allow(agent)
    }
}

/// Whether a command that does something the hook does not model could reach a protected file.
fn reaches_protected(
    shell: &ShellContext<'_>,
    command: &str,
    analyzed: &ShellAnalysis<'_>,
) -> bool {
    mentions_strongly(command)
        || (analyzed.runs_script && mentions_protected(command))
        || inside_protected_tree(shell.root, shell.cwd)
        || analyzed.statements.iter().enumerate().any(|(at, stmt)| {
            let feeds_pipe = analyzed
                .statements
                .get(at + 1)
                .is_some_and(|next| next.piped && statement_acts(&next.words));
            inside_protected_tree(shell.root, &stmt.dir) || weakly_reaches(&stmt.words, feeds_pipe)
        })
}

/// Why a statement is denied, or `None` after noting in `doubt` what may need a question.
fn statement_verdicts(
    shell: &ShellContext<'_>,
    analyzed: &ShellAnalysis<'_>,
    doubt: &mut Doubt,
) -> Option<&'static str> {
    let (root, approved) = (shell.root, shell.approved);
    let mut seen = HashSet::new();
    let assigned = assigned_vars(&analyzed.statements);
    for stmt in &analyzed.statements {
        if bypasses_hooks(&stmt.words) {
            return Some("Keep the Bluffproof lifecycle hook installed and enabled.");
        }
        doubt.gated |= if stmt.inlined {
            // The code was expanded with the hook's environment, not the command's assignments.
            stmt.words
                .iter()
                .any(|word| uses_var(word.raw_str(), &assigned))
        } else {
            unmodelled_program(&stmt.words)
        };
        doubt.feature |= !approved && archives_verified_spec(root, &stmt.words);
        doubt.forced |= names_protected_unmodelled(root, stmt, approved, &analyzed.walk_budget);
        let mut bases = BaseCache::default();
        for operand in shell_operands(&stmt.words) {
            let (dir, base_vars) = bases.dir(&stmt.dir, operand.bases.as_ref(), &assigned);
            doubt.gated |= base_vars
                || std::iter::once(operand.raw)
                    .chain(operand.sources.iter().copied())
                    .any(|raw| uses_var(raw, &assigned));
            let key = (
                stmt.dir.clone(),
                stmt.uncertain,
                operand.raw,
                operand.op,
                (operand.recursive, operand.soft, operand.literal),
            );
            if is_plain(&operand) && !seen.insert(key) {
                continue;
            }
            let resolved = match dir {
                Some(dir) => {
                    resolve_operand(root, &dir, stmt.uncertain, &operand, &analyzed.walk_budget)
                }
                None if operand.op == ShellOp::Unseen => Resolved::forced(),
                None => Resolved::unknown(),
            };
            let denied = operand_verdict(shell, &operand, &resolved, doubt);
            if denied.is_some() {
                return denied;
            }
        }
    }
    None
}

/// Whether the same words always resolve to the same files.
fn is_plain(operand: &Operand<'_>) -> bool {
    operand.sources.is_empty() && operand.bases.is_none() && operand.op != ShellOp::Unseen
}

fn operand_verdict(
    shell: &ShellContext<'_>,
    operand: &Operand<'_>,
    resolved: &Resolved,
    doubt: &mut Doubt,
) -> Option<&'static str> {
    doubt.gated |= resolved.unknown;
    doubt.forced |= resolved.forced;
    let firm = !resolved.approximate && !operand.soft;
    for target in &resolved.targets {
        match shell_verdict(shell.root, operand.op, target, shell.approved) {
            Some(Verdict::Deny(reason)) if firm => return Some(reason),
            Some(Verdict::Deny(_)) => doubt.forced = true,
            Some(Verdict::Feature) => doubt.feature = true,
            Some(Verdict::Config) => doubt.config = true,
            None => {}
        }
    }
    None
}

/// Weighs the literal writes found in heredoc programs. A proven one from a program read on
/// stdin returns its deny reason. Any other protected one only raises the unsure answer.
fn heredoc_program_verdicts(
    root: &Path,
    analyzed: &ShellAnalysis<'_>,
    approved: bool,
    doubt: &mut Doubt,
) -> Option<&'static str> {
    let proven = analyzed
        .stdin_code_targets
        .iter()
        .map(|target| (true, target));
    let soft = analyzed.body_targets.iter().map(|target| (false, target));
    for (firm, target) in proven.chain(soft) {
        match shell_verdict(root, ShellOp::Write, target, approved) {
            Some(Verdict::Deny(reason)) if firm => return Some(reason),
            Some(Verdict::Deny(_)) => doubt.forced = true,
            Some(Verdict::Feature) => doubt.feature = true,
            Some(Verdict::Config) => doubt.config = true,
            None => {}
        }
    }
    None
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum ShellOp {
    Write,
    Remove,
    /// Writes files whose names the hook cannot see under a directory, as `tar -x` and
    /// `git pull` do. Any protected file there may be created or replaced.
    Unseen,
}

fn can_delete_orphan_lean(root: &Path, target: &ClassifiedTarget) -> bool {
    let regular = |path: &Path| {
        fs::symlink_metadata(path)
            .is_ok_and(|meta| !meta.file_type().is_symlink() && meta.is_file())
    };
    regular(&target.lexical)
        && regular(&target.path)
        && !crate::gherkin::compiler::has_matching_feature_for_lean(root, &target.lexical)
        && !crate::gherkin::compiler::has_matching_feature_for_lean(root, &target.path)
}

fn bypasses_hooks(words: &[Word]) -> bool {
    let (program, args) = shell_program(words);
    if program != "git" {
        return false;
    }
    let git = parse_git_args(args);
    if git.hook_override {
        return true;
    }
    match git.sub {
        "commit" => commit_skips_hooks(git.sub_args),
        "config" => hook_config_write(git.sub_args),
        _ => false,
    }
}

/// A git command line split at its subcommand.
struct GitArgs<'w> {
    sub: &'w str,
    /// Options before the subcommand, such as `-C dir` and `-c name=value`.
    globals: &'w [Word],
    sub_args: &'w [Word],
    /// A global option sets `core.hooksPath`.
    hook_override: bool,
}

fn parse_git_args(args: &[Word]) -> GitArgs<'_> {
    let mut hook_override = false;
    let hook_path = |value: &str| {
        value
            .split('=')
            .next()
            .is_some_and(|key| key.eq_ignore_ascii_case("core.hooksPath"))
    };
    let mut at = 0;
    while let Some(arg) = args.get(at) {
        let text = arg.as_str();
        if !text.starts_with('-') {
            return GitArgs {
                sub: text,
                globals: &args[..at],
                sub_args: &args[at + 1..],
                hook_override,
            };
        }
        let value = args.get(at + 1);
        if matches!(text, "-c" | "--config-env") {
            hook_override |= value.is_some_and(|value| hook_path(value.as_str()));
        } else if let Some(value) = text
            .strip_prefix("--config-env=")
            .or_else(|| text.strip_prefix("-c"))
        {
            hook_override |= hook_path(value);
        }
        let takes_value = matches!(
            text,
            "-C" | "-c" | "--git-dir" | "--work-tree" | "--namespace" | "--config-env"
        );
        at = (at + 1 + usize::from(takes_value)).min(args.len());
    }
    GitArgs {
        sub: "",
        globals: args,
        sub_args: &[],
        hook_override,
    }
}

fn commit_skips_hooks(args: &[Word]) -> bool {
    let mut skip_value = false;
    for arg in args.iter().take_while(|word| !word.is_redirection()) {
        let text = arg.text.as_str();
        if std::mem::take(&mut skip_value) {
            continue;
        }
        match text {
            "--" => break,
            "--no-verify" => return true,
            "--message"
            | "--file"
            | "--reuse-message"
            | "--reedit-message"
            | "--template"
            | "--author"
            | "--date"
            | "--fixup"
            | "--squash"
            | "--trailer"
            | "--cleanup"
            | "--pathspec-from-file" => skip_value = true,
            _ if !text.starts_with("--") => {
                if let Some(short) = text.strip_prefix('-') {
                    let mut flags = short.chars().peekable();
                    while let Some(flag) = flags.next() {
                        if flag == 'n' {
                            return true;
                        }
                        if "mFCctSu".contains(flag) {
                            skip_value = "mFCct".contains(flag) && flags.peek().is_none();
                            break;
                        }
                    }
                }
            }
            _ => {}
        }
    }
    false
}

fn hook_config_write(args: &[Word]) -> bool {
    let mut args = args
        .iter()
        .take_while(|word| !word.is_redirection())
        .map(Word::as_str)
        .peekable();
    let mut writes_without_value = false;
    let mut mode = None;
    while let Some(arg) = args.next() {
        match arg {
            "--get" | "--get-all" | "--get-regexp" | "--get-urlmatch" | "--list" | "-l" => {
                return false;
            }
            "-f" | "--file" | "--blob" => {
                args.next();
            }
            "--unset" | "--unset-all" => writes_without_value = true,
            "get" | "list" if mode.is_none() => return false,
            "set" | "unset" if mode.is_none() => {
                mode = Some(arg);
                writes_without_value |= arg == "unset";
            }
            arg if arg.eq_ignore_ascii_case("core.hooksPath") => {
                return writes_without_value || args.peek().is_some();
            }
            _ => {}
        }
    }
    false
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum WordRole {
    Bare,
    Quoted,
    Redirect,
}

struct Word {
    text: String,
    raw: String,
    role: WordRole,
    /// Which descriptor a redirection opens. Default for any other word.
    redirect: RedirectFd,
}

/// What a redirection opens, which decides where an interpreter reads its program from.
#[derive(Clone, Copy, Default)]
struct RedirectFd {
    /// The descriptor it opens: the number written before it, else 0 for input and 1 for output.
    fd: u32,
    /// It is a heredoc, `<<` or `<<-`.
    heredoc: bool,
    /// It copies the descriptor its target names, as `<&3` and `>&2` do.
    dup: bool,
}

impl RedirectFd {
    fn output(dup: bool) -> Self {
        Self {
            fd: 1,
            heredoc: false,
            dup,
        }
    }
}

/// A descriptor number too large to parse names no descriptor a heredoc can open.
fn descriptor_number(digits: &str) -> u32 {
    digits.parse().unwrap_or(u32::MAX)
}

impl Word {
    fn as_str(&self) -> &str {
        &self.text
    }

    fn raw_str(&self) -> &str {
        &self.raw
    }

    fn is_redirection(&self) -> bool {
        self.role == WordRole::Redirect
    }
}

/// The control operator before or after a statement. The start and end of a command count as
/// `Semi`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Sep {
    Semi,
    And,
    Or,
    Pipe,
    Background,
}

struct ScannedStmt {
    end: usize,
    before: Sep,
    after: Sep,
    words: Vec<Word>,
}

struct StatementScanner {
    statements: Vec<ScannedStmt>,
    statement: Vec<Word>,
    word: String,
    raw: String,
    role: WordRole,
    quote: Option<char>,
    ansi: bool,
    escaped: bool,
    subst_depth: usize,
    backtick: bool,
    sep: SepState,
}

/// The last control operator, and whether no word has followed it yet, which tells `||` and
/// `&&` from `|` and `&`.
#[derive(Clone, Copy)]
struct SepState {
    last: Sep,
    fresh: bool,
}

impl StatementScanner {
    fn new() -> Self {
        Self {
            statements: Vec::new(),
            statement: Vec::new(),
            word: String::new(),
            raw: String::new(),
            role: WordRole::Bare,
            quote: None,
            ansi: false,
            escaped: false,
            subst_depth: 0,
            backtick: false,
            sep: SepState {
                last: Sep::Semi,
                fresh: false,
            },
        }
    }

    fn push_word(&mut self) {
        if !self.word.is_empty() || self.role == WordRole::Quoted {
            self.statement.push(Word {
                text: std::mem::take(&mut self.word),
                raw: std::mem::take(&mut self.raw),
                role: self.role,
                redirect: RedirectFd::default(),
            });
        } else {
            self.raw.clear();
        }
        self.role = WordRole::Bare;
    }

    fn push_stmt(&mut self, end: usize, words: Vec<Word>) {
        self.statements.push(ScannedStmt {
            end,
            before: self.sep.last,
            after: Sep::Semi,
            words,
        });
        self.sep.fresh = false;
    }

    fn end_statement(&mut self, end: usize) {
        self.push_word();
        if !self.statement.is_empty() {
            let words = std::mem::take(&mut self.statement);
            self.push_stmt(end, words);
        }
    }

    /// Records a subshell boundary as a one-word statement, so `cd` inside `( ... )` can be
    /// undone at the closing parenthesis.
    fn push_marker(&mut self, marker: &str, end: usize) {
        self.end_statement(end);
        let word = Word {
            text: marker.into(),
            raw: marker.into(),
            role: WordRole::Bare,
            redirect: RedirectFd::default(),
        };
        self.push_stmt(end, vec![word]);
    }

    fn note_sep(&mut self, ch: char) {
        self.sep.last = match (ch, self.sep.fresh, self.sep.last) {
            ('|', true, Sep::Pipe) => Sep::Or,
            ('&', true, Sep::Background) => Sep::And,
            ('&', true, Sep::Pipe) | ('|', _, _) => Sep::Pipe,
            ('&', _, _) => Sep::Background,
            _ => Sep::Semi,
        };
        self.sep.fresh = true;
    }

    fn push_char(&mut self, ch: char) {
        self.word.push(ch);
        self.raw.push(ch);
    }

    /// A file descriptor number written right before a redirection, as in `2>`, belongs to the
    /// operator rather than being a word of its own. `redirect.fd` holds the default descriptor
    /// for when no number is written.
    fn push_redirect(&mut self, operator: &str, mut redirect: RedirectFd) {
        if self.role == WordRole::Bare
            && !self.word.is_empty()
            && self.raw == self.word
            && self.word.bytes().all(|b| b.is_ascii_digit())
        {
            redirect.fd = descriptor_number(&self.word);
            self.word.clear();
            self.raw.clear();
        }
        self.push_word();
        self.statement.push(Word {
            text: operator.into(),
            raw: operator.into(),
            role: WordRole::Redirect,
            redirect,
        });
    }

    /// Handles escapes and quotes. Returns false for an unquoted character.
    fn step_quoted(&mut self, ch: char) -> bool {
        if self.escaped {
            if ch != '\n' {
                self.word.push(ch);
                self.raw.push('\\');
                self.raw.push(ch);
            }
            self.escaped = false;
        } else if ch == '\\' && (self.quote != Some('\'') || self.ansi) {
            self.escaped = true;
            self.role = WordRole::Quoted;
        } else if self.quote == Some(ch) {
            self.raw.push(ch);
            self.quote = None;
            self.ansi = false;
        } else if self.quote.is_some() {
            self.push_char(ch);
        } else if ch == '\''
            && self.word.ends_with('$')
            && opens_ansi_quote(self.raw.as_bytes(), self.raw.len())
        {
            // ANSI-C `$'...'` honours backslash escapes, so `$'\''` is a single quote.
            self.word.pop();
            self.raw.push(ch);
            self.quote = Some(ch);
            self.ansi = true;
            self.role = WordRole::Quoted;
        } else if matches!(ch, '\'' | '"') {
            self.quote = Some(ch);
            self.raw.push(ch);
            self.role = WordRole::Quoted;
        } else {
            return false;
        }
        true
    }

    fn opens_substitution(&self) -> bool {
        self.raw.ends_with(['$', '<'])
            || (self.word.is_empty() && self.statement.last().is_some_and(Word::is_redirection))
    }

    /// Handles a character inside `$(...)` or backticks. Returns false outside them.
    fn step_substitution(&mut self, ch: char) -> bool {
        if self.backtick {
            self.backtick = ch != '`';
        } else if self.subst_depth > 0 {
            match ch {
                '(' => self.subst_depth += 1,
                ')' => self.subst_depth -= 1,
                _ => {}
            }
        } else if ch == '(' && self.opens_substitution() {
            self.subst_depth = 1;
        } else if ch == '`' {
            self.backtick = true;
        } else {
            return false;
        }
        self.push_char(ch);
        true
    }
}

fn shell_statements_with_ends(command: &str) -> Vec<ScannedStmt> {
    scan_statements(command).0
}

/// The statements of `command`, and whether it ends outside any quote, escape or substitution.
fn scan_statements(command: &str) -> (Vec<ScannedStmt>, bool) {
    let mut sc = StatementScanner::new();
    let mut iter = command.char_indices().peekable();
    while let Some((idx, ch)) = iter.next() {
        let end = idx + ch.len_utf8();
        if sc.step_quoted(ch) || sc.step_substitution(ch) {
            continue;
        }
        let next = iter.peek().map(|&(_, next)| next);
        if ch == '(' && sc.word.is_empty() {
            sc.push_marker("(", end);
        } else if ch == ')' {
            sc.push_marker(")", end);
        } else if ch == '&' && next == Some('>') {
            iter.next();
            iter.next_if(|&(_, next)| next == '>');
            sc.push_redirect(">", RedirectFd::output(false));
        } else if matches!(ch, ';' | '|' | '&' | '\n') {
            sc.end_statement(end);
            sc.note_sep(ch);
        } else if ch == '>' {
            let dup = iter
                .next_if(|&(_, next)| matches!(next, '>' | '|' | '&'))
                .is_some_and(|(_, next)| next == '&');
            sc.push_redirect(">", RedirectFd::output(dup));
        } else if ch == '<' && next != Some('(') {
            let mut extra = 0;
            while iter.next_if(|&(_, next)| next == '<').is_some() {
                extra += 1;
            }
            let read_write = iter.next_if(|&(_, next)| next == '>').is_some();
            let dup = iter.next_if(|&(_, next)| next == '&').is_some();
            let operator = match (read_write, extra) {
                (true, _) => ">",
                (false, 2) => "<<<",
                (false, _) => "<",
            };
            sc.push_redirect(
                operator,
                RedirectFd {
                    fd: 0,
                    heredoc: !read_write && extra == 1,
                    dup,
                },
            );
        } else if ch == '#'
            && ((sc.word.is_empty() && sc.role == WordRole::Bare) || sc.raw.ends_with("=("))
        {
            while iter.peek().is_some_and(|&(_, next)| next != '\n') {
                iter.next();
            }
        } else if ch.is_whitespace() {
            sc.push_word();
        } else {
            sc.push_char(ch);
        }
    }
    let closed = sc.quote.is_none() && !sc.escaped && sc.subst_depth == 0 && !sc.backtick;
    sc.end_statement(command.len());
    let tail = if sc.sep.fresh { sc.sep.last } else { Sep::Semi };
    let mut statements = sc.statements;
    for i in 1..statements.len() {
        statements[i - 1].after = statements[i].before;
    }
    if let Some(last) = statements.last_mut() {
        last.after = tail;
    }
    (statements, closed)
}

fn shell_statements(command: &str) -> Vec<Vec<Word>> {
    shell_statements_with_ends(command)
        .into_iter()
        .map(|stmt| stmt.words)
        .collect()
}

/// Wrappers that run a later word as the program: the options of each that take a value, then
/// how many positional arguments come before the program, such as the duration of `timeout`.
const SHELL_WRAPPERS: [(&str, &[&str], usize); 12] = [
    ("env", &["-u", "-C", "-S"], 0),
    (
        "sudo",
        &["-u", "-g", "-C", "-D", "-h", "-p", "-r", "-t", "-U", "-T"],
        0,
    ),
    ("doas", &["-u", "-C"], 0),
    ("command", &[], 0),
    ("exec", &["-a"], 0),
    ("time", &[], 0),
    ("builtin", &[], 0),
    ("nohup", &[], 0),
    ("nice", &["-n"], 0),
    ("coproc", &[], 0),
    ("stdbuf", &["-i", "-o", "-e"], 0),
    ("timeout", &["-s", "-k", "--signal", "--kill-after"], 1),
];

fn shell_program_word_index(words: &[Word]) -> Option<usize> {
    let mut wrapper: Option<(&[&str], usize)> = None;
    let mut i = 0;
    while i < words.len() {
        let word = &words[i];
        let text = word.as_str();
        if word.is_redirection() || (word.role == WordRole::Bare && text == "function") {
            i += 2;
        } else if (word.role == WordRole::Bare
            && matches!(
                text,
                "{" | "}" | "!" | "if" | "then" | "else" | "elif" | "do" | "while" | "until"
            ))
            || (text.contains('=') && !text.starts_with('-'))
        {
            i += 1;
        } else if let Some(&(_, takes_value, positional)) = SHELL_WRAPPERS
            .iter()
            .find(|(name, ..)| Some(*name) == text.rsplit('/').next())
        {
            wrapper = Some((takes_value, positional));
            i += 1;
        } else if let Some((takes_value, positional)) = wrapper.as_mut() {
            if text.starts_with('-') {
                i += if takes_value.contains(&text) { 2 } else { 1 };
            } else if *positional > 0 {
                *positional -= 1;
                i += 1;
            } else {
                return Some(i);
            }
        } else {
            return Some(i);
        }
    }
    None
}

fn shell_program(words: &[Word]) -> (&str, &[Word]) {
    shell_program_word_index(words).map_or(("", &[]), |index| {
        (
            words[index].text.rsplit('/').next().unwrap_or(""),
            &words[index + 1..],
        )
    })
}

/// The shell's working directory as far as the hook can follow it.
#[derive(Clone)]
struct DirState {
    path: PathBuf,
    /// A directory change the hook could not follow ran, so relative paths are not certain.
    uncertain: bool,
    /// A `cd` ran after `&&`, so the directory is certain only until that list ends.
    chained_cd: bool,
    /// CDPATH is set, so `cd name` may not mean `./name`.
    cdpath: bool,
    blocks: Blocks,
}

/// A stack of depths that clones in constant time, so saving the block state at every subshell
/// and heredoc stays linear however many function bodies are open. Popped entries stay in the
/// shared arena and are only unlinked.
#[derive(Clone, Default)]
struct SharedStack {
    arena: Rc<RefCell<Vec<(usize, usize)>>>,
    /// One past the index of the top entry, or 0 when the stack is empty.
    top: usize,
}

impl SharedStack {
    fn push(&mut self, value: usize) {
        let mut arena = self.arena.borrow_mut();
        arena.push((value, self.top));
        self.top = arena.len();
    }

    fn entry(&self) -> Option<(usize, usize)> {
        let index = self.top.checked_sub(1)?;
        self.arena.borrow().get(index).copied()
    }

    fn last(&self) -> Option<usize> {
        self.entry().map(|(value, _)| value)
    }

    fn pop(&mut self) {
        if let Some((_, below)) = self.entry() {
            self.top = below;
        }
    }

    fn is_empty(&self) -> bool {
        self.top == 0
    }
}

/// Compound commands open at the current statement.
#[derive(Clone, Default)]
struct Blocks {
    /// Open `if`, `while`, `until`, `for`, `select` and `case` blocks.
    control_depth: usize,
    brace_depth: usize,
    /// The brace depths at which function bodies opened.
    function_braces: SharedStack,
    function_pending: bool,
}

impl Blocks {
    fn track(&mut self, words: &[Word]) {
        fn bare(word: &Word) -> Option<&str> {
            (word.role == WordRole::Bare).then(|| word.as_str())
        }
        match words.first().and_then(bare) {
            Some("if" | "while" | "until" | "for" | "select" | "case") => self.control_depth += 1,
            Some("fi" | "done" | "esac") => {
                self.control_depth = self.control_depth.saturating_sub(1);
            }
            Some("function") => self.function_pending = true,
            Some(name) if words.len() == 1 && name.ends_with('(') => self.function_pending = true,
            Some("}") => {
                if self.function_braces.last() == Some(self.brace_depth) {
                    self.function_braces.pop();
                }
                self.brace_depth = self.brace_depth.saturating_sub(1);
            }
            _ => {}
        }
        let leading = shell_program_word_index(words).unwrap_or(words.len());
        for word in &words[..leading] {
            if bare(word) == Some("{") {
                self.brace_depth += 1;
                if std::mem::take(&mut self.function_pending) {
                    self.function_braces.push(self.brace_depth);
                }
            }
        }
    }

    /// Whether a command here runs only on some paths, or only when a function is called.
    fn conditional(&self) -> bool {
        self.control_depth > 0 || !self.function_braces.is_empty()
    }
}

enum CdTarget {
    Known { path: PathBuf, absolute: bool },
    Unknown,
}

fn cd_target(dir: &Path, program: &str, args: &[Word], cdpath: bool) -> CdTarget {
    if program == "popd" {
        return CdTarget::Unknown;
    }
    let operand = args
        .iter()
        .take_while(|arg| !arg.is_redirection())
        .skip_while(|arg| matches!(arg.as_str(), "-L" | "-P" | "-e" | "-@"))
        .find(|arg| arg.as_str() != "--");
    let raw = match operand {
        None if program == "cd" => "~",
        None => return CdTarget::Unknown,
        Some(word) => word.raw_str(),
    };
    let stack_entry = program == "pushd" && raw.starts_with(['+', '-']);
    if raw == "-" || stack_entry {
        return CdTarget::Unknown;
    }
    let Some(expanded) = expand_shell_word(dir, raw, false) else {
        return CdTarget::Unknown;
    };
    let target = dir.join(&expanded.text);
    // With CDPATH set, a bare relative name may resolve under any CDPATH entry first.
    let searched = cdpath
        && !expanded.text.starts_with('/')
        && !expanded.text.starts_with("./")
        && !expanded.text.starts_with("../")
        && !matches!(expanded.text.as_str(), "." | "..");
    let flags = &expanded.flags;
    if flags.wildcard || flags.complex || flags.unresolved || searched || !target.is_dir() {
        return CdTarget::Unknown;
    }
    CdTarget::Known {
        path: fs::canonicalize(&target).unwrap_or(target),
        absolute: Path::new(&expanded.text).is_absolute(),
    }
}

impl DirState {
    fn new(path: PathBuf) -> Self {
        Self {
            path,
            uncertain: false,
            chained_cd: false,
            cdpath: env::var_os("CDPATH").is_some_and(|value| !value.is_empty()),
            blocks: Blocks::default(),
        }
    }

    /// Follows block structure and `cd`, `pushd` and `popd`. Returns the directory the statement
    /// itself runs in and whether that directory is uncertain.
    fn step(&mut self, stmt: &ScannedStmt) -> (PathBuf, bool) {
        if matches!(stmt.before, Sep::Semi | Sep::Background)
            && std::mem::take(&mut self.chained_cd)
        {
            self.uncertain = true;
        }
        let own = (self.path.clone(), self.uncertain);
        self.cdpath |= stmt
            .words
            .iter()
            .any(|word| word.as_str().starts_with("CDPATH="));
        self.blocks.track(&stmt.words);
        self.change_dir(stmt);
        own
    }

    fn change_dir(&mut self, stmt: &ScannedStmt) {
        let (program, args) = shell_program(&stmt.words);
        if !matches!(program, "cd" | "pushd" | "popd") {
            return;
        }
        // In a pipeline or in the background the change happens in a subshell.
        if stmt.before == Sep::Pipe || matches!(stmt.after, Sep::Pipe | Sep::Background) {
            return;
        }
        let target = if self.blocks.conditional() || stmt.before == Sep::Or {
            CdTarget::Unknown
        } else {
            cd_target(&self.path, program, args, self.cdpath)
        };
        match target {
            CdTarget::Known { path, absolute } => {
                self.path = path;
                self.uncertain &= !absolute;
                self.chained_cd = stmt.before == Sep::And;
            }
            CdTarget::Unknown => self.uncertain = true,
        }
    }
}

fn subshell_marker(words: &[Word]) -> Option<&str> {
    match words {
        [word] if word.role == WordRole::Bare && matches!(word.as_str(), "(" | ")") => {
            Some(word.as_str())
        }
        _ => None,
    }
}

fn is_closed_safe_patch(command: &str, span: &HeredocSpan) -> bool {
    span.role == HeredocRole::SafePatch
        && span.after_delim.is_some()
        && command[span.body_start..span.body_end]
            .trim_start()
            .starts_with("*** Begin Patch")
}

struct ShellStmt {
    dir: PathBuf,
    /// The hook lost track of the working directory before this statement.
    uncertain: bool,
    words: Vec<Word>,
    /// Its standard input comes from a pipe.
    piped: bool,
    /// It runs shell code given as arguments, which the hook read as statements of their own.
    inlined: bool,
}

struct ShellPatch<'a> {
    dir: PathBuf,
    uncertain: bool,
    text: Cow<'a, str>,
}

struct ShellAnalysis<'a> {
    root: PathBuf,
    /// The substitution depth of the command, which is above zero for code a shell runs from
    /// its arguments.
    base_depth: usize,
    statements: Vec<ShellStmt>,
    patches: Vec<ShellPatch<'a>>,
    /// Literal paths that heredoc text near an interpreter writes, when the body may be data for
    /// a named script or its directory is uncertain. They raise a question, never a denial.
    body_targets: Vec<ClassifiedTarget>,
    /// Literal paths that a program read from a heredoc writes, as in `python3 - <<'EOF'`. The
    /// body is the program, so these are read like `python3 -c` code and a protected one is
    /// denied.
    stdin_code_targets: Vec<ClassifiedTarget>,
    /// A heredoc feeds code that writes files to an interpreter, which the hook reads only for
    /// literal paths.
    runs_script: bool,
    /// Code may run that the hook cannot read: a heredoc fed to a program the hook does not
    /// know, or shell code whose text depends on an expansion the hook cannot resolve.
    unseen_code: bool,
    /// A shell runs code the hook cannot read: piped in, unparsable, nested too deep, or sent to
    /// another host as an `ssh` heredoc. The answer is the unsure one whatever the command names.
    lost: bool,
    /// The last heredoc header line checked for an interpreter, as an absolute range, and the
    /// answer. Many heredocs can share one line, so each line is read once.
    header_line: Option<(Range<usize>, bool)>,
    /// Directory entries the command's operand walks may still read, shared by all of them so a
    /// long list of large directories stays fast.
    walk_budget: Cell<usize>,
}

const MAX_HEREDOC_NESTING: usize = 4;

type DirCheckpoint = (usize, PathBuf, bool);

fn analyze_chunk_stmts<'a>(
    cmd: &'a str,
    base_off: usize,
    dir: &mut DirState,
    range: Range<usize>,
    dir_checkpoints: &mut Vec<DirCheckpoint>,
    out: &mut ShellAnalysis<'a>,
) {
    if range.start >= range.end {
        return;
    }
    let mut subshells = Vec::new();
    for stmt in shell_statements_with_ends(&cmd[range.clone()]) {
        let at = base_off + range.start + stmt.end;
        match subshell_marker(&stmt.words) {
            Some("(") => {
                subshells.push(dir.clone());
                continue;
            }
            Some(_) => {
                if let Some(outer) = subshells.pop() {
                    *dir = outer;
                    dir_checkpoints.push((at, dir.path.clone(), dir.uncertain));
                }
                continue;
            }
            None => {}
        }
        let (stmt_dir, uncertain) = dir.step(&stmt);
        if stmt_dir != dir.path || uncertain != dir.uncertain {
            dir_checkpoints.push((at, dir.path.clone(), dir.uncertain));
        }
        let stmt = ShellStmt {
            dir: stmt_dir,
            uncertain,
            piped: stmt.before == Sep::Pipe,
            inlined: false,
            words: stmt.words,
        };
        push_statement(stmt, out.base_depth, out);
    }
}

fn push_patch_args(stmt: &ShellStmt, out: &mut ShellAnalysis<'_>) {
    let (program, args) = shell_program(&stmt.words);
    if is_patch_tool(program) {
        for arg in args {
            if let Some(pos) = arg.text.find("*** Begin Patch") {
                out.patches.push(ShellPatch {
                    dir: stmt.dir.clone(),
                    uncertain: stmt.uncertain,
                    text: Cow::Owned(arg.text[pos..].to_owned()),
                });
            }
        }
    }
}

fn push_statement(mut stmt: ShellStmt, depth: usize, out: &mut ShellAnalysis<'_>) {
    push_patch_args(&stmt, out);
    for word in &stmt.words {
        push_substitution_statements(word.raw_str(), &stmt.dir, stmt.uncertain, depth, out);
    }
    stmt.inlined = push_inline_shell(&stmt, depth, out);
    out.statements.push(stmt);
}

const POSIX_SHELLS: [&str; 6] = ["bash", "sh", "zsh", "dash", "ksh", "ash"];

/// Shell code a statement runs from its arguments or its input.
enum InlineShell<'w> {
    None,
    /// The words whose expanded texts, joined by spaces, are the code, as with `bash -c` and
    /// `eval`.
    Code(Vec<&'w Word>),
    /// Code the hook cannot see, such as a script piped into a shell.
    Hidden,
}

/// The arguments and the input of a shell or of `eval`.
#[derive(Default)]
struct ShellCall<'w> {
    /// The arguments that are no options: a script file or code, and its own arguments.
    operands: Vec<&'w Word>,
    here_string: Option<&'w Word>,
    /// `-c`: the first operand is code.
    command_mode: bool,
    /// `-s` or `-`: the code comes from the input.
    stdin_mode: bool,
    /// The input comes from another program.
    piped: bool,
}

impl<'w> ShellCall<'w> {
    fn parse(args: &'w [Word], mut options: bool, piped: bool) -> Self {
        let mut call = Self {
            piped,
            ..Self::default()
        };
        let mut i = 0;
        while let Some(arg) = args.get(i) {
            let text = arg.as_str();
            i += 1;
            if arg.is_redirection() {
                let target = args.get(i).filter(|word| !word.is_redirection());
                call.redirect(text, target);
                i += usize::from(target.is_some());
            } else if options && matches!(text, "--" | "-") {
                options = false;
                call.stdin_mode |= text == "-";
            } else if options && takes_a_value(text) {
                i += 1;
            } else if options && text.len() > 1 && text.starts_with(['-', '+']) {
                call.flags(text);
            } else {
                options = false;
                call.operands.push(arg);
            }
        }
        call
    }

    fn redirect(&mut self, operator: &str, target: Option<&'w Word>) {
        if operator == "<<<" {
            self.here_string = target;
        } else if operator == "<" {
            self.piped |= target.is_some_and(is_generated);
        }
    }

    fn flags(&mut self, text: &str) {
        if !text.starts_with("--") {
            self.command_mode |= text[1..].contains('c');
            self.stdin_mode |= text[1..].contains('s');
        }
    }

    /// What a POSIX shell runs with these arguments, apart from a script file.
    fn code(self) -> InlineShell<'w> {
        let first = self.operands.first().copied();
        if self.command_mode {
            return first.map_or(InlineShell::None, |script| InlineShell::Code(vec![script]));
        }
        if !self.stdin_mode && first.is_some_and(is_generated) {
            return InlineShell::Hidden;
        }
        let reads_stdin = self.stdin_mode
            || first.is_none_or(|file| matches!(file.as_str(), "/dev/stdin" | "/dev/fd/0"));
        match (reads_stdin, self.here_string) {
            (true, Some(word)) => InlineShell::Code(vec![word]),
            (true, None) if self.piped => InlineShell::Hidden,
            _ => InlineShell::None,
        }
    }
}

/// Whether the shell option takes the next argument as its value.
fn takes_a_value(option: &str) -> bool {
    matches!(
        option,
        "-o" | "+o" | "-O" | "+O" | "--rcfile" | "--init-file"
    )
}

/// Whether another program writes what the word stands for.
fn is_generated(word: &Word) -> bool {
    let raw = word.raw_str();
    raw.starts_with("<(") || raw.contains("$(") || raw.contains('`')
}

fn inline_shell(words: &[Word], piped: bool) -> InlineShell<'_> {
    let (program, args) = shell_program(words);
    let call = ShellCall::parse(args, program != "eval", piped);
    if program == "eval" {
        InlineShell::Code(call.operands)
    } else if POSIX_SHELLS.contains(&program) {
        call.code()
    } else {
        InlineShell::None
    }
}

/// Reads the code a shell runs from its arguments as statements of their own, within the
/// substitution depth and walk budgets. Returns whether the statement runs such code.
fn push_inline_shell(stmt: &ShellStmt, depth: usize, out: &mut ShellAnalysis<'_>) -> bool {
    let words = match inline_shell(&stmt.words, stmt.piped) {
        InlineShell::None => return false,
        InlineShell::Hidden => {
            out.lost = true;
            return true;
        }
        InlineShell::Code(words) => words,
    };
    let mut script = String::new();
    for word in words {
        match expand_shell_word(&stmt.dir, word.raw_str(), true) {
            Some(expanded) if !expanded.flags.unresolved => {
                if !script.is_empty() {
                    script.push(' ');
                }
                script.push_str(&expanded.text);
            }
            _ => {
                out.unseen_code = true;
                return true;
            }
        }
    }
    if depth + 1 >= MAX_SHELL_EXPANSION_DEPTH || !scan_statements(&script).1 {
        out.lost = true;
        return true;
    }
    let root = out.root.clone();
    let scope = ShellScope {
        cwd: &stmt.dir,
        uncertain: stmt.uncertain,
        depth: depth + 1,
        walk_budget: out.walk_budget.get(),
    };
    let inner = analyze_shell_at(&root, &scope, &script);
    out.walk_budget.set(inner.walk_budget.get());
    // The inner code inherits the pipe, so a shell in it may read the piped script.
    out.lost |= stmt.piped
        && inner
            .statements
            .iter()
            .any(|inner| matches!(inline_shell(&inner.words, true), InlineShell::Hidden));
    out.statements.extend(inner.statements);
    out.patches
        .extend(inner.patches.into_iter().map(|patch| ShellPatch {
            dir: patch.dir,
            uncertain: patch.uncertain,
            text: Cow::Owned(patch.text.into_owned()),
        }));
    out.body_targets.extend(inner.body_targets);
    out.stdin_code_targets.extend(inner.stdin_code_targets);
    out.runs_script |= inner.runs_script;
    out.unseen_code |= inner.unseen_code;
    out.lost |= inner.lost;
    true
}

/// The scanner keeps `$(...)`, `<(...)`, `>(...)` and backticks inside one word, so the commands
/// they run are read here. Each runs in a subshell, so a `cd` inside one does not leak out.
fn push_substitution_statements(
    raw: &str,
    dir: &Path,
    uncertain: bool,
    depth: usize,
    out: &mut ShellAnalysis<'_>,
) {
    if depth >= MAX_SHELL_EXPANSION_DEPTH {
        push_flattened_statements(raw, dir, uncertain, out);
        return;
    }
    for body in substitution_bodies(raw) {
        let body = without_data_heredocs(body, dir, uncertain, depth, out);
        let mut sub = DirState::new(dir.to_path_buf());
        sub.uncertain = uncertain;
        let mut subshells = Vec::new();
        for stmt in shell_statements_with_ends(&body) {
            match subshell_marker(&stmt.words) {
                Some("(") => {
                    subshells.push(sub.clone());
                    continue;
                }
                Some(_) => {
                    if let Some(outer) = subshells.pop() {
                        sub = outer;
                    }
                    continue;
                }
                None => {}
            }
            let (stmt_dir, uncertain) = sub.step(&stmt);
            let stmt = ShellStmt {
                dir: stmt_dir,
                uncertain,
                piped: stmt.before == Sep::Pipe,
                inlined: false,
                words: stmt.words,
            };
            push_statement(stmt, depth + 1, out);
        }
    }
}

/// A substitution body without the heredoc bodies that a data program such as `cat` only reads,
/// as in `git commit -m "$(cat <<'EOF' ... EOF)"`. An unquoted body still runs its own
/// substitutions, so those are read here.
fn without_data_heredocs<'b>(
    body: &'b str,
    dir: &Path,
    uncertain: bool,
    depth: usize,
    out: &mut ShellAnalysis<'_>,
) -> Cow<'b, str> {
    let spans = find_heredocs(body, false);
    if !spans.iter().any(|span| span.role.unrun_body().is_some()) {
        return Cow::Borrowed(body);
    }
    let mut kept = String::with_capacity(body.len());
    let mut cursor = 0;
    for span in spans {
        let Some(quoted) = span.role.unrun_body() else {
            continue;
        };
        out.unseen_code |= matches!(span.role, HeredocRole::Code { .. });
        out.lost |= matches!(span.role, HeredocRole::Remote { .. });
        let text = &body[span.body_start..span.body_end];
        if let HeredocRole::Code {
            stdin_program: true,
            moves_dir,
            ..
        } = span.role
        {
            stdin_program_targets(text, dir, uncertain || moves_dir, out);
        }
        if !quoted {
            push_substitution_statements(
                &text.replace(['\'', '"'], " "),
                dir,
                uncertain,
                depth + 1,
                out,
            );
        }
        kept.push_str(&body[cursor..span.body_start.max(cursor)]);
        cursor = span.after_delim.unwrap_or(span.body_end).max(cursor);
    }
    kept.push_str(&body[cursor..]);
    Cow::Owned(kept)
}

/// Past the nesting limit every paren and backtick becomes a statement break, so the deepest
/// commands are still checked. Subshell scope is lost here, so a statement after any directory
/// change counts as uncertain.
fn push_flattened_statements(raw: &str, dir: &Path, uncertain: bool, out: &mut ShellAnalysis<'_>) {
    let flat = raw.replace(['(', ')', '`'], "\n");
    let mut state = DirState::new(dir.to_path_buf());
    state.uncertain = uncertain;
    for stmt in shell_statements_with_ends(&flat) {
        let (stmt_dir, stmt_uncertain) = state.step(&stmt);
        let stmt = ShellStmt {
            uncertain: stmt_uncertain || stmt_dir != dir,
            dir: stmt_dir,
            piped: stmt.before == Sep::Pipe,
            inlined: false,
            words: stmt.words,
        };
        push_patch_args(&stmt, out);
        out.lost |= !matches!(inline_shell(&stmt.words, stmt.piped), InlineShell::None);
        out.statements.push(stmt);
    }
}

/// Bodies of the command and process substitutions in one word's raw text. A word that starts
/// with `(` is the body of a process substitution whose `<` or `>` the scanner read as a redirect.
fn substitution_bodies(raw: &str) -> Vec<&str> {
    let bytes = raw.as_bytes();
    let mut bodies = Vec::new();
    let mut quote: Option<u8> = None;
    let mut ansi = false;
    let mut i = 0;
    while i < bytes.len() {
        let byte = bytes[i];
        if byte == b'\\' && (quote != Some(b'\'') || ansi) {
            i += 2;
            continue;
        }
        if quote == Some(b'\'') {
            if byte == b'\'' {
                quote = None;
                ansi = false;
            }
            i += 1;
            continue;
        }
        let opens_paren = (i == 0 && byte == b'(')
            || (byte == b'(' && i > 0 && matches!(bytes[i - 1], b'$' | b'<' | b'>'));
        if opens_paren {
            let end = matching_paren(bytes, i + 1);
            bodies.push(&raw[i + 1..end]);
            i = end + 1;
        } else if byte == b'`' {
            let end = closing_backtick(bytes, i + 1);
            bodies.push(&raw[i + 1..end]);
            i = end + 1;
        } else if byte == b'"' {
            quote = if quote == Some(b'"') {
                None
            } else {
                Some(b'"')
            };
            i += 1;
        } else if byte == b'\'' && quote.is_none() {
            ansi = opens_ansi_quote(bytes, i);
            quote = Some(b'\'');
            i += 1;
        } else {
            i += 1;
        }
    }
    bodies
}

/// Offset of the `)` that closes a paren whose body starts at `i`, or the end of `bytes`.
fn matching_paren(bytes: &[u8], mut i: usize) -> usize {
    let mut depth = 1usize;
    let mut quote: Option<u8> = None;
    while i < bytes.len() {
        let byte = bytes[i];
        if byte == b'\\' && quote != Some(b'\'') {
            i += 2;
            continue;
        }
        match (quote, byte) {
            (Some(q), _) if byte == q => quote = None,
            (None, b'\'' | b'"') => quote = Some(byte),
            (None, b'(') => depth += 1,
            (None, b')') => {
                depth -= 1;
                if depth == 0 {
                    return i;
                }
            }
            _ => {}
        }
        i += 1;
    }
    bytes.len()
}

fn closing_backtick(bytes: &[u8], mut i: usize) -> usize {
    while i < bytes.len() {
        match bytes[i] {
            b'\\' => i += 2,
            b'`' => return i,
            _ => i += 1,
        }
    }
    bytes.len()
}

fn header_runs_interpreter(
    cmd: &str,
    base_off: usize,
    op_pos: usize,
    out: &mut ShellAnalysis<'_>,
) -> bool {
    if let Some((line, answer)) = &out.header_line
        && line.contains(&(base_off + op_pos))
    {
        return *answer;
    }
    let line_start = cmd[..op_pos].rfind('\n').map_or(0, |pos| pos + 1);
    let line_end = cmd[op_pos..]
        .find('\n')
        .map_or(cmd.len(), |rel| op_pos + rel);
    let header = &cmd[line_start..line_end];
    let answer = ["python", "node", "ruby", "perl"]
        .iter()
        .any(|program| header.contains(program));
    out.header_line = Some(((base_off + line_start)..(base_off + line_end), answer));
    answer
}

fn header_script_targets(
    root: &Path,
    header_dir: &DirState,
    cmd: &str,
    base_off: usize,
    span: &HeredocSpan,
    out: &mut ShellAnalysis<'_>,
) {
    let body = &cmd[span.body_start..span.body_end];
    if let HeredocRole::Code {
        stdin_program: true,
        moves_dir,
        ..
    } = span.role
    {
        stdin_program_targets(
            body,
            &header_dir.path,
            header_dir.uncertain || moves_dir,
            out,
        );
        return;
    }
    if !inline_script_writes(body) || !header_runs_interpreter(cmd, base_off, span.op_pos, out) {
        return;
    }
    out.runs_script = true;
    let targets: Vec<_> = script_paths(body)
        .flat_map(|name| resolve_literal(root, &header_dir.path, name, &out.walk_budget).targets)
        .collect();
    out.body_targets.extend(targets);
}

/// Reads a program an interpreter takes from a heredoc the way `python3 -c` code is read: a
/// literal path it writes is a proven target. A relative path from a directory the hook lost
/// track of, or a loose glob match, is only a question.
fn stdin_program_targets(body: &str, dir: &Path, uncertain: bool, out: &mut ShellAnalysis<'_>) {
    if !inline_script_writes(body) {
        return;
    }
    out.runs_script = true;
    for name in script_paths(body) {
        let resolved = resolve_literal(&out.root, dir, name, &out.walk_budget);
        let lost_dir = uncertain && Path::new(name).is_relative();
        if resolved.approximate || lost_dir {
            out.body_targets.extend(resolved.targets);
        } else {
            out.stdin_code_targets.extend(resolved.targets);
        }
    }
}

struct ShellWalkCtx<'r, 'a, 'b> {
    root: &'r Path,
    base_off: usize,
    depth: usize,
    dir_checkpoints: &'b mut Vec<DirCheckpoint>,
    covered: &'b mut Vec<Range<usize>>,
    body_bounds: &'b mut [Vec<Range<usize>>; MAX_HEREDOC_NESTING + 1],
    out: &'b mut ShellAnalysis<'a>,
}

impl ShellWalkCtx<'_, '_, '_> {
    fn cover(&mut self, span: &HeredocSpan) {
        self.covered
            .push((self.base_off + span.body_start)..(self.base_off + span.body_end));
    }
}

fn analyze_safe_patch_span<'a>(
    cmd: &'a str,
    dir: &mut DirState,
    span: &HeredocSpan,
    cursor: usize,
    ctx: &mut ShellWalkCtx<'_, 'a, '_>,
) -> usize {
    analyze_chunk_stmts(
        cmd,
        ctx.base_off,
        dir,
        cursor..span.op_pos,
        ctx.dir_checkpoints,
        ctx.out,
    );
    let header_dir = dir.clone();
    let op_end = span.op_end.max(cursor);
    let body_start = span.body_start.max(op_end);
    analyze_chunk_stmts(
        cmd,
        ctx.base_off,
        dir,
        op_end..body_start,
        ctx.dir_checkpoints,
        ctx.out,
    );
    ctx.cover(span);
    ctx.out.patches.push(ShellPatch {
        dir: header_dir.path,
        uncertain: header_dir.uncertain,
        text: Cow::Borrowed(&cmd[span.body_start..span.body_end]),
    });
    span.after_delim.unwrap_or(span.body_end).max(body_start)
}

/// The directory a heredoc body starts in. A program the hook does not know may run it from
/// anywhere, so the body's relative paths are uncertain.
fn foreign_body_dir(role: HeredocRole, mut dir: DirState, out: &mut ShellAnalysis<'_>) -> DirState {
    if role == HeredocRole::Foreign {
        dir.uncertain = true;
        out.unseen_code = true;
    }
    dir
}

/// Reads a heredoc body as the commands it may run.
fn analyze_heredoc_body<'a>(
    cmd: &'a str,
    dir: &mut DirState,
    header_dir: DirState,
    has_patch_override: bool,
    span: &HeredocSpan,
    ctx: &mut ShellWalkCtx<'_, 'a, '_>,
) {
    let body = &cmd[span.body_start..span.body_end];
    match span.role {
        // A program that only reads its input never runs a quoted body. An unquoted body still
        // expands its substitutions, and a quote there is an ordinary character.
        HeredocRole::Data { quoted }
        | HeredocRole::Code { quoted, .. }
        | HeredocRole::Remote { quoted } => {
            ctx.cover(span);
            ctx.out.unseen_code |= matches!(span.role, HeredocRole::Code { .. });
            ctx.out.lost |= matches!(span.role, HeredocRole::Remote { .. });
            if !quoted {
                let text = body.replace(['\'', '"'], " ");
                let depth = ctx.out.base_depth;
                push_substitution_statements(
                    &text,
                    &header_dir.path,
                    header_dir.uncertain,
                    depth,
                    ctx.out,
                );
            }
        }
        _ if ctx.depth >= MAX_HEREDOC_NESTING => {
            // Past the nesting limit, read the body as plain statements instead of skipping it.
            let mut body_dir = foreign_body_dir(span.role, header_dir, ctx.out);
            analyze_chunk_stmts(
                cmd,
                ctx.base_off,
                &mut body_dir,
                span.body_start..span.body_end,
                ctx.dir_checkpoints,
                ctx.out,
            );
        }
        _ if span.body_start < span.body_end => {
            let mut nested = ShellWalkCtx {
                root: ctx.root,
                base_off: ctx.base_off + span.body_start,
                depth: ctx.depth + 1,
                dir_checkpoints: ctx.dir_checkpoints,
                covered: ctx.covered,
                body_bounds: ctx.body_bounds,
                out: ctx.out,
            };
            if span.role == HeredocRole::DotSource {
                analyze_shell_inner(body, dir, has_patch_override, &mut nested);
            } else {
                let mut body_dir = foreign_body_dir(span.role, header_dir, nested.out);
                analyze_shell_inner(body, &mut body_dir, has_patch_override, &mut nested);
                let body_end = span.after_delim.unwrap_or(span.body_end);
                nested.dir_checkpoints.push((
                    ctx.base_off + body_end,
                    dir.path.clone(),
                    dir.uncertain,
                ));
            }
        }
        _ => {}
    }
}

fn analyze_nested_heredoc_span<'a>(
    cmd: &'a str,
    dir: &mut DirState,
    has_patch_override: bool,
    span: &HeredocSpan,
    cursor: usize,
    ctx: &mut ShellWalkCtx<'_, 'a, '_>,
) -> usize {
    let body_start = span.body_start.max(cursor);
    let body_end = span.after_delim.unwrap_or(span.body_end).max(body_start);
    analyze_chunk_stmts(
        cmd,
        ctx.base_off,
        dir,
        cursor..body_start,
        ctx.dir_checkpoints,
        ctx.out,
    );
    let header_dir = dir.clone();
    if matches!(span.role, HeredocRole::SafePatch | HeredocRole::UnsafePatch) {
        ctx.cover(span);
        ctx.out.patches.push(ShellPatch {
            dir: header_dir.path.clone(),
            uncertain: header_dir.uncertain,
            text: Cow::Borrowed(&cmd[span.body_start..span.body_end]),
        });
    }
    ctx.body_bounds[ctx.depth]
        .push((ctx.base_off + span.body_start)..(ctx.base_off + span.body_end));
    header_script_targets(ctx.root, &header_dir, cmd, ctx.base_off, span, ctx.out);
    analyze_heredoc_body(cmd, dir, header_dir, has_patch_override, span, ctx);
    body_end
}

fn analyze_shell_inner<'a>(
    cmd: &'a str,
    dir: &mut DirState,
    has_patch_override: bool,
    ctx: &mut ShellWalkCtx<'_, 'a, '_>,
) {
    let spans = find_heredocs(cmd, has_patch_override);
    let mut cursor = 0usize;
    for span in spans {
        cursor = if is_closed_safe_patch(cmd, &span) {
            analyze_safe_patch_span(cmd, dir, &span, cursor, ctx)
        } else {
            analyze_nested_heredoc_span(cmd, dir, has_patch_override, &span, cursor, ctx)
        };
    }
    analyze_chunk_stmts(
        cmd,
        ctx.base_off,
        dir,
        cursor..cmd.len(),
        ctx.dir_checkpoints,
        ctx.out,
    );
}

fn range_contains_offset(ranges: &[Range<usize>], off: usize) -> Option<usize> {
    let idx = ranges.partition_point(|r| r.start <= off);
    idx.checked_sub(1)
        .filter(|&i| ranges[i].end > off)
        .map(|i| ranges[i].end)
}

fn merge_sorted_ranges(ranges: &mut Vec<Range<usize>>) {
    ranges.sort_by_key(|r| r.start);
    let mut write = 0usize;
    for read in 0..ranges.len() {
        let range = ranges[read].clone();
        if range.start >= range.end {
            continue;
        }
        if write > 0 && range.start <= ranges[write - 1].end {
            ranges[write - 1].end = ranges[write - 1].end.max(range.end);
        } else {
            ranges[write] = range;
            write += 1;
        }
    }
    ranges.truncate(write);
}

fn collect_residual_patches<'a>(
    command: &'a str,
    dir_checkpoints: &[DirCheckpoint],
    covered: &mut Vec<Range<usize>>,
    body_bounds: &[Vec<Range<usize>>; MAX_HEREDOC_NESTING + 1],
    out: &mut ShellAnalysis<'a>,
) {
    if !command.contains("apply_patch") && !command.contains("applypatch") {
        return;
    }
    merge_sorted_ranges(covered);
    let mut last_end = 0usize;
    for (off, _) in command.match_indices("*** Begin Patch") {
        if off < last_end || range_contains_offset(covered, off).is_some() {
            continue;
        }
        let enclosing_end = (0..=MAX_HEREDOC_NESTING)
            .rev()
            .find_map(|d| range_contains_offset(&body_bounds[d], off));
        let limit = enclosing_end.unwrap_or(command.len());
        let end = enclosing_end
            .or_else(|| {
                command[off..limit]
                    .find("\n*** End Patch")
                    .map(|rel| off + rel + "\n*** End Patch".len())
            })
            .unwrap_or(limit);
        last_end = end;
        let dir_idx = dir_checkpoints.partition_point(|(pos, ..)| *pos <= off);
        let (_, dir, uncertain) = &dir_checkpoints[dir_idx.saturating_sub(1)];
        out.patches.push(ShellPatch {
            dir: dir.clone(),
            uncertain: *uncertain,
            text: Cow::Borrowed(&command[off..end]),
        });
    }
}

fn script_overrides_patch(command: &str) -> bool {
    if !command.contains("apply_patch") && !command.contains("applypatch") {
        return false;
    }
    // Any way to rebind the name: a shell function, an alias, a hashed path or a new PATH.
    command.contains("alias ")
        || command.contains("function ")
        || command.contains("hash ")
        || command.contains("PATH=")
        || command.contains("apply_patch(")
        || command.contains("apply_patch (")
        || command.contains("applypatch(")
        || command.contains("applypatch (")
}

fn analyze_shell<'a>(root: &Path, cwd: &Path, command: &'a str) -> ShellAnalysis<'a> {
    let scope = ShellScope {
        cwd,
        uncertain: false,
        depth: 0,
        walk_budget: MAX_OPERAND_WALK_ENTRIES,
    };
    analyze_shell_at(root, &scope, command)
}

/// Where a piece of shell code starts: its directory, whether that directory is certain, its
/// substitution depth and the walk budget left.
struct ShellScope<'p> {
    cwd: &'p Path,
    uncertain: bool,
    depth: usize,
    walk_budget: usize,
}

fn analyze_shell_at<'a>(
    root: &Path,
    scope: &ShellScope<'_>,
    command: &'a str,
) -> ShellAnalysis<'a> {
    let cwd = scope.cwd;
    let mut dir = DirState::new(cwd.to_path_buf());
    dir.uncertain = scope.uncertain;
    let mut dir_checkpoints = vec![(0usize, cwd.to_path_buf(), scope.uncertain)];
    let mut covered = Vec::new();
    let mut body_bounds: [Vec<Range<usize>>; MAX_HEREDOC_NESTING + 1] = Default::default();
    let mut out = ShellAnalysis {
        root: root.to_path_buf(),
        base_depth: scope.depth,
        statements: Vec::new(),
        patches: Vec::new(),
        body_targets: Vec::new(),
        stdin_code_targets: Vec::new(),
        runs_script: false,
        unseen_code: false,
        lost: false,
        header_line: None,
        walk_budget: Cell::new(scope.walk_budget),
    };
    let has_patch_override = script_overrides_patch(command);
    {
        let mut ctx = ShellWalkCtx {
            root,
            base_off: 0,
            depth: 0,
            dir_checkpoints: &mut dir_checkpoints,
            covered: &mut covered,
            body_bounds: &mut body_bounds,
            out: &mut out,
        };
        analyze_shell_inner(command, &mut dir, has_patch_override, &mut ctx);
    }
    collect_residual_patches(
        command,
        &dir_checkpoints,
        &mut covered,
        &body_bounds,
        &mut out,
    );
    out
}

/// A path a statement writes or removes.
struct Operand<'w> {
    op: ShellOp,
    raw: &'w str,
    /// A path inside script text, such as a Python string, which the shell does not expand.
    literal: bool,
    /// The program applies to everything under a directory operand.
    recursive: bool,
    /// The program changes metadata only, so a match under a directory is a question, not a
    /// denial.
    soft: bool,
    /// Sources that land inside `raw` when it names a directory, as in `cp a b dir/`.
    sources: Vec<&'w str>,
    /// How the program lays out a directory source under `raw`.
    layout: Layout,
    /// Directories `raw` is relative to, applied in order, as with `git -C dir`. One statement's
    /// operands share them, so many options and many paths stay linear.
    bases: Option<Rc<[&'w str]>>,
    /// An unseen write that stands down when this word names an existing path, as the first
    /// word of `git checkout` does when it is a pathspec rather than a branch.
    unless_path: Option<&'w str>,
}

/// Where a copy puts a directory source, which decides the paths its files land on.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Layout {
    /// `cp`, `mv` and `install`: into an existing directory by name, else onto the destination.
    /// `src/.` copies the contents, and so does `src/` for BSD `cp -R`.
    Cp,
    /// `rsync`: `src/` copies the contents and `src` copies by name, whether or not the
    /// destination exists.
    Rsync,
    /// `ditto`: one directory source copies its contents onto the destination.
    Ditto,
}

impl<'w> Operand<'w> {
    fn new(op: ShellOp, raw: &'w str) -> Self {
        Self {
            op,
            raw,
            literal: false,
            recursive: false,
            soft: false,
            sources: Vec::new(),
            layout: Layout::Cp,
            bases: None,
            unless_path: None,
        }
    }

    fn recursive(mut self, recursive: bool) -> Self {
        self.recursive = recursive;
        self
    }

    fn soft(mut self) -> Self {
        self.soft = true;
        self
    }

    fn opaque(raw: &'w str) -> Self {
        Self::new(ShellOp::Unseen, raw)
    }
}

/// Arguments that are not options, skipping redirections with their targets and the values of
/// options in `takes_value`.
fn non_options<'w>(args: &'w [Word], takes_value: &[&str]) -> Vec<&'w Word> {
    let mut out = Vec::new();
    let mut options = true;
    let mut skip = false;
    for arg in args {
        if std::mem::take(&mut skip) {
            continue;
        }
        let text = arg.as_str();
        if arg.is_redirection() {
            skip = true;
        } else if options && text == "--" {
            options = false;
        } else if options && text.len() > 1 && text.starts_with('-') {
            skip = takes_value.contains(&text);
        } else {
            out.push(arg);
        }
    }
    out
}

/// Whether a short option cluster such as `-rf` holds one of `letters`, or `long` is present.
fn has_flag(args: &[Word], letters: &[char], long: &str) -> bool {
    args.iter().any(|arg| {
        let text = arg.as_str();
        text == long
            || (text.len() > 1
                && text.starts_with('-')
                && !text.starts_with("--")
                && text[1..].chars().any(|c| letters.contains(&c)))
    })
}

fn copy_operands<'w>(program: &str, args: &'w [Word], out: &mut Vec<Operand<'w>>) {
    // `-S` takes a suffix on GNU but is a flag on BSD `install`, so the word after it stays an
    // operand. The destination is the last operand either way.
    let paths = non_options(
        args,
        &[
            "-t",
            "--target-directory",
            "--suffix",
            "-m",
            "--mode",
            "-o",
            "-g",
        ],
    );
    let (short_target, target_word) = short_target_directory(args);
    let paths: Vec<&Word> = paths
        .into_iter()
        .filter(|word| !target_word.is_some_and(|target| std::ptr::eq(*word, target)))
        .collect();
    let target_dir = short_target.or_else(|| {
        long_option_values(args, "--target-directory")
            .into_iter()
            .next()
    });
    let (sources, dest) = match (target_dir, paths.split_last()) {
        (Some(dir), _) => (paths.as_slice(), Some(dir)),
        (None, Some((last, rest))) if !rest.is_empty() => (rest, Some(last.raw_str())),
        _ => (paths.as_slice(), None),
    };
    if program == "mv" {
        out.extend(
            sources
                .iter()
                .map(|word| Operand::new(ShellOp::Write, word.raw_str()).recursive(true)),
        );
    }
    // A link to a protected file or tree is a second name for it, which later commands can
    // write through.
    if program == "ln" {
        out.extend(sources.iter().map(|word| {
            let mut operand = Operand::new(ShellOp::Write, word.raw_str()).recursive(true);
            operand.soft = true;
            operand
        }));
    }
    if let Some(dest) = dest {
        // `mv` carries a whole tree, so its files land as a recursive copy's do.
        let recursive = program == "mv"
            || (program == "cp"
                && (has_flag(args, &['r', 'R', 'a'], "--recursive")
                    || args.iter().any(|arg| arg.as_str() == "--archive")));
        let mut operand = Operand::new(ShellOp::Write, dest).recursive(recursive);
        operand.sources = sources.iter().map(|word| word.raw_str()).collect();
        out.push(operand);
    }
}

/// The directory given to `cp -t` or `install -t`: alone, ending a cluster such as `-vt DIR`, or
/// attached as in `-tDIR`. The second value is the word that holds it when it stands apart.
fn short_target_directory(args: &[Word]) -> (Option<&str>, Option<&Word>) {
    let mut words = args.iter();
    while let Some(word) = words.next() {
        if word.is_redirection() {
            words.next();
            continue;
        }
        let text = word.as_str();
        if text == "--" {
            break;
        }
        let Some(cluster) = text
            .strip_prefix('-')
            .filter(|cluster| !cluster.starts_with('-'))
        else {
            continue;
        };
        // `install -m`, `-o` and `-g` take a value, so the rest of the cluster is that value.
        let Some(at) = cluster.find(['t', 'm', 'o', 'g']) else {
            continue;
        };
        if !cluster[at..].starts_with('t') {
            continue;
        }
        if at + 1 < cluster.len() {
            return (Some(short_value(word, &text[..at + 2])), None);
        }
        let value = words.next();
        return (value.map(Word::raw_str), value);
    }
    (None, None)
}

fn ditto_operands<'w>(args: &'w [Word], out: &mut Vec<Operand<'w>>) {
    let paths = non_options(args, &["--arch", "--bom"]);
    if let Some((dest, sources)) = paths.split_last()
        && !sources.is_empty()
    {
        let mut operand = Operand::new(ShellOp::Write, dest.raw_str()).recursive(true);
        operand.sources = sources.iter().map(|word| word.raw_str()).collect();
        operand.layout = Layout::Ditto;
        out.push(operand);
    }
}

/// Options of rsync that take a value as the next word.
const RSYNC_VALUE_OPTIONS: [&str; 40] = [
    "-e",
    "-f",
    "-T",
    "-B",
    "-M",
    "--rsh",
    "--rsync-path",
    "--exclude",
    "--include",
    "--filter",
    "--files-from",
    "--exclude-from",
    "--include-from",
    "--temp-dir",
    "--backup-dir",
    "--partial-dir",
    "--compare-dest",
    "--copy-dest",
    "--link-dest",
    "--suffix",
    "--chmod",
    "--chown",
    "--log-file",
    "--log-file-format",
    "--password-file",
    "--port",
    "--timeout",
    "--contimeout",
    "--bwlimit",
    "--max-size",
    "--min-size",
    "--block-size",
    "--modify-window",
    "--out-format",
    "--usermap",
    "--groupmap",
    "--write-batch",
    "--only-write-batch",
    "--read-batch",
    "--remote-option",
];

/// The value attached to an option word after `prefix`, as in `--name=value` or `-ovalue`. The
/// option is matched on the unquoted word, so `'--name=value'` counts too.
fn attached_value<'w>(word: &'w Word, prefix: &str) -> Option<&'w str> {
    if let Some(value) = word.raw_str().strip_prefix(prefix) {
        return Some(value);
    }
    let value = word.as_str().strip_prefix(prefix)?;
    // Quotes inside the option leave no raw slice for the value. The unquoted value stands for
    // itself only when expanding it again changes nothing.
    let plain = !value.contains(|c: char| c.is_whitespace() || "$`\\'\"*?[{~!;&|<>()".contains(c));
    Some(if plain { value } else { UNKNOWN_BASE })
}

/// The value attached to a short option word after `prefix`, as in `-fFILE`. `prefix` is a prefix
/// of the unquoted word, so the value is always there.
fn short_value<'w>(word: &'w Word, prefix: &str) -> &'w str {
    attached_value(word, prefix).unwrap_or(UNKNOWN_BASE)
}

/// The value of a long option given as `--name=value` or `--name value`.
fn long_option_values<'w>(args: &'w [Word], name: &str) -> Vec<&'w str> {
    let attached = format!("{name}=");
    let mut values = Vec::new();
    for (at, arg) in args.iter().enumerate() {
        if let Some(value) = attached_value(arg, &attached) {
            values.push(value);
        } else if arg.as_str() == name
            && let Some(next) = args.get(at + 1)
        {
            values.push(next.raw_str());
        }
    }
    values
}

/// A path on another host, as in `host:dir` or `rsync://host/dir`, which a local write never
/// reaches.
fn remote_path(raw: &str) -> bool {
    raw.contains("://")
        || raw
            .split_once(':')
            .is_some_and(|(host, _)| !host.is_empty() && !host.contains('/'))
}

fn rsync_operands<'w>(args: &'w [Word], out: &mut Vec<Operand<'w>>) {
    let paths = non_options(args, &RSYNC_VALUE_OPTIONS);
    let recursive = has_flag(args, &['r', 'a'], "--recursive")
        || args.iter().any(|arg| arg.as_str() == "--archive");
    let Some((dest, sources)) = paths.split_last() else {
        return;
    };
    let sources: Vec<&str> = sources.iter().map(|word| word.raw_str()).collect();
    if args.iter().any(|arg| {
        matches!(
            arg.as_str(),
            "--remove-source-files" | "--remove-sent-files"
        )
    }) {
        out.extend(
            sources
                .iter()
                .filter(|raw| !remote_path(raw))
                .map(|raw| Operand::new(ShellOp::Remove, raw).recursive(recursive)),
        );
    }
    for name in ["--log-file", "--write-batch", "--only-write-batch"] {
        out.extend(
            long_option_values(args, name)
                .into_iter()
                .map(|raw| Operand::new(ShellOp::Write, raw)),
        );
    }
    for name in ["--backup-dir", "--temp-dir", "--partial-dir"] {
        out.extend(
            long_option_values(args, name)
                .into_iter()
                .map(Operand::opaque),
        );
    }
    let dest = dest.raw_str();
    if sources.is_empty() || remote_path(dest) {
        return;
    }
    // A remote source, a renamed backup, a deletion pass or a source path kept whole under the
    // destination, as `-R` and `--files-from` do, writes names the hook cannot list.
    // Following links, as `-L` and `-k` do, copies trees the hook maps only as links.
    let blind = sources.iter().any(|raw| remote_path(raw))
        || has_flag(args, &['R'], "--relative")
        || (recursive
            && (has_flag(args, &['L', 'k'], "--copy-links")
                || args
                    .iter()
                    .any(|arg| matches!(arg.as_str(), "--copy-dirlinks" | "--copy-unsafe-links"))))
        || args.iter().any(|arg| {
            let text = arg.as_str();
            text.starts_with("--delete")
                || text.starts_with("--suffix")
                || text.starts_with("--files-from")
                || text == "-b"
        });
    if blind {
        out.push(Operand::opaque(dest));
    }
    let mut operand = Operand::new(ShellOp::Write, dest).recursive(recursive);
    operand.sources = sources
        .into_iter()
        .filter(|raw| !remote_path(raw))
        .collect();
    operand.layout = Layout::Rsync;
    if !operand.sources.is_empty() {
        out.push(operand);
    }
}

/// What a `tar` command line asks for.
#[derive(Default)]
struct TarArgs<'w> {
    mode: Option<char>,
    files: Vec<&'w str>,
    dirs: Vec<&'w str>,
    /// Each member operand with the number of `-C` directories before it, which `tar` enters in
    /// turn before it reads the operands after them.
    operands: Vec<(&'w str, usize)>,
    /// Operand words that `tar` only reads, or that name members of the archive.
    reads: Vec<&'w Word>,
    remove_files: bool,
    to_stdout: bool,
    /// `-P` keeps leading `/` and `..` in member names, so extraction writes anywhere. GNU spells
    /// it `--absolute-names` and bsdtar `--absolute-paths`.
    absolute_names: bool,
    /// Option letters still waiting for their value word, in order.
    pending: std::collections::VecDeque<char>,
}

impl<'w> TarArgs<'w> {
    const VALUE_LETTERS: &'static str = "fCbTXKNLgHIFV";
    /// GNU `-H` and `-L` take a value and bsdtar's do not, while bsdtar `-s` takes one and GNU's
    /// does not, so with any of them the hook cannot tell which word is the archive.
    const AMBIGUOUS_LETTERS: [char; 3] = ['s', 'H', 'L'];

    fn parse(args: &'w [Word]) -> Self {
        let mut tar = Self::default();
        let mut after_redirect = false;
        // A long option the hook does not know may take the next word as its value, as the
        // snapshot file of `--listed-incremental FILE` is, or abbreviate one it does, as
        // `--remove-f` does `--remove-files`.
        let mut unsure = false;
        for (at, arg) in args.iter().enumerate() {
            if std::mem::take(&mut after_redirect) {
                continue;
            }
            if arg.is_redirection() {
                after_redirect = true;
                continue;
            }
            let text = arg.as_str();
            let raw = arg.raw_str();
            if let Some(letter) = tar.pending.pop_front() {
                tar.value(letter, raw);
            } else if let Some(name) = text.strip_prefix("--") {
                let value = text
                    .split_once('=')
                    .and_then(|(option, _)| attached_value(arg, &format!("{option}=")));
                unsure |= !tar.long_option(name, value) && !text.contains('=');
            } else if let Some(cluster) = text.strip_prefix('-').filter(|rest| !rest.is_empty()) {
                unsure |= cluster.contains(Self::AMBIGUOUS_LETTERS);
                tar.cluster(cluster, Some(arg));
            } else if at == 0 && tar.mode.is_none() {
                // An old-style first word without a dash, as in `tar xzf a.tar`.
                unsure |= text.contains(Self::AMBIGUOUS_LETTERS);
                tar.cluster(text, None);
            } else {
                tar.operands.push((raw, tar.dirs.len()));
                tar.reads.push(arg);
            }
        }
        if unsure || tar.mode.is_none() {
            tar.reads.clear();
        }
        tar
    }

    fn value(&mut self, letter: char, value: &'w str) {
        match letter {
            'f' => self.files.push(value),
            'C' => self.dirs.push(value),
            _ => {}
        }
    }

    /// Whether the hook knows the option.
    fn long_option(&mut self, name: &str, value: Option<&'w str>) -> bool {
        let letter = match name.split('=').next().unwrap_or("") {
            "extract" | "get" => 'x',
            "create" => 'c',
            "append" => 'r',
            "update" => 'u',
            "catenate" | "concatenate" => 'A',
            "delete" => 'd',
            "list" => 't',
            "remove-files" => {
                self.remove_files = true;
                return true;
            }
            "to-stdout" => {
                self.to_stdout = true;
                return true;
            }
            "absolute-names" | "absolute-paths" => {
                self.absolute_names = true;
                return true;
            }
            "file" => 'f',
            "directory" => 'C',
            "gzip"
            | "gunzip"
            | "ungzip"
            | "bzip2"
            | "xz"
            | "zstd"
            | "lzma"
            | "lzip"
            | "lzop"
            | "compress"
            | "uncompress"
            | "auto-compress"
            | "verbose"
            | "totals"
            | "dereference"
            | "hard-dereference"
            | "sparse"
            | "numeric-owner"
            | "no-recursion"
            | "recursion"
            | "one-file-system"
            | "exclude-vcs"
            | "exclude-caches"
            | "exclude-backups"
            | "ignore-failed-read"
            | "null"
            | "verify"
            | "wildcards"
            | "keep-old-files"
            | "skip-old-files"
            | "overwrite"
            | "preserve-permissions"
            | "same-permissions"
            | "same-owner"
            | "no-same-owner"
            | "no-same-permissions" => return true,
            _ => return false,
        };
        if !matches!(letter, 'f' | 'C') {
            self.mode = Some(letter);
        } else if let Some(value) = value {
            self.value(letter, value);
        } else {
            self.pending.push_back(letter);
        }
        true
    }

    /// `dashed` is the word of a cluster written after a dash, where a value may be attached.
    fn cluster(&mut self, cluster: &str, dashed: Option<&'w Word>) {
        for (index, letter) in cluster.char_indices() {
            match letter {
                'x' | 'c' | 'r' | 'u' | 'A' | 't' => self.mode = Some(letter),
                'O' => self.to_stdout = true,
                'P' => self.absolute_names = true,
                _ => {}
            }
            if !Self::VALUE_LETTERS.contains(letter) {
                continue;
            }
            let end = index + letter.len_utf8();
            if let Some(word) = dashed
                && end < cluster.len()
            {
                // `-fFILE` and `-Cdir` attach the value.
                let prefix = &word.as_str()[..=end];
                self.value(letter, short_value(word, prefix));
                return;
            }
            self.pending.push_back(letter);
        }
    }
}

/// `tar` writes the archive it creates and, when it extracts, member names it reads from the
/// archive, under each `-C` directory.
fn tar_operands<'w>(args: &'w [Word], out: &mut Vec<Operand<'w>>) {
    let TarArgs {
        mode,
        files,
        dirs,
        operands,
        remove_files,
        to_stdout,
        absolute_names,
        ..
    } = TarArgs::parse(args);
    let dirs_before =
        |count: usize| -> Option<Rc<[&'w str]>> { (count > 0).then(|| Rc::from(&dirs[..count])) };
    let writes_archive = matches!(mode, Some('c' | 'r' | 'u' | 'A' | 'd'));
    if writes_archive {
        out.extend(
            files
                .iter()
                .filter(|raw| **raw != "-" && !remote_path(raw))
                .map(|raw| Operand::new(ShellOp::Write, raw)),
        );
    }
    if remove_files {
        out.extend(operands.iter().map(|(raw, dirs)| Operand {
            bases: dirs_before(*dirs),
            ..Operand::new(ShellOp::Remove, raw).recursive(true)
        }));
    }
    if mode == Some('x') && !to_stdout {
        if absolute_names {
            out.push(Operand::opaque(UNKNOWN_BASE));
        }
        if dirs.is_empty() {
            out.push(Operand::opaque("."));
        } else {
            out.extend(dirs.into_iter().map(Operand::opaque));
        }
    }
}

/// `unzip` writes member names it reads from the archive under `-d DIR`, or the current
/// directory. It strips `..` and a leading `/` from them unless `-:` is given.
fn unzip_operands<'w>(args: &'w [Word], out: &mut Vec<Operand<'w>>) {
    let mut dir = None;
    let mut escapes = false;
    let mut words = args.iter();
    while let Some(word) = words.next() {
        if word.is_redirection() {
            words.next();
            continue;
        }
        let text = word.as_str();
        let Some(cluster) = text.strip_prefix('-').filter(|rest| !rest.is_empty()) else {
            continue;
        };
        for (index, letter) in cluster.char_indices() {
            match letter {
                // Listing, testing, printing to stdout and zipinfo write no member.
                'l' | 't' | 'p' | 'c' | 'v' | 'z' | 'Z' => return,
                ':' => escapes = true,
                _ => {}
            }
            // `-d` names the directory, `-P` the password and `-I` and `-O` character sets.
            if !"dPIO".contains(letter) {
                continue;
            }
            let end = index + letter.len_utf8();
            let value = if end < cluster.len() {
                Some(short_value(word, &text[..=end]))
            } else {
                words.next().map(Word::raw_str)
            };
            if letter == 'd' {
                dir = value;
            }
            break;
        }
    }
    if escapes {
        out.push(Operand::opaque(UNKNOWN_BASE));
    }
    out.push(Operand::opaque(dir.unwrap_or(".")));
}

/// What a `cpio` command line asks for.
#[derive(Default)]
struct CpioArgs<'w> {
    mode: Option<char>,
    archives: Vec<&'w str>,
    dir: Option<&'w str>,
    operands: Vec<&'w str>,
    /// `-t` lists the members and `--to-stdout` prints them, so extraction writes no file.
    no_files: bool,
    /// GNU `cpio -i` keeps a leading `/` in member names unless `--no-absolute-filenames` is
    /// given.
    relative_names: bool,
    /// bsdcpio `--insecure` keeps `..` and a leading `/` in member names, and `-r` takes new
    /// names from the terminal.
    any_name: bool,
    pending: Option<char>,
}

impl<'w> CpioArgs<'w> {
    const VALUE_LETTERS: &'static str = "CDEFHIMORW";

    fn parse(args: &'w [Word]) -> Self {
        let mut cpio = Self::default();
        let mut after_redirect = false;
        for arg in args {
            if std::mem::take(&mut after_redirect) {
                continue;
            }
            if arg.is_redirection() {
                after_redirect = true;
                continue;
            }
            let text = arg.as_str();
            if let Some(letter) = cpio.pending.take() {
                cpio.value(letter, arg.raw_str());
            } else if let Some(name) = text.strip_prefix("--") {
                cpio.long_option(arg, name);
            } else if let Some(cluster) = text.strip_prefix('-').filter(|rest| !rest.is_empty()) {
                cpio.cluster(arg, cluster);
            } else {
                cpio.operands.push(arg.raw_str());
            }
        }
        cpio
    }

    fn value(&mut self, letter: char, value: &'w str) {
        match letter {
            'F' | 'O' => self.archives.push(value),
            'D' => self.dir = Some(value),
            _ => {}
        }
    }

    fn long_option(&mut self, word: &'w Word, name: &str) {
        let (name, attached) = match name.split_once('=') {
            Some((name, _)) => (name, attached_value(word, &format!("--{name}="))),
            None => (name, None),
        };
        let letter = match name {
            "file" => 'F',
            "directory" => 'D',
            // Options whose values the hook does not read.
            "pattern-file" | "format" | "message" | "owner" | "io-size" | "block-size"
            | "rsh-command" => 'E',
            "extract" => return self.flag('i'),
            "create" => return self.flag('o'),
            "pass-through" => return self.flag('p'),
            "list" => return self.flag('t'),
            "rename" => return self.flag('r'),
            "to-stdout" => return self.no_files = true,
            "no-absolute-filenames" => return self.relative_names = true,
            "insecure" => return self.any_name = true,
            _ => return,
        };
        match attached {
            Some(value) => self.value(letter, value),
            None => self.pending = Some(letter),
        }
    }

    fn cluster(&mut self, word: &'w Word, cluster: &str) {
        for (index, letter) in cluster.char_indices() {
            let end = index + letter.len_utf8();
            if letter == 'f' && end < cluster.len() {
                // GNU reads the rest as more flags and bsdcpio as a pattern, so the hook cannot
                // tell the mode.
                self.mode = Some('?');
                return;
            }
            if !Self::VALUE_LETTERS.contains(letter) {
                self.flag(letter);
                continue;
            }
            if end < cluster.len() {
                self.value(letter, short_value(word, &word.as_str()[..=end]));
            } else {
                self.pending = Some(letter);
            }
            return;
        }
    }

    fn flag(&mut self, letter: char) {
        match letter {
            'i' | 'o' | 'p' if self.mode != Some('?') => self.mode = Some(letter),
            't' => self.no_files = true,
            'r' => self.any_name = true,
            _ => {}
        }
    }
}

/// `cpio -o` writes the archive it creates. `-i` writes member names it reads from the archive,
/// and `-p` copies the names it reads from input into its destination operand. `-D` changes
/// directory first.
fn cpio_operands<'w>(args: &'w [Word], out: &mut Vec<Operand<'w>>) {
    let cpio = CpioArgs::parse(args);
    let start = out.len();
    match cpio.mode {
        Some('o') => {
            let archives: Vec<&str> = cpio
                .archives
                .into_iter()
                .filter(|raw| *raw != "-" && !remote_path(raw))
                .collect();
            out.extend(archives.iter().map(|raw| Operand::new(ShellOp::Write, raw)));
            // Versions differ on whether `-D` applies to the archive name, so both count.
            if cpio.dir.is_none() {
                return;
            }
            let based = out.len();
            out.extend(
                archives
                    .into_iter()
                    .map(|raw| Operand::new(ShellOp::Write, raw)),
            );
            set_bases(&mut out[based..], cpio.dir);
            return;
        }
        Some('i') if !cpio.no_files => {
            if cpio.any_name || !cpio.relative_names {
                out.push(Operand::opaque(UNKNOWN_BASE));
            }
            out.push(Operand::opaque("."));
        }
        Some('p') => {
            if cpio.any_name {
                out.push(Operand::opaque(UNKNOWN_BASE));
            }
            out.push(Operand::opaque(
                cpio.operands.last().copied().unwrap_or("."),
            ));
        }
        Some('?') => out.push(Operand::opaque(UNKNOWN_BASE)),
        _ => {}
    }
    set_bases(&mut out[start..], cpio.dir);
}

fn set_bases<'w>(operands: &mut [Operand<'w>], dir: Option<&'w str>) {
    if let Some(dir) = dir {
        let bases: Rc<[&str]> = Rc::from(vec![dir]);
        for operand in operands {
            operand.bases = Some(Rc::clone(&bases));
        }
    }
}

/// What a `patch` command line asks for.
#[derive(Default)]
struct PatchArgs<'w> {
    outputs: Vec<&'w str>,
    rejects: Vec<&'w str>,
    dirs: Vec<&'w str>,
    /// The file to patch and then the patch file.
    positionals: Vec<&'w Word>,
    /// Separate `-i` value words, which `patch` only reads.
    inputs: Vec<&'w Word>,
    /// An option the hook does not know may take the next word as its value, so the hook cannot
    /// tell which positional is the file `patch` writes.
    unsure: bool,
    pending: Option<char>,
}

impl<'w> PatchArgs<'w> {
    const VALUE_LETTERS: &'static str = "iodpBDFrVYzgx";
    const FLAG_LETTERS: &'static str = "bcefElnNRstTuvZ";
    const LONG_VALUES: [(&'static str, char); 16] = [
        ("input", 'i'),
        ("output", 'o'),
        ("directory", 'd'),
        ("reject-file", 'r'),
        ("strip", 'p'),
        ("prefix", 'B'),
        ("ifdef", 'D'),
        ("fuzz", 'F'),
        ("version-control", 'V'),
        ("basename-prefix", 'Y'),
        ("suffix", 'z'),
        ("quoting-style", 'q'),
        ("get", 'g'),
        ("debug", 'x'),
        ("reject-format", 'q'),
        ("read-only", 'q'),
    ];
    const LONG_FLAGS: [&'static str; 27] = [
        "forward",
        "reverse",
        "silent",
        "quiet",
        "batch",
        "force",
        "dry-run",
        "ignore-whitespace",
        "normal",
        "context",
        "ed",
        "unified",
        "backup",
        "no-backup-if-mismatch",
        "backup-if-mismatch",
        "remove-empty-files",
        "posix",
        "verbose",
        "binary",
        "set-time",
        "set-utc",
        "follow-symlinks",
        "merge",
        "version",
        "help",
        "unified-reject-files",
        "global-reject-file",
    ];

    fn parse(args: &'w [Word]) -> Self {
        let mut patch = Self::default();
        let mut options = true;
        let mut words = args.iter();
        while let Some(arg) = words.next() {
            if arg.is_redirection() {
                words.next();
                continue;
            }
            let text = arg.as_str();
            if let Some(letter) = patch.pending.take() {
                patch.value(letter, arg.raw_str());
                if letter == 'i' {
                    patch.inputs.push(arg);
                }
            } else if !options || text == "-" || !text.starts_with('-') {
                patch.positionals.push(arg);
            } else if text == "--" {
                options = false;
            } else if let Some(long) = text.strip_prefix("--") {
                patch.long_option(arg, long);
            } else {
                patch.cluster(arg, &text[1..]);
            }
        }
        patch
    }

    fn value(&mut self, letter: char, value: &'w str) {
        match letter {
            'o' => self.outputs.push(value),
            'r' => self.rejects.push(value),
            'd' => self.dirs.push(value),
            _ => {}
        }
    }

    fn long_option(&mut self, word: &'w Word, long: &str) {
        let (name, attached) = match long.split_once('=') {
            Some((name, _)) => (name, attached_value(word, &format!("--{name}="))),
            None => (long, None),
        };
        if let Some(&(_, letter)) = Self::LONG_VALUES.iter().find(|(known, _)| *known == name) {
            match attached {
                Some(value) => self.value(letter, value),
                None => self.pending = Some(letter),
            }
        } else if !Self::LONG_FLAGS.contains(&name) {
            self.unsure = true;
        }
    }

    fn cluster(&mut self, word: &'w Word, cluster: &str) {
        for (index, letter) in cluster.char_indices() {
            if Self::VALUE_LETTERS.contains(letter) {
                let end = 1 + index + letter.len_utf8();
                if end < word.as_str().len() {
                    self.value(letter, short_value(word, &word.as_str()[..end]));
                } else {
                    self.pending = Some(letter);
                }
                return;
            }
            if !Self::FLAG_LETTERS.contains(letter) {
                self.unsure = true;
            }
        }
    }

    /// Words `patch` only reads: the patch file, `-i` values and the file to patch when `-o`
    /// sends the result elsewhere.
    fn reads(&self) -> Vec<&'w Word> {
        if self.unsure {
            return Vec::new();
        }
        let skip = usize::from(self.outputs.is_empty());
        self.positionals
            .iter()
            .skip(skip)
            .chain(&self.inputs)
            .copied()
            .collect()
    }
}

/// `patch` writes the file it is given, its `-o` output and `-r` reject file, or the files the
/// diff names, which the hook does not read.
fn patch_operands<'w>(args: &'w [Word], out: &mut Vec<Operand<'w>>) {
    let patch = PatchArgs::parse(args);
    let start = out.len();
    let written = |raw: &&&str| **raw != "-";
    out.extend(
        patch
            .rejects
            .iter()
            .filter(written)
            .map(|raw| Operand::new(ShellOp::Write, raw)),
    );
    if !patch.outputs.is_empty() {
        out.extend(
            patch
                .outputs
                .iter()
                .filter(written)
                .map(|raw| Operand::new(ShellOp::Write, raw)),
        );
    } else if let Some(original) = patch.positionals.first() {
        out.push(Operand::new(ShellOp::Write, original.raw_str()));
    } else {
        out.push(Operand::opaque("."));
    }
    let bases: Option<Rc<[&str]>> = patch.dirs.last().map(|dir| Rc::from(vec![*dir]));
    for operand in &mut out[start..] {
        operand.bases.clone_from(&bases);
    }
}

/// What a `gzip`, `gunzip`, `pigz` or `unpigz` command line asks for.
#[derive(Default)]
struct GzipArgs<'w> {
    /// The short letters of the options given that change what is written: `c` for any of `-c`,
    /// `-l` and `-t`, which write to standard output or nothing, `d`, `k`, `r`, `S` and `N`,
    /// which restores the name stored in the archive.
    effects: String,
    files: Vec<&'w Word>,
    /// An option the hook does not know may take the next word as its value.
    unsure: bool,
}

impl<'w> GzipArgs<'w> {
    /// `-S` for gzip, and the `pigz` options that take a count, size or comment.
    const VALUE_LETTERS: &'static str = "SbpIJC";
    const FLAG_LETTERS: &'static str = "cdfhklLnNqrtvV0123456789zKiRYmMTAHUOF";
    const LONG_VALUES: [&'static str; 6] = [
        "blocksize",
        "processes",
        "iterations",
        "maxsplits",
        "comment",
        "alias",
    ];
    const LONG_FLAGS: [&'static str; 19] = [
        "force",
        "no-name",
        "quiet",
        "silent",
        "verbose",
        "fast",
        "best",
        "rsyncable",
        "synchronous",
        "help",
        "license",
        "version",
        "zlib",
        "zip",
        "independent",
        "huffman",
        "rle",
        "first",
        "oneblock",
    ];

    fn parse(program: &str, args: &'w [Word]) -> Self {
        let mut gzip = Self::default();
        if program == "gunzip" {
            gzip.effects.push('d');
        }
        let mut options = true;
        let mut pending = false;
        let mut words = args.iter();
        while let Some(arg) = words.next() {
            if arg.is_redirection() {
                words.next();
                continue;
            }
            let text = arg.as_str();
            if std::mem::take(&mut pending) {
                continue;
            }
            if !options || text == "-" || !text.starts_with('-') {
                gzip.files.push(arg);
            } else if text == "--" {
                options = false;
            } else if let Some(long) = text.strip_prefix("--") {
                pending = gzip.long_option(long);
            } else {
                pending = gzip.cluster(&text[1..]);
            }
        }
        gzip
    }

    fn has(&self, letter: char) -> bool {
        self.effects.contains(letter)
    }

    /// Whether the next word is the option's value.
    fn long_option(&mut self, long: &str) -> bool {
        let (name, attached) = long
            .split_once('=')
            .map_or((long, false), |(name, _)| (name, true));
        let letter = match name {
            "stdout" | "to-stdout" | "list" | "test" => 'c',
            "decompress" | "uncompress" => 'd',
            "keep" => 'k',
            "recursive" => 'r',
            "name" => 'N',
            "suffix" => 'S',
            _ if Self::LONG_VALUES.contains(&name) => return !attached,
            _ if Self::LONG_FLAGS.contains(&name) => return false,
            _ => {
                self.unsure = true;
                return false;
            }
        };
        self.effects.push(letter);
        letter == 'S' && !attached
    }

    /// Whether the next word is the value of the cluster's last option.
    fn cluster(&mut self, cluster: &str) -> bool {
        for (index, letter) in cluster.char_indices() {
            if Self::VALUE_LETTERS.contains(letter) {
                if letter == 'S' {
                    self.effects.push('S');
                }
                return index + letter.len_utf8() == cluster.len();
            }
            match letter {
                'l' | 't' => self.effects.push('c'),
                'c' | 'd' | 'k' | 'r' | 'N' => self.effects.push(letter),
                _ if Self::FLAG_LETTERS.contains(letter) => {}
                _ => self.unsure = true,
            }
        }
        false
    }

    /// The files named, which `gzip` reads. Each write it makes is modelled in `gzip_operands`,
    /// apart from a compressed copy with the default suffix, which is never a protected name.
    fn reads(&self) -> Vec<&'w Word> {
        if self.unsure {
            Vec::new()
        } else {
            self.files.clone()
        }
    }
}

/// `gzip` and `gunzip` replace each file with its compressed or decompressed form.
fn gzip_operands<'w>(program: &str, args: &'w [Word], out: &mut Vec<Operand<'w>>) {
    let gzip = GzipArgs::parse(program, args);
    if gzip.has('c') {
        return;
    }
    let (decompress, keep, recursive, custom_suffix) =
        (gzip.has('d'), gzip.has('k'), gzip.has('r'), gzip.has('S'));
    // `-N` restores the name stored in the archive and `-S` changes the suffix, so the hook
    // cannot tell the output name.
    let blind = custom_suffix || (decompress && gzip.has('N'));
    for word in &gzip.files {
        let raw = word.raw_str();
        if blind {
            let parent = raw.rfind('/').map_or(".", |at| &raw[..at.max(1)]);
            out.push(Operand::opaque(parent));
        } else if decompress {
            // Longer suffixes first, so `.zz` is not read as `.z`.
            let output = [
                ".gz", ".zz", ".zip", ".z", ".Z", ".tgz", ".taz", "-gz", "-z", "_z",
            ]
            .iter()
            .find_map(|suffix| raw.strip_suffix(suffix))
            .filter(|output| !output.is_empty());
            if let Some(output) = output {
                out.push(Operand::new(ShellOp::Write, output));
            } else if recursive {
                out.push(Operand::new(ShellOp::Write, raw).recursive(true).soft());
            }
        }
        // Decompression removes only inputs with a compressed suffix, never a protected name.
        if !keep && (!decompress || custom_suffix) {
            out.push(Operand::new(ShellOp::Remove, raw).recursive(recursive));
        }
    }
}

/// What a `7z` command line asks for. Its switches attach their values, as in `-oDIR`, so every
/// word without a dash is the command, the archive or a file.
#[derive(Default)]
struct SevenZipArgs<'w> {
    positionals: Vec<&'w Word>,
    out_dir: Option<&'w str>,
    /// The other switches, in lower case, since 7-Zip matches their names without regard to
    /// case.
    switches: Vec<String>,
}

impl<'w> SevenZipArgs<'w> {
    fn parse(args: &'w [Word]) -> Self {
        let mut sevenz = Self::default();
        let mut options = true;
        let mut words = args.iter();
        while let Some(arg) = words.next() {
            if arg.is_redirection() {
                words.next();
                continue;
            }
            let text = arg.as_str();
            if !options || text == "-" || !text.starts_with('-') {
                sevenz.positionals.push(arg);
                continue;
            }
            let lower = text.to_ascii_lowercase();
            if lower == "--" {
                options = false;
            } else if lower.starts_with("-o") {
                sevenz.out_dir = Some(short_value(arg, &text[..2]));
            } else {
                sevenz.switches.push(lower);
            }
        }
        sevenz
    }

    fn has(&self, switch: &str) -> bool {
        self.switches.iter().any(|given| given == switch)
    }

    /// `-spf` keeps absolute paths of members on extraction.
    fn absolute_paths(&self) -> bool {
        self.switches.iter().any(|given| given.starts_with("-spf"))
    }

    /// `-u` with `!` writes further archives the hook does not follow.
    fn other_archives(&self) -> bool {
        self.switches
            .iter()
            .any(|given| given.starts_with("-u") && given.contains('!'))
    }

    fn command(&self) -> Option<String> {
        self.positionals
            .first()
            .map(|word| word.as_str().to_ascii_lowercase())
    }

    /// The archive and the files or members after it.
    fn split(&self) -> (Option<&'w Word>, &[&'w Word]) {
        let rest = self.positionals.get(1..).unwrap_or_default();
        match rest.split_first() {
            // `-an` takes no archive name from the command line.
            Some((archive, files)) if !self.has("-an") => (Some(archive), files),
            _ => (None, rest),
        }
    }

    /// Words `7z` only reads: the files it adds, and the archive and member names it lists or
    /// extracts.
    fn reads(&self) -> Vec<&'w Word> {
        let (archive, files) = self.split();
        match self.command().as_deref() {
            Some("a" | "u" | "d" | "rn") => files.to_vec(),
            Some("x" | "e" | "l" | "t" | "h" | "i") => {
                archive.into_iter().chain(files.iter().copied()).collect()
            }
            _ => Vec::new(),
        }
    }
}

/// `7z a`, `u`, `d` and `rn` write the archive, and `x` and `e` write member names they read
/// from the archive under `-oDIR`, or the current directory.
fn sevenzip_operands<'w>(args: &'w [Word], out: &mut Vec<Operand<'w>>) {
    let sevenz = SevenZipArgs::parse(args);
    let (archive, files) = sevenz.split();
    match sevenz.command().as_deref() {
        Some(command @ ("a" | "u" | "d" | "rn")) => {
            if !sevenz.has("-so")
                && let Some(archive) = archive
            {
                out.push(Operand::new(ShellOp::Write, archive.raw_str()));
            }
            if sevenz.other_archives() {
                out.push(Operand::opaque(UNKNOWN_BASE));
            }
            if sevenz.has("-sdel") && matches!(command, "a" | "u") {
                out.extend(
                    files
                        .iter()
                        .map(|word| Operand::new(ShellOp::Remove, word.raw_str()).recursive(true)),
                );
                // 7-Zip matches its own wildcards, recursing with `-r`, and reads names from
                // `-i` switches and `@` list files, so it may delete files the hook cannot list.
                let unlisted = sevenz
                    .switches
                    .iter()
                    .any(|given| given.starts_with("-i") || given.starts_with("-r"))
                    || files
                        .iter()
                        .any(|word| word.as_str().contains(['*', '?', '@']));
                if unlisted {
                    out.push(Operand::opaque(UNKNOWN_BASE));
                }
            }
        }
        Some("x" | "e") if !sevenz.has("-so") => {
            if sevenz.absolute_paths() {
                out.push(Operand::opaque(UNKNOWN_BASE));
            }
            out.push(Operand::opaque(sevenz.out_dir.unwrap_or(".")));
        }
        _ => {}
    }
}

/// What a `jar` command line asks for.
#[derive(Default)]
struct JarArgs<'w> {
    mode: Option<char>,
    archives: Vec<&'w str>,
    /// Archives that `-i` or `--generate-index` rewrites.
    indexed: Vec<&'w str>,
    dirs: Vec<&'w str>,
    positionals: Vec<&'w Word>,
    /// Separate value words `jar` only reads in create and update mode: `-C` directories and
    /// the manifest.
    sources: Vec<&'w Word>,
    /// Separate `-f` value words.
    archive_words: Vec<&'w Word>,
    /// `-P` keeps a leading `/` and `..` in member names.
    preserve_paths: bool,
    /// An `@file` argument reads more options and operands from a file the hook does not read.
    argfile: bool,
    /// An option the hook does not know may take the next word as its value.
    unsure: bool,
    /// Option letters still waiting for their value word, in order.
    pending: std::collections::VecDeque<char>,
}

impl<'w> JarArgs<'w> {
    const LONG_VALUES: [(&'static str, char); 10] = [
        ("file", 'f'),
        ("manifest", 'm'),
        ("generate-index", 'i'),
        ("dir", 'C'),
        ("main-class", 'e'),
        ("module-version", 'e'),
        ("hash-modules", 'e'),
        ("module-path", 'p'),
        ("release", 'e'),
        ("date", 'e'),
    ];
    const LONG_FLAGS: [&'static str; 10] = [
        "no-manifest",
        "no-compress",
        "verbose",
        "normalize",
        "keep-old-files",
        "help",
        "help-extra",
        "version",
        "do-not-resolve-by-default",
        "validate",
    ];

    fn parse(args: &'w [Word]) -> Self {
        let mut jar = Self::default();
        let mut words = args.iter().enumerate();
        while let Some((at, arg)) = words.next() {
            if arg.is_redirection() {
                words.next();
                continue;
            }
            let text = arg.as_str();
            if let Some(letter) = jar.pending.pop_front() {
                jar.value(letter, arg.raw_str(), Some(arg));
            } else if text.starts_with('@') {
                jar.argfile = true;
            } else if text == "-C" {
                jar.pending.push_back('C');
            } else if let Some(long) = text.strip_prefix("--") {
                jar.long_option(arg, long);
            } else if let Some(cluster) = text.strip_prefix('-').filter(|rest| !rest.is_empty()) {
                jar.cluster(cluster);
            } else if at == 0 {
                // An old-style first word without a dash, as in `jar xf a.jar`.
                jar.cluster(text);
            } else {
                jar.positionals.push(arg);
            }
        }
        jar
    }

    fn value(&mut self, letter: char, value: &'w str, word: Option<&'w Word>) {
        match letter {
            'f' => {
                self.archives.push(value);
                self.archive_words.extend(word);
            }
            'i' => {
                self.mode = Some('i');
                self.indexed.push(value);
            }
            'C' => {
                self.dirs.push(value);
                self.sources.extend(word);
            }
            'm' => self.sources.extend(word),
            _ => {}
        }
    }

    fn long_option(&mut self, word: &'w Word, long: &str) {
        let (name, attached) = match long.split_once('=') {
            Some((name, _)) => (name, attached_value(word, &format!("--{name}="))),
            None => (long, None),
        };
        let mode = match name {
            "create" => 'c',
            "update" => 'u',
            "extract" => 'x',
            "list" => 't',
            "describe-module" => 'd',
            _ => {
                if let Some(&(_, letter)) =
                    Self::LONG_VALUES.iter().find(|(known, _)| *known == name)
                {
                    match attached {
                        Some(value) => self.value(letter, value, None),
                        None => self.pending.push_back(letter),
                    }
                } else if !Self::LONG_FLAGS.contains(&name) {
                    self.unsure = true;
                }
                return;
            }
        };
        self.mode = Some(mode);
    }

    fn cluster(&mut self, cluster: &str) {
        for letter in cluster.chars() {
            match letter {
                'c' | 'u' | 'x' | 't' | 'd' => self.mode = Some(letter),
                'f' | 'm' | 'e' | 'p' | 'i' => self.pending.push_back(letter),
                'P' => self.preserve_paths = true,
                'v' | '0' | 'M' | 'n' | 'h' | '?' => {}
                _ => self.unsure = true,
            }
        }
    }

    /// Words `jar` only reads: the files it adds and their directories, or the archive and
    /// member names it lists or extracts.
    fn reads(&self) -> Vec<&'w Word> {
        if self.unsure || self.argfile {
            return Vec::new();
        }
        match self.mode {
            Some('c' | 'u') => self
                .positionals
                .iter()
                .chain(&self.sources)
                .copied()
                .collect(),
            Some('x' | 't' | 'd') => self
                .positionals
                .iter()
                .chain(&self.archive_words)
                .copied()
                .collect(),
            Some('i') => self.positionals.clone(),
            _ => Vec::new(),
        }
    }
}

/// `jar c` and `u` write the `-f` archive, `-i` rewrites the archive it indexes, and `x` writes
/// member names it reads from the archive into the current directory. JDK 21 and later extract
/// under `-C` or `--dir` instead, so both count.
fn jar_operands<'w>(args: &'w [Word], out: &mut Vec<Operand<'w>>) {
    let jar = JarArgs::parse(args);
    if jar.argfile {
        out.push(Operand::opaque(UNKNOWN_BASE));
    }
    out.extend(
        jar.indexed
            .iter()
            .map(|raw| Operand::new(ShellOp::Write, raw)),
    );
    match jar.mode {
        Some('c' | 'u') => out.extend(
            jar.archives
                .iter()
                .filter(|raw| **raw != "-")
                .map(|raw| Operand::new(ShellOp::Write, raw)),
        ),
        Some('x') => {
            if jar.preserve_paths {
                out.push(Operand::opaque(UNKNOWN_BASE));
            }
            out.push(Operand::opaque("."));
            out.extend(jar.dirs.iter().map(|raw| Operand::opaque(raw)));
        }
        _ => {}
    }
}

/// Git subcommands that only read, or change the index, refs, objects, config reads or remotes,
/// never files in the working tree.
const GIT_SAFE: [&str; 52] = [
    "",
    "status",
    "log",
    "show",
    "diff",
    "add",
    "commit",
    "fetch",
    "push",
    "branch",
    "tag",
    "blame",
    "annotate",
    "grep",
    "rev-parse",
    "rev-list",
    "ls-files",
    "ls-tree",
    "ls-remote",
    "cat-file",
    "describe",
    "shortlog",
    "reflog",
    "show-ref",
    "show-branch",
    "for-each-ref",
    "merge-base",
    "name-rev",
    "whatchanged",
    "diff-tree",
    "diff-index",
    "diff-files",
    "range-diff",
    "cherry",
    "count-objects",
    "verify-commit",
    "verify-tag",
    "check-ignore",
    "check-attr",
    "check-ref-format",
    "var",
    "version",
    "help",
    "remote",
    "init",
    "hash-object",
    "write-tree",
    "update-index",
    "update-ref",
    "symbolic-ref",
    "fsck",
    "request-pull",
];

/// Stands for a working tree the hook cannot place, as with `--work-tree` or `GIT_DIR`.
const UNKNOWN_BASE: &str = "$(unknown)";

/// Subcommand words split at `--`, skipping redirections and the values of `takes_value`.
fn split_at_dashdash<'w>(args: &'w [Word], takes_value: &[&str]) -> (Vec<&'w Word>, Vec<&'w Word>) {
    let mut before = Vec::new();
    let mut after = Vec::new();
    let mut dashdash = false;
    let mut skip = false;
    for arg in args {
        if std::mem::take(&mut skip) {
            continue;
        }
        let text = arg.as_str();
        if arg.is_redirection() {
            skip = true;
        } else if dashdash {
            after.push(arg);
        } else if text == "--" {
            dashdash = true;
        } else if text.len() > 1 && text.starts_with('-') {
            skip = takes_value.contains(&text);
        } else {
            before.push(arg);
        }
    }
    (before, after)
}

fn paths<'w>(op: ShellOp, words: &[&'w Word], out: &mut Vec<Operand<'w>>) {
    out.extend(
        words
            .iter()
            .map(|word| Operand::new(op, word.raw_str()).recursive(true)),
    );
}

/// What `git checkout` writes. Without `--`, a word that names an existing path is a pathspec,
/// and otherwise it is a branch or commit, so the whole tree changes.
fn git_checkout_operands<'w>(args: &'w [Word], out: &mut Vec<Operand<'w>>) {
    let (before, after) = split_at_dashdash(args, &["-b", "-B", "--orphan", "--conflict"]);
    let flag = |names: &[&str]| args.iter().any(|arg| names.contains(&arg.as_str()));
    if flag(&["-p", "--patch", "--pathspec-from-file"]) {
        out.push(Operand::opaque("."));
    } else if !after.is_empty() {
        paths(ShellOp::Write, &after, out);
    } else if let Some((first, _)) = before.split_first() {
        paths(ShellOp::Write, &before, out);
        let mut tree = Operand::opaque(".");
        tree.unless_path = Some(first.raw_str());
        out.push(tree);
    } else if flag(&["-f", "--force", "-m", "--merge", "--orphan"]) {
        out.push(Operand::opaque("."));
    }
}

fn git_switch_operands<'w>(args: &'w [Word], out: &mut Vec<Operand<'w>>) {
    let takes_value = ["-c", "-C", "--create", "--force-create", "--conflict"];
    let (before, _) = split_at_dashdash(args, &takes_value);
    let rewrites = !before.is_empty()
        || args.iter().any(|arg| {
            matches!(
                arg.as_str(),
                "-" | "-f" | "--force" | "--discard-changes" | "-m" | "--merge" | "--orphan"
            )
        });
    if rewrites {
        out.push(Operand::opaque("."));
    }
}

fn git_checkout_index_operands<'w>(args: &'w [Word], out: &mut Vec<Operand<'w>>) {
    let whole = args.iter().any(|arg| {
        let text = arg.as_str();
        matches!(text, "-a" | "--all" | "--stdin") || text.starts_with("--prefix")
    });
    if whole {
        out.push(Operand::opaque("."));
        return;
    }
    let (before, after) = split_at_dashdash(args, &[]);
    paths(ShellOp::Write, &before, out);
    paths(ShellOp::Write, &after, out);
}

fn git_worktree_operands<'w>(args: &'w [Word], out: &mut Vec<Operand<'w>>) {
    let words = non_options(args, &["-b", "-B", "--reason", "--expire"]);
    let Some((action, rest)) = words.split_first() else {
        return;
    };
    match action.as_str() {
        "list" | "lock" | "unlock" | "prune" | "repair" => {}
        "add" => out.extend(rest.first().map(|path| Operand::opaque(path.raw_str()))),
        "remove" => paths(ShellOp::Remove, &rest[..rest.len().min(1)], out),
        "move" => {
            paths(ShellOp::Remove, &rest[..rest.len().min(1)], out);
            // The new path receives the moved worktree's checkout.
            out.extend(rest.get(1).map(|path| Operand::opaque(path.raw_str())));
        }
        _ => out.push(Operand::opaque(".")),
    }
}

fn git_clone_operands<'w>(args: &'w [Word], out: &mut Vec<Operand<'w>>) {
    let takes_value = [
        "-o",
        "-b",
        "-u",
        "-c",
        "--origin",
        "--branch",
        "--upload-pack",
        "--template",
        "--config",
        "--depth",
        "--reference",
        "--separate-git-dir",
        "--filter",
        "--jobs",
        "-j",
    ];
    let words = non_options(args, &takes_value);
    let dest = words.get(1).map_or(".", |word| word.raw_str());
    out.push(Operand::opaque(dest));
}

/// Paths a git subcommand writes or removes in the working tree. A subcommand that rewrites the
/// tree as a whole, or one the hook does not know, writes anywhere in the repository.
fn git_subcommand_operands<'w>(sub: &str, args: &'w [Word], out: &mut Vec<Operand<'w>>) {
    let flag = |names: &[&str]| args.iter().any(|arg| names.contains(&arg.as_str()));
    // `diff`, `log` and `show` write their output to a file with `--output`.
    out.extend(
        long_option_values(args, "--output")
            .into_iter()
            .map(|raw| Operand::new(ShellOp::Write, raw)),
    );
    let tree = |out: &mut Vec<Operand<'w>>| out.push(Operand::opaque("."));
    match sub {
        _ if GIT_SAFE.contains(&sub) => {}
        "config" => {
            let reads = args.iter().any(|arg| {
                let text = arg.as_str();
                text.starts_with("--get") || matches!(text, "--list" | "-l" | "get" | "list")
            });
            if !reads {
                tree(out);
            }
        }
        "checkout" => git_checkout_operands(args, out),
        "switch" => git_switch_operands(args, out),
        "checkout-index" => git_checkout_index_operands(args, out),
        "worktree" => git_worktree_operands(args, out),
        "clone" => git_clone_operands(args, out),
        "restore" => {
            let index_only = flag(&["--staged", "-S"]) && !flag(&["--worktree", "-W"]);
            if args
                .iter()
                .any(|arg| arg.as_str().starts_with("--pathspec-from-file"))
            {
                tree(out);
            } else if !index_only {
                let (before, after) = split_at_dashdash(args, &["-s", "--source", "--conflict"]);
                paths(ShellOp::Write, &before, out);
                paths(ShellOp::Write, &after, out);
            }
        }
        "rm" if !flag(&["--cached"]) => {
            paths(
                ShellOp::Remove,
                &non_options(args, &["--pathspec-from-file"]),
                out,
            );
        }
        "mv" => paths(ShellOp::Write, &non_options(args, &[]), out),
        "reset" if flag(&["--hard", "--merge", "--keep"]) => tree(out),
        "read-tree" if flag(&["-u"]) => tree(out),
        "rm" | "reset" | "read-tree" => {}
        "stash" => {
            let action = non_options(args, &["-m", "--message"]);
            let keeps_tree = action.first().is_some_and(|action| {
                matches!(
                    action.as_str(),
                    "list" | "show" | "create" | "store" | "drop" | "clear"
                )
            });
            if !keeps_tree {
                tree(out);
            }
        }
        "clean" => {
            if has_flag(args, &['n'], "--dry-run") {
                return;
            }
            let pathspecs = non_options(args, &["-e", "--exclude"]);
            if pathspecs.is_empty() {
                tree(out);
            } else {
                out.extend(pathspecs.iter().map(|word| {
                    Operand::new(ShellOp::Remove, word.raw_str())
                        .recursive(true)
                        .soft()
                }));
            }
        }
        "apply" if flag(&["--check", "--stat", "--numstat", "--summary", "--cached"]) => {}
        _ => tree(out),
    }
}

fn git_operands<'w>(words: &'w [Word], args: &'w [Word], out: &mut Vec<Operand<'w>>) {
    let GitArgs {
        sub,
        globals,
        sub_args,
        ..
    } = parse_git_args(args);
    let mut bases: Vec<&str> = globals
        .windows(2)
        .filter(|pair| pair[0].as_str() == "-C")
        .map(|pair| pair[1].raw_str())
        .collect();
    let foreign = globals.iter().any(|arg| {
        let text = arg.as_str();
        text.starts_with("--git-dir") || text.starts_with("--work-tree")
    }) || words.iter().any(|word| {
        let text = word.as_str();
        text.starts_with("GIT_DIR=") || text.starts_with("GIT_WORK_TREE=")
    });
    if foreign {
        bases.push(UNKNOWN_BASE);
    }
    let start = out.len();
    git_subcommand_operands(sub, sub_args, out);
    if !bases.is_empty() {
        let shared: Rc<[&str]> = Rc::from(bases);
        for operand in &mut out[start..] {
            operand.bases = Some(Rc::clone(&shared));
        }
    }
}

/// Files a download tool writes, and whether it also writes a file named by the server or URL,
/// as `curl -O` and a plain `wget URL` do.
struct Download<'w> {
    files: Vec<&'w str>,
    remote_named: bool,
}

/// Reads `curl` and `wget` options, including clusters such as `-sSo FILE` and attached values
/// such as `-oFILE`.
fn parse_download<'w>(program: &str, args: &'w [Word]) -> Download<'w> {
    // Short options that take a value, those of them that name a written file, and the one that
    // names the downloaded document.
    let (value_letters, write_letters, document) = if program == "curl" {
        ("AbcCdDeEFhHKmoPQrtTuUwxXyYz", "ocD", 'o')
    } else {
        ("oaeiBtOTwQPUlARDXI", "Ooa", 'O')
    };
    let (write_long, document_long, remote_long): (&[&str], &str, &[&str]) = if program == "curl" {
        (
            &["--output", "--cookie-jar", "--dump-header"],
            "--output",
            &[
                "--remote-name",
                "--remote-name-all",
                "--remote-header-name",
                "--output-dir",
            ],
        )
    } else {
        (
            &["--output-document", "--output-file", "--append-output"],
            "--output-document",
            &["--directory-prefix"],
        )
    };
    let mut download = Download {
        files: Vec::new(),
        remote_named: false,
    };
    let mut named_document = false;
    // Options are matched on the unquoted word, as the program sees it, and values keep their
    // raw text so the hook expands them once.
    let mut words = args.iter();
    while let Some(word) = words.next() {
        let text = word.as_str();
        if text.starts_with("--") {
            let (name, value) = text.split_once('=').map_or((text, None), |(name, _)| {
                (name, attached_value(word, &format!("{name}=")))
            });
            download.remote_named |= remote_long.contains(&name);
            if write_long.contains(&name) {
                named_document |= name == document_long;
                download
                    .files
                    .extend(value.or_else(|| words.next().map(Word::raw_str)));
            }
        } else if let Some(cluster) = text.strip_prefix('-') {
            for (at, letter) in cluster.char_indices() {
                download.remote_named |= program == "curl" && matches!(letter, 'O' | 'J');
                if !value_letters.contains(letter) {
                    continue;
                }
                let end = at + letter.len_utf8();
                let value = if end == cluster.len() {
                    words.next().map(Word::raw_str)
                } else {
                    Some(short_value(word, &text[..=end]))
                };
                if write_letters.contains(letter) {
                    named_document |= letter == document;
                    download.files.extend(value);
                }
                break;
            }
        }
    }
    download.remote_named |= program == "wget" && !named_document;
    download
}

fn download_operands<'w>(program: &str, args: &'w [Word], out: &mut Vec<Operand<'w>>) {
    out.extend(
        parse_download(program, args)
            .files
            .into_iter()
            .map(|raw| Operand::new(ShellOp::Write, raw)),
    );
}

fn edit_in_place_operands<'w>(program: &str, args: &'w [Word], out: &mut Vec<Operand<'w>>) {
    let in_place = match program {
        "sed" | "gsed" => {
            has_flag(args, &['i'], "--in-place")
                || args
                    .iter()
                    .any(|arg| arg.as_str().starts_with("--in-place="))
        }
        "perl" | "ruby" => has_flag(args, &['i'], "-i"),
        _ => args
            .windows(2)
            .any(|pair| pair[0].as_str() == "-i" && pair[1].as_str() == "inplace"),
    };
    if !in_place {
        return;
    }
    // Options that take a value, then those that give the script. An option only some versions
    // read with a value, such as perl's `-I`, is left out, so the word after it is checked too.
    let (takes_value, script_options): (&[&str], &[&str]) = match program {
        "sed" | "gsed" => (
            &["-e", "-f", "-l", "--expression", "--file", "--line-length"],
            &["-e", "-f", "--expression", "--file"],
        ),
        "perl" => (&["-e", "-E"], &["-e", "-E"]),
        "ruby" => (&["-e", "-I", "-r", "-E", "-C"], &["-e"]),
        _ => (
            &[
                "-f",
                "-v",
                "-F",
                "-e",
                "-E",
                "-l",
                "-i",
                "--file",
                "--assign",
                "--source",
                "--include",
                "--load",
            ],
            &["-f", "-e", "-E", "--file", "--source"],
        ),
    };
    let mut paths = non_options(args, takes_value);
    // An awk program, or a sed script given without `-e`, is the first operand.
    let has_script_option = args
        .iter()
        .any(|arg| script_options.contains(&arg.as_str()));
    if !has_script_option && !paths.is_empty() {
        paths.remove(0);
    }
    out.extend(
        paths
            .into_iter()
            .map(|word| Operand::new(ShellOp::Write, word.raw_str())),
    );
}

fn shell_operands(words: &[Word]) -> Vec<Operand<'_>> {
    let mut out: Vec<Operand<'_>> = words
        .windows(2)
        .filter(|pair| pair[0].is_redirection() && pair[0].text == ">" && !pair[1].is_redirection())
        .map(|pair| Operand::new(ShellOp::Write, pair[1].raw_str()))
        .collect();
    let (program, args) = shell_program(words);
    match program {
        "rm" | "unlink" | "shred" => {
            let recursive = has_flag(args, &['r', 'R'], "--recursive");
            out.extend(
                non_options(args, &["-n", "-s", "--iterations"])
                    .into_iter()
                    .map(|word| Operand::new(ShellOp::Remove, word.raw_str()).recursive(recursive)),
            );
        }
        "cp" | "install" | "ln" | "mv" => copy_operands(program, args, &mut out),
        "ditto" => ditto_operands(args, &mut out),
        "rsync" => rsync_operands(args, &mut out),
        "tar" | "gtar" | "bsdtar" => tar_operands(args, &mut out),
        "unzip" => unzip_operands(args, &mut out),
        "7z" | "7za" | "7zr" | "7zz" => sevenzip_operands(args, &mut out),
        "jar" => jar_operands(args, &mut out),
        "cpio" | "bsdcpio" => cpio_operands(args, &mut out),
        "patch" | "gpatch" => patch_operands(args, &mut out),
        "gzip" | "gunzip" | "pigz" | "unpigz" => {
            let program = if program == "unpigz" {
                "gunzip"
            } else {
                program
            };
            gzip_operands(program, args, &mut out);
        }
        "trash" | "trash-put" => out.extend(
            non_options(args, &[])
                .into_iter()
                .map(|word| Operand::new(ShellOp::Remove, word.raw_str()).recursive(true)),
        ),
        "tee" | "touch" | "truncate" | "sponge" => out.extend(
            non_options(args, &["-s", "--size", "-r", "--reference", "-d", "-t"])
                .into_iter()
                .map(|word| Operand::new(ShellOp::Write, word.raw_str())),
        ),
        "chmod" | "chown" | "chgrp" => {
            let recursive = has_flag(args, &['R'], "--recursive");
            let by_reference = args
                .iter()
                .any(|arg| arg.as_str().starts_with("--reference"));
            let paths = non_options(args, &["--reference"]);
            out.extend(
                paths
                    .into_iter()
                    .skip(usize::from(!by_reference))
                    .map(|word| {
                        let mut operand =
                            Operand::new(ShellOp::Write, word.raw_str()).recursive(recursive);
                        operand.soft = recursive;
                        operand
                    }),
            );
        }
        "curl" | "wget" => download_operands(program, args, &mut out),
        "ex" | "ed" | "vi" | "vim" | "nvim" | "nano" | "emacs" => out.extend(
            non_options(args, &["-c", "-S", "-u", "--cmd"])
                .into_iter()
                .map(|word| Operand::new(ShellOp::Write, word.raw_str())),
        ),
        "dd" => out.extend(
            args.iter()
                .filter_map(|arg| attached_value(arg, "of="))
                .map(|raw| Operand::new(ShellOp::Write, raw)),
        ),
        "git" => git_operands(words, args, &mut out),
        "python" | "python3" | "node" | "ruby" | "perl" | "awk"
            if args.iter().any(|arg| inline_script_writes(arg.as_str())) =>
        {
            interpreter_code_operands(program, args, &mut out);
        }
        "sed" | "gsed" | "perl" | "ruby" | "awk" | "gawk" => {
            edit_in_place_operands(program, args, &mut out);
        }
        _ => {}
    }
    out
}

/// Paths that interpreter code among the arguments writes. A here-string is the program only
/// when the interpreter reads its program from stdin and no later redirection replaces it.
/// Otherwise it is data, so a path in it is a question. A relative path is a question too when
/// an option such as `ruby -C dir` moves the program elsewhere.
fn interpreter_code_operands<'w>(program: &str, args: &'w [Word], out: &mut Vec<Operand<'w>>) {
    let run = interpreter_run(program, args, &[]);
    let mut tracker = StdinTracker::default();
    tracker.apply(args);
    let stdin_word = match tracker.stdin() {
        Some(StdinSource::HereString(at)) if run.stdin_program => Some(at),
        _ => None,
    };
    for (at, arg) in args.iter().enumerate() {
        let here_string = at
            .checked_sub(1)
            .is_some_and(|op| args[op].is_redirection() && args[op].as_str() == "<<<");
        let data = here_string && stdin_word != Some(at);
        out.extend(
            script_paths(arg.as_str())
                .filter(|name| !name.is_empty() && !name.starts_with('-'))
                .map(|name| Operand {
                    literal: true,
                    soft: data || (run.moves_dir && Path::new(name).is_relative()),
                    ..Operand::new(ShellOp::Write, name)
                }),
        );
    }
}

/// Words in a command that suggest it can reach a protected file: the generated and specified
/// trees, Lean and feature files, the wire module, entrypoints and hook files.
const PROTECTED_TOKENS: [&str; 11] = [
    "formal",
    "specs",
    ".lean",
    ".feature",
    "oraclewire",
    "lakefile",
    ".agents",
    ".claude",
    ".codex",
    "hooks",
    "settings",
];

/// Words that name the hook binary and its build tree but are common in unrelated commands, so
/// they count only as operands of a statement that writes or runs something.
const WEAK_TOKENS: [&str; 2] = ["bluffproof", "target"];

fn mentions_strongly(text: &str) -> bool {
    let lower = text.to_ascii_lowercase();
    PROTECTED_TOKENS.iter().any(|token| lower.contains(token))
}

fn mentions_protected(text: &str) -> bool {
    let lower = text.to_ascii_lowercase();
    PROTECTED_TOKENS
        .iter()
        .chain(&WEAK_TOKENS)
        .any(|token| lower.contains(token))
}

/// Programs that only read or print, so their operands are never written or run.
const READ_ONLY_PROGRAMS: [&str; 26] = [
    "less", "more", "grep", "egrep", "fgrep", "rg", "wc", "diff", "cmp", "ls", "stat", "file",
    "realpath", "readlink", "dirname", "basename", "tree", "du", "test", "[", "[[", "cd", "pushd",
    "popd", "which", "type",
];

/// Whether a statement writes or runs something with its operands.
fn statement_acts(words: &[Word]) -> bool {
    let (program, args) = shell_program(words);
    if program.is_empty() || READ_ONLY_PROGRAMS.contains(&program) {
        return false;
    }
    if DATA_PROGRAMS.contains(&program) && !matches!(program, "tee" | "sort") {
        return false;
    }
    if program == "git" {
        let git = parse_git_args(args);
        let mut operands = Vec::new();
        git_subcommand_operands(git.sub, git.sub_args, &mut operands);
        return !operands.is_empty();
    }
    true
}

/// Whether a weak token names a path the statement writes or runs: a redirection target, an
/// assignment, or any non-option word of a statement that acts or feeds one that does.
fn weakly_reaches(words: &[Word], feeds_pipe: bool) -> bool {
    let weak = |word: &Word| {
        let lower = word.raw_str().to_ascii_lowercase();
        WEAK_TOKENS.iter().any(|token| lower.contains(token))
    };
    // What a statement pipes into one that acts, or assigns, may become another command's
    // operand.
    let acts = feeds_pipe || statement_acts(words);
    let program_at = shell_program_word_index(words).unwrap_or(words.len());
    words.iter().enumerate().any(|(at, word)| {
        let redirected = at > 0 && words[at - 1].is_redirection();
        let operand = acts && !word.is_redirection() && !word.as_str().starts_with('-');
        (redirected || operand || at < program_at) && weak(word)
    })
}

/// Whether `dir` lies in a tree that holds protected files, so any unknown path there could be
/// one of them.
fn inside_protected_tree(root: &Path, dir: &Path) -> bool {
    dir.strip_prefix(root).is_ok_and(|rel| {
        rel.components().next().is_some_and(|top| {
            let top = top.as_os_str().to_string_lossy();
            ["formal", "specs", ".agents", ".claude", ".codex"]
                .iter()
                .any(|name| top.eq_ignore_ascii_case(name))
        }) || openspec::is_verified_tree(root, rel)
    })
}

/// Whether a statement runs `openspec archive` on a change that would rewrite a verified spec.
/// The program may be behind a runner, as in `npx @fission-ai/openspec@latest archive add-x`.
fn archives_verified_spec(root: &Path, words: &[Word]) -> bool {
    let is_openspec = |word: &Word| {
        let text = word.as_str();
        let name = text.rsplit('/').next().unwrap_or(text);
        name.split('@').next() == Some("openspec")
    };
    let Some(at) = words.iter().position(is_openspec) else {
        return false;
    };
    let args = non_options(&words[at + 1..], &["--store"]);
    let Some(archive) = args.iter().position(|arg| arg.as_str() == "archive") else {
        return false;
    };
    let change = args.get(archive + 1).map(|word| word.as_str());
    openspec::archive_changes_verified(root, change)
}

/// Commands whose effect on files the hook does not read: code passed as a string, files run as
/// scripts, programs that take their targets from input, and programs named by an expansion.
fn unmodelled_program(words: &[Word]) -> bool {
    let splits_string = words
        .iter()
        .any(|word| word.as_str().rsplit('/').next() == Some("env"))
        && words
            .iter()
            .any(|word| word.as_str() == "-S" || word.as_str().starts_with("--split-string"));
    let Some(index) = shell_program_word_index(words) else {
        return splits_string;
    };
    let word = &words[index];
    let program = word.text.rsplit('/').next().unwrap_or("");
    let args = &words[index + 1..];
    let raw = word.raw_str();
    let brace_expanded = raw.contains('{') && (raw.contains(',') || raw.contains(".."));
    if splits_string || brace_expanded || raw.contains(['$', '`']) {
        return true;
    }
    match program {
        "eval" | "xargs" | "source" | "." | "parallel" => true,
        "python" | "python3" | "node" | "ruby" | "perl" | "awk" | "deno" | "bun" | "php" => {
            args.iter().any(|arg| inline_script_writes(arg.as_str()))
        }
        "bash" | "sh" | "zsh" | "dash" | "ksh" | "fish" => has_flag(args, &['c'], "-c"),
        "git" => git_runs_configured_code(&words[..index], args),
        "curl" | "wget" => parse_download(program, args).remote_named,
        "find" => args.iter().any(|arg| {
            matches!(
                arg.as_str(),
                "-delete"
                    | "-exec"
                    | "-execdir"
                    | "-ok"
                    | "-okdir"
                    | "-fprint"
                    | "-fprintf"
                    | "-fls"
            )
        }),
        _ => false,
    }
}

/// Environment variables that make git run a command or read other config.
const GIT_CODE_ENV: [&str; 11] = [
    "GIT_PAGER",
    "GIT_EXTERNAL_DIFF",
    "GIT_SSH_COMMAND",
    "GIT_SSH",
    "GIT_EDITOR",
    "GIT_SEQUENCE_EDITOR",
    "GIT_ASKPASS",
    "GIT_PROXY_COMMAND",
    "PAGER",
    "EDITOR",
    "VISUAL",
];

/// Whether config set on the command line or in the environment may make a git subcommand run
/// a command, such as `-c core.pager=...` or `GIT_EXTERNAL_DIFF=...`.
fn git_runs_configured_code(env: &[Word], args: &[Word]) -> bool {
    parse_git_args(args).globals.iter().any(|arg| {
        let text = arg.as_str();
        text.starts_with("-c") || text.starts_with("--config-env")
    }) || env.iter().any(|word| {
        word.as_str()
            .split_once('=')
            .is_some_and(|(name, _)| GIT_CODE_ENV.contains(&name) || name.starts_with("GIT_CONFIG"))
    })
}

/// Programs whose writes `shell_operands` and `unmodelled_program` read, and programs that only
/// read the files they name, so a protected path among their arguments needs no question.
const KNOWN_PROGRAMS: [&str; 92] = [
    "rm",
    "unlink",
    "shred",
    "cp",
    "install",
    "ln",
    "mv",
    "tee",
    "touch",
    "truncate",
    "sponge",
    "chmod",
    "chown",
    "chgrp",
    "curl",
    "wget",
    "ex",
    "ed",
    "vi",
    "vim",
    "nvim",
    "nano",
    "emacs",
    "dd",
    "git",
    "python",
    "python3",
    "node",
    "ruby",
    "perl",
    "awk",
    "gawk",
    "sed",
    "gsed",
    "deno",
    "bun",
    "php",
    "eval",
    "xargs",
    "source",
    ".",
    "parallel",
    "bash",
    "sh",
    "zsh",
    "dash",
    "ksh",
    "fish",
    "find",
    "cat",
    "less",
    "more",
    "head",
    "tail",
    "grep",
    "egrep",
    "fgrep",
    "rg",
    "wc",
    "diff",
    "cmp",
    "ls",
    "stat",
    "file",
    "lake",
    "lean",
    "cd",
    "pushd",
    "test",
    "[",
    "bluffproof",
    "realpath",
    "readlink",
    "dirname",
    "basename",
    "tree",
    "du",
    "for",
    "case",
    "select",
    "[[",
    "export",
    "declare",
    "typeset",
    "local",
    "readonly",
    "unset",
    "set",
    "read",
    "mkdir",
    "rmdir",
    "popd",
];

const INTERPRETERS: [&str; 10] = [
    "python", "python3", "node", "ruby", "perl", "awk", "gawk", "deno", "bun", "php",
];

/// Whether a statement may touch a protected file in a way the hook does not model: a program it
/// does not know with a protected file, or a directory in a protected tree, among its arguments,
/// as in `rsync --link-dest=formal/Specs a/ b/` and `tar -xf a.tar -C formal/Specs`, or inline code
/// such as `python3 -c` that names a protected file.
fn names_protected_unmodelled(
    root: &Path,
    stmt: &ShellStmt,
    approved: bool,
    budget: &Cell<usize>,
) -> bool {
    let (program, args) = shell_program(&stmt.words);
    let protected =
        |target: &ClassifiedTarget| shell_verdict(root, ShellOp::Write, target, approved).is_some();
    if INTERPRETERS.contains(&program) {
        return inline_scripts(program, args)
            .flat_map(script_paths)
            .any(|name| {
                resolve_literal(root, &stmt.dir, name, budget)
                    .targets
                    .iter()
                    .any(protected)
            });
    }
    if program.is_empty()
        || KNOWN_PROGRAMS.contains(&program)
        || DATA_PROGRAMS.contains(&program)
        || is_patch_tool(program)
    {
        return false;
    }
    let reads = modelled_reads(program, args);
    let mut after_redirect = false;
    args.iter().any(|arg| {
        if std::mem::take(&mut after_redirect) || arg.is_redirection() {
            after_redirect = arg.is_redirection();
            return false;
        }
        if reads.iter().any(|read| std::ptr::eq(*read, arg)) {
            return false;
        }
        let raw = arg.raw_str();
        std::iter::once(raw)
            .chain(raw.split_once('=').map(|(_, value)| value))
            .filter_map(|raw| expand_shell_word(&stmt.dir, raw, true))
            .filter(|expanded| {
                let flags = &expanded.flags;
                !(flags.unresolved || flags.wildcard || flags.complex || expanded.text.is_empty())
                    && (!stmt.uncertain || Path::new(&expanded.text).is_absolute())
            })
            .any(|expanded| {
                let path = stmt.dir.join(&expanded.text);
                literal_path_kind(root, &path).is_some_and(|target| protected(&target))
                    || (path.is_dir() && inside_protected_tree(root, &lexical_path(&path)))
            })
    })
}

/// The words of a heredoc's statement that follow its delimiter on the header line, as `tool.py`
/// in `python3 <<'EOF' tool.py`. They are arguments too.
fn words_after_heredoc_op(rest: &str) -> Vec<Word> {
    // A leading word keeps a pipe or `;` at the start of `rest` from starting the statement.
    let mut statements = shell_statements(&format!("x {rest}")).into_iter();
    let mut words = statements.next().unwrap_or_default();
    if words.first().is_some_and(|word| word.as_str() == "x") {
        words.remove(0);
    }
    words
}

/// Where an interpreter takes its program from, and where it runs it.
#[derive(Clone, Copy, Default)]
struct InterpreterRun {
    /// The interpreter reads its program from stdin, so input fed to it there is the program.
    stdin_program: bool,
    /// An option such as `ruby -C dir` or `perl -xdir` changes the working directory before the
    /// program runs, so its relative paths start somewhere the hook does not follow.
    moves_dir: bool,
}

/// Reads an interpreter's options and operand. It reads its program from stdin when no script
/// operand is named, or the operand is `-` or a stdin device such as `/dev/stdin`. Code given in
/// an option such as `-c`, a module such as `python3 -m`, or a named script makes stdin plain
/// input. Words after the operand are the program's own arguments.
fn interpreter_run(program: &str, before: &[Word], after: &[Word]) -> InterpreterRun {
    let mut run = InterpreterRun::default();
    let Some(interpreter) = StdinInterpreter::of(program) else {
        return run;
    };
    let mut options = true;
    let mut words = before.iter().chain(after);
    while let Some(word) = words.next() {
        let text = word.as_str();
        if word.is_redirection() {
            words.next();
        } else if options && text == "--" {
            options = false;
        } else if options && text.len() > 1 && text.starts_with('-') {
            match interpreter.option(text) {
                OptionWord::Code => return run,
                OptionWord::Switches {
                    takes_next,
                    moves_dir,
                } => {
                    run.moves_dir |= moves_dir;
                    if takes_next {
                        words.next();
                    }
                }
            }
        } else {
            run.stdin_program = STDIN_SCRIPTS.contains(&text);
            return run;
        }
    }
    run.stdin_program = true;
    run
}

/// Script operands that name the interpreter's own stdin.
const STDIN_SCRIPTS: [&str; 4] = ["-", "/dev/stdin", "/dev/fd/0", "/proc/self/fd/0"];

#[derive(Clone, Copy)]
enum StdinInterpreter {
    Python,
    Node,
    Ruby,
    Perl,
}

/// What an option word does to where the interpreter takes its program from.
enum OptionWord {
    /// It gives the program, as `-c`, `-m`, `-e` or `--eval`.
    Code,
    /// Only switches. `takes_next` when its last option takes the next word as its value, and
    /// `moves_dir` when one of them changes the working directory.
    Switches { takes_next: bool, moves_dir: bool },
}

impl StdinInterpreter {
    fn of(program: &str) -> Option<Self> {
        match program {
            "python" | "python3" => Some(Self::Python),
            "node" => Some(Self::Node),
            "ruby" => Some(Self::Ruby),
            "perl" => Some(Self::Perl),
            _ => None,
        }
    }

    fn option(self, text: &str) -> OptionWord {
        let Some(long) = text.strip_prefix("--") else {
            return self.short_cluster(&text[1..]);
        };
        let name = long.split_once('=').map_or(long, |(name, _)| name);
        if matches!(name, "eval" | "print") {
            return OptionWord::Code;
        }
        let takes_value: &[&str] = match self {
            Self::Python => &["check-hash-based-pycs"],
            Self::Node => &[
                "require",
                "import",
                "loader",
                "experimental-loader",
                "conditions",
                "input-type",
            ],
            Self::Ruby | Self::Perl => &[],
        };
        OptionWord::Switches {
            takes_next: !long.contains('=') && takes_value.contains(&name),
            moves_dir: false,
        }
    }

    /// Reads a short option cluster letter by letter. An option with a value takes the rest of
    /// the cluster, so `perl -MFile::Copy` loads a module and `ruby -Ke` sets an encoding, while
    /// `perl -le` and `perl -de` still give code with `-e`, since `-l` and `-d` only take digits
    /// or a `:module`. `ruby -C`/`-X` and an attached `-x` directory for ruby or perl change the
    /// working directory.
    fn short_cluster(self, cluster: &str) -> OptionWord {
        use StdinInterpreter::{Node, Perl, Python, Ruby};
        let digits = |rest: &str| rest.trim_start_matches(|c: char| c.is_ascii_digit()).len();
        let mut rest = cluster;
        let mut moves_dir = false;
        while let Some(letter) = rest.chars().next() {
            rest = &rest[letter.len_utf8()..];
            let skip = match (self, letter) {
                (Python, 'c' | 'm') | (Node, 'e' | 'p') | (Ruby, 'e') | (Perl, 'e' | 'E') => {
                    return OptionWord::Code;
                }
                (Python, 'W' | 'X')
                | (Node, 'r' | 'C')
                | (Ruby, 'I' | 'r' | 'E' | 'C' | 'X')
                | (Perl, 'I') => {
                    return OptionWord::Switches {
                        takes_next: rest.is_empty(),
                        moves_dir: moves_dir || matches!((self, letter), (Ruby, 'C' | 'X')),
                    };
                }
                (Ruby | Perl, 'x') => {
                    moves_dir |= !rest.is_empty();
                    break;
                }
                (Ruby, 'F' | 'i') | (Perl, 'M' | 'm' | 'i' | 'C' | 'F' | 'D') => break,
                (Ruby, 'W') | (Perl, 'V') if rest.starts_with(':') => break,
                (Ruby, 'K') => rest.chars().next().map_or(0, char::len_utf8),
                (Ruby, '0' | 'T' | 'W') | (Perl, 'l') => rest.len() - digits(rest),
                (Perl, '0') => match rest.strip_prefix(['x', 'X']) {
                    Some(hex) => {
                        rest.len()
                            - hex
                                .trim_start_matches(|c: char| c.is_ascii_hexdigit())
                                .len()
                    }
                    None => rest.len() - digits(rest),
                },
                (Perl, 'd') => {
                    let module = rest.strip_prefix('t').unwrap_or(rest);
                    if module.starts_with([':', '=']) {
                        break;
                    }
                    rest.len() - module.len()
                }
                _ => 0,
            };
            rest = &rest[skip..];
        }
        OptionWord::Switches {
            takes_next: false,
            moves_dir,
        }
    }
}

/// Words of a program whose writes `shell_operands` models that the program only reads, or that
/// it writes in a way the operands already cover, so a protected path among them needs no
/// question. Option values stay out unless the parser knows the option.
fn modelled_reads<'w>(program: &str, args: &'w [Word]) -> Vec<&'w Word> {
    match program {
        "rsync" => {
            let paths = non_options(args, &RSYNC_VALUE_OPTIONS);
            let Some((dest, sources)) = paths.split_last().filter(|_| paths.len() > 1) else {
                return Vec::new();
            };
            // The destination is the last positional only when no option the hook does not know
            // took a value after the sources, as `--info progress2` would.
            let at = args.iter().position(|arg| std::ptr::eq(arg, *dest));
            let after_source = at.and_then(|at| at.checked_sub(1)).is_some_and(|before| {
                sources
                    .iter()
                    .any(|src| std::ptr::eq(*src, std::ptr::from_ref(&args[before])))
            });
            if after_source { paths } else { vec![*dest] }
        }
        "tar" | "gtar" | "bsdtar" => TarArgs::parse(args).reads,
        "patch" | "gpatch" => PatchArgs::parse(args).reads(),
        "gzip" | "gunzip" | "pigz" | "unpigz" => {
            let program = if program == "unpigz" {
                "gunzip"
            } else {
                program
            };
            GzipArgs::parse(program, args).reads()
        }
        "7z" | "7za" | "7zr" | "7zz" => SevenZipArgs::parse(args).reads(),
        "jar" => JarArgs::parse(args).reads(),
        _ => Vec::new(),
    }
}

/// Code an interpreter takes as an argument, such as `python3 -c CODE` and `perl -pe CODE`.
fn inline_scripts<'w>(program: &str, args: &'w [Word]) -> impl Iterator<Item = &'w str> {
    let clusters = matches!(program, "perl" | "ruby");
    args.windows(2).filter_map(move |pair| {
        let option = pair[0].as_str();
        let takes_code = matches!(
            option,
            "-c" | "-e" | "-E" | "--eval" | "-p" | "--print" | "-r"
        ) || (clusters
            && option.starts_with('-')
            && !option.starts_with("--")
            && option.ends_with(['e', 'E']));
        takes_code.then(|| pair[1].as_str())
    })
}

/// Variables the command sets, as in `D=formal; rm $D/x`. The hook reads variables from its own
/// environment, which does not hold the command's assignments, so a path using one is unknown.
fn assigned_vars(statements: &[ShellStmt]) -> Vec<&str> {
    let mut assigned: Vec<&str> = Vec::new();
    for stmt in statements {
        let program_at = shell_program_word_index(&stmt.words).unwrap_or(stmt.words.len());
        let (program, args) = shell_program(&stmt.words);
        let prefix = stmt.words[..program_at].iter();
        let declared: Box<dyn Iterator<Item = &Word>> = match program {
            "export" | "declare" | "typeset" | "local" | "readonly" | "read" => {
                Box::new(args.iter().filter(|arg| !arg.as_str().starts_with('-')))
            }
            "for" => Box::new(args.iter().take(1)),
            _ => Box::new(std::iter::empty()),
        };
        assigned.extend(prefix.chain(declared).filter_map(|word| {
            let name = word.as_str().split('=').next()?;
            is_shell_var_name(name).then_some(name)
        }));
    }
    assigned
}

fn uses_var(raw: &str, names: &[&str]) -> bool {
    names.iter().any(|name| {
        (*name == "HOME" && raw.starts_with('~'))
            || raw.match_indices('$').any(|(at, _)| {
                let rest = raw[at + 1..].strip_prefix('{').unwrap_or(&raw[at + 1..]);
                rest.strip_prefix(name).is_some_and(|tail| {
                    !tail.starts_with(|ch: char| ch.is_ascii_alphanumeric() || ch == '_')
                })
            })
    })
}

/// What the hook found about an operand.
#[derive(Default)]
struct Resolved {
    targets: Vec<ClassifiedTarget>,
    /// The targets come from a looser match than the shell's, such as a bracket glob read as `?`.
    approximate: bool,
    /// The operand names a path the hook cannot work out.
    unknown: bool,
    /// The hook gave up on a walk or a directory, so the answer must be a question whatever the
    /// command mentions.
    forced: bool,
}

impl Resolved {
    fn unknown() -> Self {
        Self {
            unknown: true,
            ..Self::default()
        }
    }

    fn forced() -> Self {
        Self {
            forced: true,
            ..Self::default()
        }
    }
}

/// Longest `-C` base the hook follows. Git rejects longer paths, and the bound keeps each
/// operand's cost independent of how many `-C` options a command has.
const MAX_BASE_PATH: usize = 4096;

/// The directory `git -C` options lead to from `dir`, or `None` when the hook cannot tell.
fn based_dir(dir: &Path, bases: &[&str]) -> Option<PathBuf> {
    let mut base = dir.to_path_buf();
    for raw in bases {
        let expanded = expand_shell_word(&base, raw, true)?;
        if expanded.flags.unresolved {
            return None;
        }
        if !matches!(expanded.text.as_str(), "" | ".") {
            base.push(expanded.text);
        }
        if base.as_os_str().len() > MAX_BASE_PATH {
            return None;
        }
    }
    Some(base)
}

/// Resolves the `-C` bases of a statement's operands once, since they all share them.
#[derive(Default)]
struct BaseCache<'w> {
    bases: Option<Rc<[&'w str]>>,
    dir: Option<PathBuf>,
    uses_vars: bool,
}

impl<'w> BaseCache<'w> {
    /// The operand's directory, or `None` when a base cannot be resolved, and whether a base
    /// uses a variable the command assigns.
    fn dir(
        &mut self,
        stmt_dir: &Path,
        bases: Option<&Rc<[&'w str]>>,
        assigned: &[&str],
    ) -> (Option<PathBuf>, bool) {
        let Some(bases) = bases else {
            return (Some(stmt_dir.to_path_buf()), false);
        };
        if !self
            .bases
            .as_ref()
            .is_some_and(|cached| Rc::ptr_eq(cached, bases))
        {
            self.bases = Some(Rc::clone(bases));
            self.dir = based_dir(stmt_dir, bases);
            self.uses_vars = bases.iter().any(|raw| uses_var(raw, assigned));
        }
        (self.dir.clone(), self.uses_vars)
    }
}

fn resolve_operand(
    root: &Path,
    dir: &Path,
    uncertain: bool,
    operand: &Operand<'_>,
    budget: &Cell<usize>,
) -> Resolved {
    if operand.literal {
        return resolve_literal(root, dir, operand.raw, budget);
    }
    if operand.op == ShellOp::Unseen {
        return resolve_opaque(root, dir, uncertain, operand);
    }
    let Some(expanded) = expand_shell_word(dir, operand.raw, true) else {
        return Resolved::unknown();
    };
    let text = expanded.text;
    let absolute = Path::new(&text).is_absolute();
    if uncertain && !absolute {
        // A relative path under a directory the hook lost track of.
        let names_project = root
            .file_name()
            .is_some_and(|name| Path::new(&text).iter().any(|part| part == name));
        let suspicious = mentions_protected(operand.raw)
            || names_project
            || expanded.flags.wildcard
            || expanded.flags.complex
            || expanded.flags.unresolved
            || matches!(text.as_str(), "" | "." | "..");
        return if suspicious {
            Resolved::forced()
        } else {
            Resolved::default()
        };
    }
    if expanded.flags.unresolved {
        return Resolved::unknown();
    }
    if text.is_empty() {
        return Resolved::default();
    }
    if expanded.flags.wildcard || expanded.flags.complex {
        let glob = Glob {
            text: &text,
            widened: expanded.flags.complex,
            recursive: operand.recursive,
        };
        return resolve_glob(root, dir, &glob, budget);
    }
    resolve_path(root, dir, &dir.join(&text), operand, budget)
}

/// A directory that a program writes unknown names into. It is a question whenever the
/// directory can reach the project, because any protected file could appear there.
fn resolve_opaque(root: &Path, dir: &Path, uncertain: bool, operand: &Operand<'_>) -> Resolved {
    let names_path = |raw: &str| {
        expand_shell_word(dir, raw, false).is_some_and(|expanded| {
            let flags = &expanded.flags;
            !(flags.wildcard || flags.complex || expanded.text.is_empty())
                && (!uncertain || Path::new(&expanded.text).is_absolute())
                && exists_or_symlink(&dir.join(&expanded.text))
        })
    };
    if operand.unless_path.is_some_and(names_path) {
        return Resolved::default();
    }
    let Some(expanded) = expand_shell_word(dir, operand.raw, true) else {
        return Resolved::forced();
    };
    let flags = &expanded.flags;
    let relative = !Path::new(&expanded.text).is_absolute();
    if flags.unresolved
        || flags.wildcard
        || flags.complex
        || (uncertain && relative)
        || reaches_project(root, &dir.join(&expanded.text))
    {
        Resolved::forced()
    } else {
        Resolved::default()
    }
}

fn resolve_path(
    root: &Path,
    dir: &Path,
    path: &Path,
    operand: &Operand<'_>,
    budget: &Cell<usize>,
) -> Resolved {
    if let Some(target) = literal_path_kind(root, path) {
        return Resolved {
            targets: vec![target],
            ..Resolved::default()
        };
    }
    let is_dir = path.is_dir();
    if !operand.sources.is_empty() && (is_dir || operand.recursive) {
        return resolve_sources(root, dir, path, operand, budget);
    }
    if !is_dir {
        return Resolved::default();
    }
    if operand.recursive {
        return collect_dir_descendants(root, path, budget).map_or_else(
            Resolved::forced,
            |targets| Resolved {
                targets,
                ..Resolved::default()
            },
        );
    }
    Resolved::default()
}

/// Where a copy puts one source under `dest`, by the program's layout.
fn landings(operand: &Operand<'_>, text: &str, source: &Path, dest: &Path) -> Vec<PathBuf> {
    let dest_is_dir = dest.is_dir();
    let contents = text == "." || text.ends_with("/.");
    let slash = text.ends_with('/');
    let named = || Path::new(text).file_name().map(|name| dest.join(name));
    match operand.layout {
        Layout::Cp if contents || !dest_is_dir => vec![dest.to_path_buf()],
        // BSD `cp -R src/ dst` copies the contents, GNU copies by name, so both count.
        Layout::Cp => named()
            .into_iter()
            .chain((slash && operand.recursive).then(|| dest.to_path_buf()))
            .collect(),
        Layout::Rsync if slash || contents => vec![dest.to_path_buf()],
        Layout::Rsync if !source.is_dir() && !dest_is_dir && !operand.raw.ends_with('/') => {
            vec![dest.to_path_buf()]
        }
        Layout::Rsync => named().into_iter().collect(),
        Layout::Ditto if operand.sources.len() == 1 && (source.is_dir() || unlisted(source)) => {
            vec![dest.to_path_buf()]
        }
        Layout::Ditto if dest_is_dir => named().into_iter().collect(),
        Layout::Ditto => vec![dest.to_path_buf()],
    }
}

/// Files that copies into `dest` land on. A recursive copy carries the source's whole tree, so
/// each path it maps onto counts, whether or not it exists yet.
fn resolve_sources(
    root: &Path,
    dir: &Path,
    dest: &Path,
    operand: &Operand<'_>,
    budget: &Cell<usize>,
) -> Resolved {
    let mut resolved = Resolved::default();
    for source in &operand.sources {
        let expanded = expand_shell_word(dir, source, true)
            .filter(|expanded| !expanded.flags.unresolved && !expanded.flags.complex);
        let texts = match expanded {
            Some(expanded) if expanded.flags.wildcard => {
                // The pattern may match other files by the time the command runs.
                resolved.unknown = true;
                let fixed = expanded
                    .text
                    .find(['*', '?', '['])
                    .map_or(expanded.text.as_str(), |at| &expanded.text[..at]);
                let fixed = fixed.rfind('/').map_or(".", |at| &fixed[..at.max(1)]);
                if operand.recursive
                    && unlisted(&dir.join(fixed))
                    && holds_protected_tree(root, dest)
                {
                    resolved.forced = true;
                }
                let Some(paths) = glob_paths(None, dir, &expanded.text, budget) else {
                    resolved.forced = true;
                    continue;
                };
                paths
                    .into_iter()
                    .map(|path| path.to_string_lossy().into_owned())
                    .collect()
            }
            Some(expanded) => vec![expanded.text],
            None => {
                // A source rsync cannot name may carry any tree into the project. Other copies
                // keep the general question for a path the hook cannot work out.
                if operand.layout == Layout::Rsync
                    && operand.recursive
                    && walk_reaches_project(root, dest)
                {
                    resolved.forced = true;
                } else {
                    resolved.unknown = true;
                }
                continue;
            }
        };
        for text in texts {
            land_source(root, dir, dest, operand, &text, budget, &mut resolved);
        }
    }
    resolved
}

/// Whether the hook cannot list `path` now: it is missing or an unreadable directory.
fn unlisted(path: &Path) -> bool {
    fs::symlink_metadata(path).is_err() || (path.is_dir() && fs::read_dir(path).is_err())
}

fn land_source(
    root: &Path,
    dir: &Path,
    dest: &Path,
    operand: &Operand<'_>,
    text: &str,
    budget: &Cell<usize>,
    resolved: &mut Resolved,
) {
    let source = dir.join(text);
    let landings = landings(operand, text, &source, dest);
    if landings.is_empty() {
        resolved.unknown = true;
    }
    // An earlier statement can create the source, as `git clone` does, so a tree the hook
    // cannot list now may carry any protected file.
    let source_unlisted = unlisted(&source);
    for landing in landings {
        resolved.targets.extend(literal_path_kind(root, &landing));
        if operand.recursive && source_unlisted && holds_protected_tree(root, &landing) {
            resolved.forced = true;
        }
        if !operand.recursive || !source.is_dir() || !walk_reaches_project(root, &landing) {
            continue;
        }
        match map_source_tree(root, &source, &landing, budget) {
            Some(targets) => resolved.targets.extend(targets),
            None => resolved.forced = true,
        }
    }
}

/// The paths a copy of the tree at `source` creates under `landing`, or `None` once the walk
/// budget or depth runs out. Links are copied as links, so they are not followed.
fn map_source_tree(
    root: &Path,
    source: &Path,
    landing: &Path,
    budget: &Cell<usize>,
) -> Option<Vec<ClassifiedTarget>> {
    let mut out = Vec::new();
    let mut stack = vec![(source.to_path_buf(), landing.to_path_buf(), 0)];
    while let Some((from, to, depth)) = stack.pop() {
        let Ok(entries) = fs::read_dir(&from) else {
            continue;
        };
        for entry in entries.flatten() {
            if !spend_walk_entry(budget) {
                return None;
            }
            let mapped = to.join(entry.file_name());
            out.extend(literal_path_kind(root, &mapped));
            if entry.file_type().is_ok_and(|kind| kind.is_dir()) {
                if depth >= MAX_OPERAND_WALK_DEPTH {
                    return None;
                }
                stack.push((entry.path(), mapped, depth + 1));
            }
        }
    }
    Some(out)
}

fn resolve_literal(root: &Path, dir: &Path, name: &str, budget: &Cell<usize>) -> Resolved {
    if name.is_empty() || name.starts_with('-') {
        return Resolved::default();
    }
    if name.contains(['*', '?']) {
        let glob = Glob {
            text: name,
            widened: false,
            recursive: false,
        };
        return resolve_glob(root, dir, &glob, budget);
    }
    literal_path_kind(root, &dir.join(name)).map_or_else(Resolved::default, |target| Resolved {
        targets: vec![target],
        ..Resolved::default()
    })
}

enum Verdict {
    Deny(&'static str),
    Feature,
    Config,
}

/// An unmodelled command that names the config could rewrite it, and the unsure setting must
/// not be able to approve its own change.
fn mentions_config(command: &str) -> bool {
    command.to_lowercase().contains("bluffproof.toml")
}

const HOOK_EDIT: &str = "Keep the Bluffproof lifecycle hook installed.";
const WIRE_EDIT: &str = "Keep the shared OracleWire module intact.";

fn shell_verdict(
    root: &Path,
    op: ShellOp,
    target: &ClassifiedTarget,
    approved: bool,
) -> Option<Verdict> {
    match target.kind {
        Kind::Hook => Some(Verdict::Deny(HOOK_EDIT)),
        Kind::Wire => Some(Verdict::Deny(WIRE_EDIT)),
        Kind::Entrypoint => Some(Verdict::Deny(ENTRYPOINT_EDIT)),
        Kind::Lean if protected_lean(&target.path) => {
            if op == ShellOp::Remove && can_delete_orphan_lean(root, target) {
                None
            } else {
                Some(Verdict::Deny(GENERATED_EDIT))
            }
        }
        Kind::Feature if exists_or_symlink(&target.path) && !approved => Some(Verdict::Feature),
        Kind::Config => Some(Verdict::Config),
        _ => None,
    }
}

fn native_patches(payload: &Value) -> Vec<&str> {
    let input = tool_input(payload);
    let is_apply_patch = is_apply_patch_payload(payload);
    if let Some(patch) = input.as_str() {
        return if is_apply_patch || patch.trim_start().starts_with("*** Begin Patch") {
            vec![patch]
        } else {
            Vec::new()
        };
    }
    let keys: &[&str] = if is_apply_patch {
        &["command", "CommandLine", "input", "patch", "content"]
    } else if direct_target(input).is_some() {
        &["input", "patch"]
    } else {
        &["input", "patch", "content", "command", "CommandLine"]
    };
    let mut patches = Vec::new();
    for key in keys {
        if let Some(value) = input.get(*key).and_then(Value::as_str)
            && ((is_apply_patch && patches.is_empty())
                || value.trim_start().starts_with("*** Begin Patch"))
        {
            patches.push(value);
        }
    }
    patches
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum HeredocRole {
    SafePatch,
    UnsafePatch,
    DotSource,
    /// A program that reads the body as data, such as `cat`. `quoted` is a quoted delimiter.
    Data {
        quoted: bool,
    },
    /// A program the hook does not know, which may run the body. It is read as shell from an
    /// uncertain directory, so a write it names is a question rather than a denial.
    Foreign,
    /// An interpreter such as `python3` or `node`, which runs the body as a script or hands it to
    /// one. The body is never read as shell. An unquoted body still expands its substitutions in
    /// the local shell. `stdin_program` means the interpreter reads this body as its program on
    /// stdin, so it is read for literal writes like `python3 -c` code. Otherwise it raises a
    /// question at most. `moves_dir` means an option changes the directory the program runs in.
    Code {
        quoted: bool,
        stdin_program: bool,
        moves_dir: bool,
    },
    /// `ssh`, which runs the body on another host. The hook cannot model that side, so it gives
    /// the unsure answer, and an unquoted body still expands its substitutions locally.
    Remote {
        quoted: bool,
    },
    Other,
}

impl HeredocRole {
    /// Whether the delimiter is quoted, for a body that the local shell never runs.
    fn unrun_body(self) -> Option<bool> {
        match self {
            Self::Data { quoted } | Self::Code { quoted, .. } | Self::Remote { quoted } => {
                Some(quoted)
            }
            _ => None,
        }
    }
}

/// Programs that run their input, or a heredoc body, as shell. `ssh` is left out: it runs the
/// body on another host, which the hook does not model, so it gets `HeredocRole::Remote`.
const HEREDOC_RUNNERS: [&str; 23] = [
    "bash", "sh", "zsh", "dash", "ksh", "fish", "ash", "busybox", "eval", "xargs", "source", ".",
    "parallel", "su", "at", "batch", "script", "docker", "podman", "kubectl", "chroot", "nsenter",
    "unshare",
];

/// Non-shell programs that run a heredoc body, or their input, as code in another language.
const SCRIPT_RUNNERS: [&str; 3] = ["osascript", "expect", "tclsh"];

/// Programs that only read a heredoc body, so its text never runs as shell.
const DATA_PROGRAMS: [&str; 22] = [
    "cat", "tee", "grep", "egrep", "fgrep", "rg", "wc", "head", "tail", "sort", "uniq", "jq", "tr",
    "cut", "diff", "base64", "column", "less", "echo", "printf", "true", ":",
];

struct HeredocSpec {
    delim: String,
    strip_tabs: bool,
    role: HeredocRole,
    op_pos: usize,
    op_end: usize,
}

struct QueuedHeredoc {
    spec: HeredocSpec,
    body_start: Option<usize>,
}

struct HeredocSpan {
    op_pos: usize,
    op_end: usize,
    body_start: usize,
    body_end: usize,
    after_delim: Option<usize>,
    role: HeredocRole,
}

fn parse_heredoc_delimiter(line: &str, mut i: usize) -> Option<(String, usize, bool)> {
    while i < line.len() && matches!(line.as_bytes()[i], b' ' | b'\t') {
        i += 1;
    }
    let mut delim = String::new();
    let mut quote: Option<char> = None;
    let mut any_token = false;
    let mut delim_quoted = false;
    while let Some(ch) = line[i..].chars().next() {
        if let Some(q) = quote {
            if ch == q {
                quote = None;
            } else {
                delim.push(ch);
            }
            i += ch.len_utf8();
        } else if matches!(ch, '\'' | '"') {
            any_token = true;
            delim_quoted = true;
            quote = Some(ch);
            i += 1;
        } else if ch == '\\' && i + 1 < line.len() {
            any_token = true;
            delim_quoted = true;
            let escaped = line[i + 1..].chars().next()?;
            delim.push(escaped);
            i += 1 + escaped.len_utf8();
        } else if ch.is_ascii_whitespace() || matches!(ch, ';' | '|' | '&' | '>' | '<' | '(' | ')')
        {
            break;
        } else {
            any_token = true;
            delim.push(ch);
            i += ch.len_utf8();
        }
    }
    (any_token && quote.is_none() && !delim.is_empty()).then_some((delim, i, delim_quoted))
}

fn only_redirection_args(args: &[Word]) -> bool {
    let mut skip_target = false;
    for (idx, word) in args.iter().enumerate() {
        if std::mem::take(&mut skip_target) {
            if word.is_redirection() {
                return false;
            }
            continue;
        }
        if word.is_redirection() {
            skip_target = true;
            continue;
        }
        let is_fd = word.role == WordRole::Bare
            && !word.text.is_empty()
            && word.text.bytes().all(|b| b.is_ascii_digit())
            && args.get(idx + 1).is_some_and(Word::is_redirection);
        if !is_fd {
            return false;
        }
    }
    !skip_target
}

fn classify_heredoc_header(
    command: &str,
    st: &mut HeredocScanState,
    op_pos: usize,
    delim_end: usize,
    delim_quoted: bool,
    has_patch_override: bool,
) -> HeredocRole {
    // Only the first operator of a statement is classified, so this parse stays linear overall.
    // Later ones feed the same program, so they read data when the first one does.
    if op_pos < st.stmt_start {
        return HeredocRole::Other;
    }
    if !st.prior_ops.is_empty() {
        return match st.stmt_role {
            Some(HeredocRole::Data { .. }) => HeredocRole::Data {
                quoted: delim_quoted,
            },
            Some(HeredocRole::Foreign) => HeredocRole::Foreign,
            Some(HeredocRole::Code { moves_dir, .. }) => HeredocRole::Code {
                quoted: delim_quoted,
                stdin_program: st.stdin_heredoc == Some(st.prior_ops.len()),
                moves_dir,
            },
            Some(HeredocRole::Remote { .. }) => HeredocRole::Remote {
                quoted: delim_quoted,
            },
            _ => HeredocRole::Other,
        };
    }
    let role = classify_first_heredoc(
        command,
        st,
        op_pos..delim_end,
        delim_quoted,
        has_patch_override,
    );
    st.stmt_role = Some(role);
    role
}

fn classify_first_heredoc(
    command: &str,
    st: &mut HeredocScanState,
    op: Range<usize>,
    delim_quoted: bool,
    has_patch_override: bool,
) -> HeredocRole {
    let op_pos = op.start;
    let cleaned = command[st.stmt_start..op_pos]
        .replace("\\\r\n", " ")
        .replace("\\\n", " ");
    let (outer, inner) = innermost_subst(&cleaned).unwrap_or(("", &cleaned));
    if runs_its_input(outer) {
        return HeredocRole::Other;
    }
    let statements = shell_statements(inner);
    let [words] = statements.as_slice() else {
        return HeredocRole::Other;
    };
    let Some(prog_idx) = shell_program_word_index(words) else {
        return HeredocRole::Other;
    };
    let raw_prog = words[prog_idx].as_str();
    let bare_prog = raw_prog.rsplit('/').next().unwrap_or("");
    let args = &words[prog_idx + 1..];
    if is_patch_tool(bare_prog) {
        if !raw_prog.contains('/')
            && !has_patch_override
            && !st.stmt_subst
            && delim_quoted
            && only_redirection_args(args)
        {
            HeredocRole::SafePatch
        } else {
            HeredocRole::UnsafePatch
        }
    } else if matches!(raw_prog, "." | "source") {
        HeredocRole::DotSource
    } else if raw_prog.contains(['$', '`'])
        || HEREDOC_RUNNERS.contains(&bare_prog)
        || st.defined.contains(raw_prog)
        || st.defined.contains(bare_prog)
    {
        HeredocRole::Other
    } else if INTERPRETERS.contains(&bare_prog) || SCRIPT_RUNNERS.contains(&bare_prog) {
        // A pipe after an interpreter carries its output, not the body, so the body stays code
        // the hook cannot model.
        let line_end = st.cur_line_end(command, op_pos);
        let after = words_after_heredoc_op(&command[op.end..line_end]);
        let (args, fd) = strip_heredoc_fd(&cleaned, args);
        let run = interpreter_run(bare_prog, args, &after);
        st.stdin_heredoc = None;
        if run.stdin_program {
            let mut tracker = StdinTracker::default();
            tracker.apply(args);
            tracker.open_heredoc(fd);
            tracker.apply(&after);
            if let Some(StdinSource::Heredoc(at)) = tracker.stdin() {
                st.stdin_heredoc = Some(at);
            }
        }
        HeredocRole::Code {
            quoted: delim_quoted,
            stdin_program: st.stdin_heredoc == Some(0),
            moves_dir: run.moves_dir,
        }
    } else if bare_prog == "ssh" {
        // A pipe after ssh carries the remote side's output, which the hook cannot model either.
        HeredocRole::Remote {
            quoted: delim_quoted,
        }
    } else if st.line_feeds_program(command, op_pos) {
        HeredocRole::Other
    } else if bare_prog == "git" || DATA_PROGRAMS.contains(&bare_prog) {
        HeredocRole::Data {
            quoted: delim_quoted,
        }
    } else {
        HeredocRole::Foreign
    }
}

/// Splits the descriptor number written right before a statement's first heredoc operator, as
/// the `3` in `python3 - 3<<'EOF'`, off the words before it. Returns the other words and the
/// descriptor the heredoc opens.
fn strip_heredoc_fd<'w>(header: &str, args: &'w [Word]) -> (&'w [Word], u32) {
    match args.split_last() {
        Some((last, rest))
            if header.ends_with(|c: char| c.is_ascii_digit())
                && last.role == WordRole::Bare
                && last.raw == last.text
                && last.text.bytes().all(|b| b.is_ascii_digit()) =>
        {
            (rest, descriptor_number(&last.text))
        }
        _ => (args, 0),
    }
}

/// Input a statement's own redirections give a descriptor.
#[derive(Clone, Copy)]
enum StdinSource {
    /// The statement's heredoc at this position, counted from 0.
    Heredoc(usize),
    /// The here-string whose text is the word at this index.
    HereString(usize),
}

/// Follows a statement's redirections left to right, as the shell applies them, so the last one
/// onto a descriptor wins and `<&3` copies whatever descriptor 3 holds at that point.
#[derive(Default)]
struct StdinTracker {
    fds: Vec<(u32, StdinSource)>,
    heredocs: usize,
}

impl StdinTracker {
    fn source(&self, fd: u32) -> Option<StdinSource> {
        self.fds
            .iter()
            .find(|(open, _)| *open == fd)
            .map(|&(_, source)| source)
    }

    fn set(&mut self, fd: u32, source: Option<StdinSource>) {
        self.fds.retain(|(open, _)| *open != fd);
        self.fds.extend(source.map(|source| (fd, source)));
    }

    fn open_heredoc(&mut self, fd: u32) {
        self.set(fd, Some(StdinSource::Heredoc(self.heredocs)));
        self.heredocs += 1;
    }

    /// Applies the redirections among `words`. A file, a closed descriptor or one the
    /// statement does not open is input the hook does not track.
    fn apply(&mut self, words: &[Word]) {
        for (at, word) in words.iter().enumerate() {
            if !word.is_redirection() {
                continue;
            }
            let fd = word.redirect.fd;
            let target = words.get(at + 1).filter(|next| !next.is_redirection());
            if word.redirect.heredoc {
                self.open_heredoc(fd);
            } else if word.redirect.dup {
                let from = target
                    .map(Word::as_str)
                    .filter(|text| !text.is_empty() && text.bytes().all(|b| b.is_ascii_digit()))
                    .and_then(|text| self.source(descriptor_number(text)));
                self.set(fd, from);
            } else if word.as_str() == "<<<" {
                self.set(fd, target.map(|_| StdinSource::HereString(at + 1)));
            } else {
                self.set(fd, None);
            }
        }
    }

    fn stdin(&self) -> Option<StdinSource> {
        self.source(0)
    }
}

/// Names the command defines as functions or aliases, which may run a heredoc they are fed
/// whatever program they shadow. One pass, so the scan stays linear.
fn defined_names(command: &str) -> HashSet<String> {
    let bytes = command.as_bytes();
    let name_char = |b: u8| !b.is_ascii_whitespace() && !b";|&()<>\"'`$={}".contains(&b);
    let mut names = HashSet::new();
    for (at, _) in command.match_indices('(') {
        let after = command[at + 1..].trim_start_matches([' ', '\t']);
        if !after.starts_with(')') {
            continue;
        }
        let end = command[..at].trim_end_matches([' ', '\t']).len();
        let start = bytes[..end]
            .iter()
            .rposition(|&b| !name_char(b))
            .map_or(0, |pos| pos + 1);
        if start < end {
            names.insert(command[start..end].to_owned());
        }
    }
    for keyword in ["function ", "alias "] {
        for (at, _) in command.match_indices(keyword) {
            let rest = command[at + keyword.len()..].trim_start();
            let len = rest.bytes().take_while(|&b| name_char(b)).count();
            if len > 0 {
                names.insert(rest[..len].to_owned());
            }
        }
    }
    names
}

/// Splits a heredoc header at its innermost open `$(`, `<(`, `>(` or `(`, because the program
/// that reads the body is the one inside it, as in `git commit -m "$(cat <<'EOF'`.
fn innermost_subst(header: &str) -> Option<(&str, &str)> {
    let mut opens = Vec::new();
    for (i, b) in header.bytes().enumerate() {
        match b {
            b'(' => opens.push(i),
            b')' => {
                opens.pop();
            }
            _ => {}
        }
    }
    let open = *opens.last()?;
    let start = if open > 0 && matches!(header.as_bytes()[open - 1], b'$' | b'<' | b'>') {
        open - 1
    } else {
        open
    };
    Some((&header[..start], &header[open + 1..]))
}

/// Whether the statement around a substitution runs the substitution's output as code, as
/// `bash -c "$(cat <<EOF` and `eval "$(cat <<EOF` do.
fn runs_its_input(outer: &str) -> bool {
    let outer = outer.trim_end().trim_end_matches('"');
    shell_statements(outer)
        .iter()
        .any(|words| unmodelled_program(words))
}

fn consume_heredoc_queue(
    command: &str,
    mut pos: usize,
    queue: &mut std::collections::VecDeque<QueuedHeredoc>,
    spans: &mut Vec<HeredocSpan>,
) -> usize {
    for raw_line in command[pos..].split_inclusive('\n') {
        let line_start = pos;
        let line_end = line_start + raw_line.len();
        pos = line_end;
        let line = raw_line.trim_end_matches(['\r', '\n']);
        let Some(front) = queue.front_mut() else {
            return line_start;
        };
        let body_start = *front.body_start.get_or_insert(line_start);
        let candidate = if front.spec.strip_tabs {
            line.trim_start_matches('\t')
        } else {
            line
        };
        if candidate == front.spec.delim {
            let Some(closed) = queue.pop_front() else {
                break;
            };
            spans.push(HeredocSpan {
                op_pos: closed.spec.op_pos,
                op_end: closed.spec.op_end,
                body_start,
                body_end: line_start,
                after_delim: Some(line_end),
                role: closed.spec.role,
            });
            if queue.is_empty() {
                return line_end;
            }
        }
    }
    if let Some(open) = queue.front()
        && let Some(body_start) = open.body_start
    {
        spans.push(HeredocSpan {
            op_pos: open.spec.op_pos,
            op_end: open.spec.op_end,
            body_start,
            body_end: command.len(),
            after_delim: None,
            role: open.spec.role,
        });
    }
    queue.clear();
    command.len()
}

/// Positions of the `[` brackets on one line whose matching `]` is followed by `=` or `+=`.
/// One pass per line keeps the scan linear for inputs such as `a[a[a[...`.
fn array_assign_opens(bytes: &[u8], line: Range<usize>) -> Vec<usize> {
    let mut opens = Vec::new();
    let mut stack = Vec::new();
    let mut j = line.start;
    while j < line.end {
        match bytes[j] {
            b'\\' if j + 1 < line.end => {
                j += 2;
                continue;
            }
            b'[' => stack.push(j),
            b']' => {
                if let Some(open) = stack.pop()
                    && (bytes.get(j + 1) == Some(&b'=') || bytes[j + 1..].starts_with(b"+="))
                {
                    opens.push(open);
                }
            }
            _ => {}
        }
        j += 1;
    }
    opens.sort_unstable();
    opens
}

struct HeredocScanState {
    quote: Option<char>,
    ansi: bool,
    arith_parens: Vec<(usize, bool)>,
    arith_brackets: usize,
    param_braces: usize,
    subscripts: usize,
    paren_stack: Vec<bool>,
    closed_cmd_subst_at: Option<usize>,
    stmt_start: usize,
    stmt_subst: bool,
    stmt_word_has_assign: bool,
    line_end: usize,
    assign_line_end: Option<usize>,
    assign_opens: Vec<usize>,
    prior_ops: Vec<Range<usize>>,
    /// The role of the statement's first heredoc.
    stmt_role: Option<HeredocRole>,
    /// Which of the statement's heredocs, counted from 0, an interpreter reads as its program.
    stdin_heredoc: Option<usize>,
    line_start: usize,
    /// Whether the line starting at the given offset pipes or substitutes into another program.
    feeds_line: Option<(usize, bool)>,
    /// Functions and aliases the command defines.
    defined: HashSet<String>,
}

impl HeredocScanState {
    fn new() -> Self {
        Self {
            quote: None,
            ansi: false,
            arith_parens: Vec::new(),
            arith_brackets: 0,
            param_braces: 0,
            subscripts: 0,
            paren_stack: Vec::new(),
            closed_cmd_subst_at: None,
            stmt_start: 0,
            stmt_subst: false,
            stmt_word_has_assign: false,
            line_end: 0,
            assign_line_end: None,
            assign_opens: Vec::new(),
            prior_ops: Vec::new(),
            stmt_role: None,
            stdin_heredoc: None,
            line_start: 0,
            feeds_line: None,
            defined: HashSet::new(),
        }
    }

    fn has_array_assign_close(&mut self, command: &str, open_bracket: usize) -> bool {
        let line_end = self.cur_line_end(command, open_bracket);
        if self.assign_line_end != Some(line_end) {
            let line_start = command[..open_bracket].rfind('\n').map_or(0, |n| n + 1);
            self.assign_opens = array_assign_opens(command.as_bytes(), line_start..line_end);
            self.assign_line_end = Some(line_end);
        }
        self.assign_opens.binary_search(&open_bracket).is_ok()
    }

    /// Whether the heredoc's line hands data on to another program through a pipe or a process
    /// substitution, which may run the body.
    fn line_feeds_program(&mut self, command: &str, op_pos: usize) -> bool {
        if let Some((start, answer)) = self.feeds_line
            && start == self.line_start
        {
            return answer;
        }
        let end = self.cur_line_end(command, op_pos);
        let line = &command[self.line_start..end];
        let answer = line.contains('|') || line.contains("<(") || line.contains(">(");
        self.feeds_line = Some((self.line_start, answer));
        answer
    }

    fn cur_line_end(&mut self, command: &str, i: usize) -> usize {
        if self.line_end <= i {
            self.line_end = command[i..].find('\n').map_or(command.len(), |n| i + n);
        }
        self.line_end
    }

    fn reset_stmt(&mut self, pos: usize) {
        self.stmt_start = pos;
        self.stmt_subst = false;
        self.stmt_word_has_assign = true;
        self.prior_ops.clear();
        self.stmt_role = None;
        self.stdin_heredoc = None;
        if self.param_braces == 0 {
            self.subscripts = 0;
        }
    }

    fn advance_step(bytes: &[u8], i: &mut usize) {
        *i += if bytes[*i..].starts_with(b"<<") { 2 } else { 1 };
    }

    fn try_enter_paren_arith(&mut self, bytes: &[u8], i: &mut usize) -> bool {
        if bytes[*i..].starts_with(b"$((") || bytes[*i..].starts_with(b"((") {
            self.stmt_subst = true;
            let expansion = bytes[*i] == b'$';
            self.arith_parens.push((0, expansion));
            *i += if expansion { 3 } else { 2 };
            return true;
        }
        false
    }

    // A `#` right after an expansion such as `$((1))`, `$[1]` or `<(cmd)` continues the word,
    // so it does not start a comment. Only a `((...))` command ends the word.
    fn step_arith(&mut self, bytes: &[u8], i: &mut usize) -> bool {
        if let Some((top, expansion)) = self.arith_parens.last_mut() {
            if bytes[*i] == b'(' {
                *top += 1;
            } else if bytes[*i] == b')' {
                if *top > 0 {
                    *top -= 1;
                } else if bytes[*i..].starts_with(b"))") {
                    if *expansion {
                        self.closed_cmd_subst_at = Some(*i + 1);
                    }
                    self.arith_parens.pop();
                    *i += 2;
                    return true;
                }
            }
            Self::advance_step(bytes, i);
            return true;
        }
        if self.arith_brackets > 0 {
            if self.try_enter_paren_arith(bytes, i) {
                return true;
            }
            if bytes[*i] == b'[' {
                self.arith_brackets += 1;
            } else if bytes[*i] == b']' {
                self.arith_brackets -= 1;
                if self.arith_brackets == 0 {
                    self.closed_cmd_subst_at = Some(*i);
                }
            }
            Self::advance_step(bytes, i);
            return true;
        }
        false
    }

    fn try_enter_arith(&mut self, bytes: &[u8], i: &mut usize) -> bool {
        if self.try_enter_paren_arith(bytes, i) {
            return true;
        }
        if bytes[*i..].starts_with(b"$[") {
            self.stmt_subst = true;
            self.arith_brackets += 1;
            *i += 2;
            return true;
        }
        false
    }

    fn step_param_or_subscript(&mut self, command: &str, i: &mut usize) -> bool {
        let bytes = command.as_bytes();
        if bytes[*i..].starts_with(b"${") {
            self.stmt_subst = true;
            self.param_braces += 1;
            *i += 2;
            return true;
        }
        if self.param_braces > 0 {
            match bytes[*i] {
                b'{' => self.param_braces += 1,
                b'}' => self.param_braces -= 1,
                b'[' => self.subscripts += 1,
                b']' => self.subscripts = self.subscripts.saturating_sub(1),
                _ => {}
            }
            Self::advance_step(bytes, i);
            return true;
        }
        if self.subscripts > 0 {
            match bytes[*i] {
                b'[' => self.subscripts += 1,
                b']' => self.subscripts -= 1,
                _ => {}
            }
            Self::advance_step(bytes, i);
            return true;
        }
        if bytes[*i] == b'['
            && self.stmt_word_has_assign
            && *i > 0
            && (bytes[*i - 1].is_ascii_alphanumeric()
                || matches!(bytes[*i - 1], b'_' | b']' | b'}'))
            && self.has_array_assign_close(command, *i)
        {
            self.subscripts = 1;
            *i += 1;
            return true;
        }
        false
    }

    fn step_paren_or_sep(&mut self, bytes: &[u8], i: &mut usize) -> bool {
        let ch = bytes[*i];
        if bytes[*i..].starts_with(b"$(") {
            self.stmt_subst = true;
            self.paren_stack.push(true);
            *i += 2;
            return true;
        }
        if ch == b'(' {
            self.stmt_subst = true;
            let process_subst = *i > 0 && matches!(bytes[*i - 1], b'<' | b'>');
            self.paren_stack.push(process_subst);
            *i += 1;
            return true;
        }
        if ch == b')' {
            self.stmt_subst = true;
            if self.paren_stack.pop() == Some(true) {
                self.closed_cmd_subst_at = Some(*i);
            }
            *i += 1;
            return true;
        }
        let is_fd_amp = ch == b'&' && *i > 0 && matches!(bytes[*i - 1], b'>' | b'<');
        if matches!(ch, b';' | b'|') || (ch == b'&' && !is_fd_amp) {
            *i += if ch != b';' && bytes.get(*i + 1) == Some(&ch) {
                2
            } else {
                1
            };
            self.reset_stmt(*i);
            return true;
        }
        false
    }
}

fn try_queue_heredoc(
    command: &str,
    i: usize,
    has_patch_override: bool,
    st: &mut HeredocScanState,
    queue: &mut std::collections::VecDeque<QueuedHeredoc>,
) -> Option<usize> {
    let bytes = command.as_bytes();
    if bytes.get(i + 2) == Some(&b'<') {
        let mut end = i + 3;
        while bytes.get(end) == Some(&b'<') {
            end += 1;
        }
        return Some(end);
    }
    let strip_tabs = bytes.get(i + 2) == Some(&b'-');
    let line_end = st.cur_line_end(command, i);
    let after_op = i + if strip_tabs { 3 } else { 2 };
    let (delim, end, delim_quoted) = parse_heredoc_delimiter(&command[..line_end], after_op)?;
    let role = classify_heredoc_header(command, st, i, end, delim_quoted, has_patch_override);
    st.prior_ops.push(i..end);
    queue.push_back(QueuedHeredoc {
        spec: HeredocSpec {
            delim,
            strip_tabs,
            role,
            op_pos: i,
            op_end: end,
        },
        body_start: None,
    });
    Some(end)
}

fn find_heredocs(command: &str, has_patch_override: bool) -> Vec<HeredocSpan> {
    let bytes = command.as_bytes();
    let mut spans = Vec::new();
    let mut queue = std::collections::VecDeque::new();
    let mut i = 0;
    let mut st = HeredocScanState::new();
    st.stmt_word_has_assign = true;
    if command.contains("<<") {
        st.defined = defined_names(command);
    }
    while i < bytes.len() {
        let ch = bytes[i];
        if (st.quote != Some('\'') || st.ansi) && ch == b'\\' {
            if bytes[i..].starts_with(b"\\\r\n") || bytes[i..].starts_with(b"\\\n") {
                i += if bytes[i + 1] == b'\r' { 3 } else { 2 };
                continue;
            }
            if let Some(esc) = command[i + 1..].chars().next() {
                i += 1 + esc.len_utf8();
                continue;
            }
        }
        if let Some(q) = st.quote {
            if ch as char == q {
                st.quote = None;
                st.ansi = false;
            }
            i += 1;
            continue;
        }
        if matches!(ch, b'\'' | b'"') {
            st.quote = Some(ch as char);
            st.ansi = ch == b'\'' && opens_ansi_quote(bytes, i);
            i += 1;
            continue;
        }
        if st.step_arith(bytes, &mut i) || st.try_enter_arith(bytes, &mut i) {
            continue;
        }
        if ch == b'\n' {
            i += 1;
            if !queue.is_empty() {
                i = consume_heredoc_queue(command, i, &mut queue, &mut spans);
            }
            st.line_start = i;
            st.reset_stmt(i);
            continue;
        }
        if st.step_param_or_subscript(command, &mut i) {
            continue;
        }
        if ch == b'#'
            && (i == 0
                || bytes[i - 1].is_ascii_whitespace()
                || matches!(bytes[i - 1], b';' | b'|' | b'&' | b'(')
                || (bytes[i - 1] == b')' && st.closed_cmd_subst_at != Some(i - 1)))
        {
            i = st.cur_line_end(command, i);
            continue;
        }
        if st.step_paren_or_sep(bytes, &mut i) {
            continue;
        }
        if matches!(ch, b' ' | b'\t') {
            st.stmt_word_has_assign = i == st.stmt_start;
        }
        if matches!(ch, b'$' | b'`' | b'{' | b'}') {
            st.stmt_subst = true;
        }
        if bytes[i..].starts_with(b"<<")
            && let Some(next) =
                try_queue_heredoc(command, i, has_patch_override, &mut st, &mut queue)
        {
            i = next;
            continue;
        }
        i += command[i..].chars().next().map_or(1, char::len_utf8);
    }
    spans
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PatchOperation {
    Update,
    Add,
    Delete,
    Move,
}

struct PatchEdit<'a> {
    operation: PatchOperation,
    name: &'a str,
    lines: Vec<&'a str>,
}

fn patch_header(line: &str) -> Option<(PatchOperation, &str)> {
    let trimmed = line.trim_start();
    [
        ("*** Update File: ", PatchOperation::Update),
        ("*** Add File: ", PatchOperation::Add),
        ("*** Delete File: ", PatchOperation::Delete),
        ("*** Move to: ", PatchOperation::Move),
    ]
    .into_iter()
    .find_map(|(prefix, operation)| {
        trimmed
            .strip_prefix(prefix)
            .map(|name| (operation, name.trim()))
    })
}

fn is_end_patch_line(line: &str, in_update_section: bool, in_update_hunk: bool) -> bool {
    if (in_update_section || in_update_hunk) && line.starts_with([' ', '+', '-']) {
        return false;
    }
    line.trim() == "*** End Patch"
}

fn patch_edits(patch: &str) -> Vec<PatchEdit<'_>> {
    let mut edits: Vec<PatchEdit<'_>> = Vec::new();
    let mut in_patch = false;
    let mut in_update_section = false;
    let mut in_update_hunk = false;
    let mut active_update: Option<usize> = None;
    for raw_line in patch.lines() {
        let line = raw_line.trim_end_matches('\r');
        let trimmed = line.trim();
        if !in_patch {
            if trimmed == "*** Begin Patch" {
                in_patch = true;
            } else if let Some((operation, name)) = patch_header(line) {
                in_patch = true;
                in_update_section = operation == PatchOperation::Update;
                active_update = in_update_section.then_some(edits.len());
                edits.push(PatchEdit {
                    operation,
                    name,
                    lines: Vec::new(),
                });
            }
            continue;
        }
        if is_end_patch_line(line, in_update_section, in_update_hunk) {
            in_patch = false;
            in_update_section = false;
            in_update_hunk = false;
            active_update = None;
            continue;
        }
        if in_update_hunk {
            if line.is_empty() {
                if let Some(idx) = active_update {
                    edits[idx].lines.push(" ");
                }
                continue;
            }
            if line.starts_with([' ', '+', '-']) || trimmed == "@@" || trimmed.starts_with("@@ ") {
                if let Some(idx) = active_update {
                    edits[idx].lines.push(line);
                }
                continue;
            }
            if trimmed == "*** End of File" {
                if let Some(idx) = active_update {
                    edits[idx].lines.push(line);
                }
                in_update_hunk = false;
                continue;
            }
            in_update_hunk = false;
        }
        let allow_header = !(in_update_section && line.starts_with([' ', '+', '-']));
        if allow_header && let Some((operation, name)) = patch_header(line) {
            match operation {
                PatchOperation::Update => {
                    in_update_section = true;
                    in_update_hunk = false;
                    active_update = Some(edits.len());
                }
                PatchOperation::Move => {}
                PatchOperation::Add | PatchOperation::Delete => {
                    in_update_section = false;
                    in_update_hunk = false;
                    active_update = None;
                }
            }
            edits.push(PatchEdit {
                operation,
                name,
                lines: Vec::new(),
            });
        } else if in_update_section && let Some(idx) = active_update {
            if trimmed == "@@" || trimmed.starts_with("@@ ") {
                in_update_hunk = true;
            }
            edits[idx].lines.push(line);
        } else if let Some(edit) = edits.last_mut() {
            edit.lines.push(line);
        }
    }
    edits
}

fn patch_decision(
    root: &Path,
    cwd: &Path,
    agent: Agent,
    patch: &str,
    approved: bool,
) -> Option<HookAction> {
    let edits = patch_edits(patch);
    let mut updated = std::collections::BTreeSet::new();
    for (index, edit) in edits.iter().enumerate() {
        let Some(target) = direct_path_kind(root, cwd, edit.name) else {
            continue;
        };
        if target.kind == Kind::Lean && protected_lean(&target.path) {
            let moves = edits
                .get(index + 1)
                .is_some_and(|next| next.operation == PatchOperation::Move);
            if edit.operation == PatchOperation::Delete
                && !moves
                && can_delete_orphan_lean(root, &target)
            {
                continue;
            }
            if edit.lines.is_empty()
                || edit.operation != PatchOperation::Update
                || moves
                || !updated.insert(target.path.clone())
                || !fs::read_to_string(&target.path).is_ok_and(|source| {
                    preserves_generated(&source, simulate_patch(&source, &edit.lines).as_deref())
                })
            {
                return Some(decision(agent, "deny", GENERATED_EDIT));
            }
        } else {
            let op = match edit.operation {
                PatchOperation::Delete => ShellOp::Remove,
                PatchOperation::Update | PatchOperation::Add | PatchOperation::Move => {
                    ShellOp::Write
                }
            };
            match shell_verdict(root, op, &target, approved) {
                Some(Verdict::Deny(reason)) => return Some(decision(agent, "deny", reason)),
                Some(Verdict::Feature) => return Some(feature_edit_decision(agent)),
                Some(Verdict::Config) => return Some(config_edit_decision(agent)),
                None => {}
            }
        }
    }
    None
}

fn simulate_patch(source: &str, patch: &[&str]) -> Option<String> {
    let original: Vec<_> = source.lines().collect();
    let mut output = Vec::new();
    let mut offset = 0;
    let mut patch = patch.iter().copied().peekable();
    while let Some(line) = patch.peek().copied() {
        if let Some(anchor) = line.strip_prefix("@@ ") {
            let found = original[offset..].iter().position(|line| *line == anchor)?;
            output.extend_from_slice(&original[offset..=offset + found]);
            offset += found + 1;
            patch.next();
        } else if line == "@@" {
            patch.next();
        }
        let mut removed = Vec::new();
        let mut added = Vec::new();
        while let Some(line) = patch.peek() {
            match line.as_bytes().first() {
                Some(b' ') => {
                    removed.push(&line[1..]);
                    added.push(&line[1..]);
                }
                Some(b'-') => removed.push(&line[1..]),
                Some(b'+') => added.push(&line[1..]),
                _ => break,
            }
            patch.next();
        }
        if removed.is_empty() && added.is_empty() {
            return None;
        }
        let at_eof = patch.next_if_eq(&"*** End of File").is_some();
        let position = if at_eof {
            let start = original.len().checked_sub(removed.len())?;
            (start >= offset && original[start..] == removed).then_some(start)?
        } else if removed.is_empty() {
            original.len()
        } else {
            offset
                + original[offset..]
                    .windows(removed.len())
                    .position(|lines| lines == removed)?
        };
        output.extend_from_slice(&original[offset..position]);
        output.extend(added);
        offset = position + removed.len();
    }
    output.extend_from_slice(&original[offset..]);
    let mut result = output.join("\n");
    result.push('\n');
    Some(result)
}

fn script_paths(script: &str) -> impl Iterator<Item = &str> {
    script.split(|ch: char| ch.is_whitespace() || "'\"(),[]{:".contains(ch))
}

fn inline_script_writes(script: &str) -> bool {
    [
        ".write_text(",
        ".write_bytes(",
        ".unlink(",
        ".rename(",
        ".replace(",
        ".writeFile",
        ".appendFile",
        ".unlinkSync",
        ".renameSync",
        ".rmSync",
        "shutil.copy",
        "shutil.move",
        "rmtree(",
        "os.remove",
        "os.unlink",
        "truncate(",
        ".write(",
        "File.write",
        "File.delete",
        "FileUtils.",
        "fs.rm",
        "fs.write",
        "\">",
        "'>",
        ", 'w",
        ", \"w",
        ",'w",
        ",\"w",
        ", 'a",
        ", \"a",
        ",'a",
        ",\"a",
    ]
    .iter()
    .any(|pattern| script.contains(pattern))
}

/// Glob match supporting `*` and `?`, with single-star backtracking so the cost stays linear in
/// practice.
fn wildcard_matches(pattern: &str, text: &str) -> bool {
    let pattern: Vec<char> = pattern.chars().collect();
    let text: Vec<char> = text.chars().collect();
    let (mut p, mut t) = (0, 0);
    let mut star: Option<(usize, usize)> = None;
    while t < text.len() {
        if p < pattern.len() && (pattern[p] == '?' || pattern[p] == text[t]) {
            p += 1;
            t += 1;
        } else if p < pattern.len() && pattern[p] == '*' {
            star = Some((p, t));
            p += 1;
        } else if let Some((star_p, star_t)) = star {
            p = star_p + 1;
            t = star_t + 1;
            star = Some((star_p, star_t + 1));
        } else {
            return false;
        }
    }
    pattern[p..].iter().all(|&c| c == '*')
}

/// Widens bracket and brace expansions to `?` and `*`, so the match is a superset of the shell's.
fn widen_glob(pattern: &str) -> String {
    let mut out = String::with_capacity(pattern.len());
    let mut chars = pattern.chars();
    while let Some(ch) = chars.next() {
        match ch {
            '[' => {
                chars.by_ref().find(|&c| c == ']');
                out.push('?');
            }
            '{' => {
                chars.by_ref().find(|&c| c == '}');
                out.push('*');
            }
            _ => out.push(ch),
        }
    }
    out
}

const MAX_OPERAND_WALK_DEPTH: usize = 8;
const MAX_OPERAND_WALK_ENTRIES: usize = 20_000;

/// Takes one directory entry from the command's walk budget, or reports it spent.
fn spend_walk_entry(budget: &Cell<usize>) -> bool {
    let left = budget.get();
    budget.set(left.saturating_sub(1));
    left > 0
}

/// Whether a walk of `dir` can meet a protected file: it lies inside the project, or holds it.
/// Directories such as `node_modules` and build outputs never hold one.
fn walk_reaches_project(root: &Path, dir: &Path) -> bool {
    !skip_operand_walk(dir) && reaches_project(root, dir)
}

/// Whether `dir` lies in a tree that holds protected files, or holds the project itself.
fn holds_protected_tree(root: &Path, dir: &Path) -> bool {
    let canonical = |path: &Path| {
        let lexical = lexical_path(path);
        canonical_target(&lexical).unwrap_or(lexical)
    };
    let (root, dir) = (canonical(root), canonical(dir));
    root.starts_with(&dir) || inside_protected_tree(&root, &dir)
}

/// Whether `dir` lies inside the project or holds it.
fn reaches_project(root: &Path, dir: &Path) -> bool {
    // A path that does not exist yet is placed by its nearest existing ancestor.
    let canonical = |path: &Path| {
        let lexical = lexical_path(path);
        canonical_target(&lexical).unwrap_or(lexical)
    };
    let (root, dir) = (canonical(root), canonical(dir));
    dir.starts_with(&root) || root.starts_with(&dir)
}

/// Paths matching a glob that may have wildcards in any component, or `None` once the walk
/// budget runs out. Directories that cannot hold a project file are not listed.
fn glob_paths(
    root: Option<&Path>,
    dir: &Path,
    pattern: &str,
    budget: &Cell<usize>,
) -> Option<Vec<PathBuf>> {
    let base = if pattern.starts_with('/') {
        PathBuf::from("/")
    } else {
        dir.to_path_buf()
    };
    let mut current = vec![base];
    for component in pattern.split('/') {
        if component.is_empty() {
            continue;
        }
        if !component.contains(['*', '?']) {
            for path in &mut current {
                path.push(component);
            }
            continue;
        }
        let mut next = Vec::new();
        for parent in &current {
            if root.is_some_and(|root| !walk_reaches_project(root, parent)) {
                continue;
            }
            let Ok(entries) = fs::read_dir(parent) else {
                continue;
            };
            for entry in entries.flatten() {
                if !spend_walk_entry(budget) {
                    return None;
                }
                if entry
                    .file_name()
                    .to_str()
                    .is_some_and(|name| wildcard_matches(component, name))
                {
                    next.push(entry.path());
                }
            }
        }
        current = next;
    }
    Some(current)
}

struct Glob<'t> {
    text: &'t str,
    /// The pattern had brackets or braces, which match as `?` and `*`.
    widened: bool,
    recursive: bool,
}

fn resolve_glob(root: &Path, dir: &Path, glob: &Glob<'_>, budget: &Cell<usize>) -> Resolved {
    let pattern = if glob.widened {
        widen_glob(glob.text)
    } else {
        glob.text.to_owned()
    };
    let Some(paths) = glob_paths(Some(root), dir, &pattern, budget) else {
        return Resolved::forced();
    };
    let mut resolved = Resolved {
        approximate: glob.widened,
        ..Resolved::default()
    };
    for path in paths {
        if glob.recursive && path.is_dir() {
            match collect_dir_descendants(root, &path, budget) {
                Some(targets) => resolved.targets.extend(targets),
                None => resolved.forced = true,
            }
        } else {
            resolved.targets.extend(literal_path_kind(root, &path));
        }
    }
    resolved
}

fn skip_operand_walk(dir: &Path) -> bool {
    let name = |path: Option<&Path>| {
        path.and_then(Path::file_name)
            .and_then(|name| name.to_str())
            .unwrap_or("")
            .to_owned()
    };
    let own = name(Some(dir));
    let parent = name(dir.parent());
    let grandparent = name(dir.parent().and_then(Path::parent));
    matches!(own.as_str(), ".git" | "node_modules")
        || (parent == ".lake" && matches!(own.as_str(), "build" | "packages"))
        || (grandparent == "target" && matches!(parent.as_str(), "debug" | "release"))
}

/// Protected files under a directory operand such as `rm -rf formal/Specs`, or `None` once the
/// walk budget runs out. Directory symlinks are not followed. Outside the project only the
/// project itself can hold a protected file, so an ancestor such as `..` walks just the project.
fn collect_dir_descendants(
    root: &Path,
    dir: &Path,
    budget: &Cell<usize>,
) -> Option<Vec<ClassifiedTarget>> {
    let mut out = Vec::new();
    if !walk_reaches_project(root, dir) {
        return Some(out);
    }
    let in_project = fs::canonicalize(dir)
        .ok()
        .zip(fs::canonicalize(root).ok())
        .is_none_or(|(dir, root)| dir.starts_with(root));
    let start = if in_project { dir } else { root };
    let mut stack = vec![(start.to_path_buf(), 0)];
    while let Some((current, depth)) = stack.pop() {
        let Ok(entries) = fs::read_dir(&current) else {
            continue;
        };
        for entry in entries.flatten() {
            if !spend_walk_entry(budget) {
                return None;
            }
            let path = entry.path();
            if entry.file_type().is_ok_and(|kind| kind.is_dir()) {
                if depth < MAX_OPERAND_WALK_DEPTH && !skip_operand_walk(&path) {
                    stack.push((path, depth + 1));
                }
            } else if let Some(target) = literal_path_kind(root, &path) {
                out.push(target);
            }
        }
    }
    Some(out)
}

fn post_tool(
    root: &Path,
    cwd: &Path,
    agent: Agent,
    payload: &Value,
    guard: Option<Guard<'_>>,
) -> Value {
    let report = guard.and_then(|mut guard| {
        guard.settle_call();
        // Antigravity takes no context here, so its Stop hook reports the change.
        let report = (agent != Agent::Antigravity)
            .then(|| guard.after_tool())
            .flatten();
        guard.save();
        report
    });
    if agent == Agent::Antigravity {
        return json!({});
    }
    let context: Vec<_> = report
        .iter()
        .map(|report| report.agent.as_str())
        .chain(next_step(&changed_kinds(root, cwd, payload)))
        .collect();
    if context.is_empty() {
        return json!({});
    }
    let mut response = json!({"hookSpecificOutput": {
        "hookEventName": "PostToolUse",
        "additionalContext": context.join("\n\n")
    }});
    if let Some(report) = report {
        response["systemMessage"] = json!(report.user);
    }
    response
}

/// The kinds of protected files the finished tool call named as something it writes.
fn changed_kinds(root: &Path, cwd: &Path, payload: &Value) -> Vec<Kind> {
    let input = tool_input(payload);
    let mut kinds: Vec<_> = direct_target(input)
        .and_then(|name| direct_path_kind(root, cwd, name))
        .map(|target| target.kind)
        .into_iter()
        .collect();
    let native = native_patches(payload);
    let has_native_patch = !native.is_empty();
    for patch in native {
        extend_patch_kinds(&mut kinds, root, cwd, patch);
    }
    let Some(analyzed) = command(input).map(|cmd| analyze_shell(root, cwd, cmd)) else {
        return kinds;
    };
    if !has_native_patch {
        for patch in &analyzed.patches {
            extend_patch_kinds(&mut kinds, root, &patch.dir, &patch.text);
        }
    }
    if !has_native_patch || !is_apply_patch_payload(payload) {
        extend_shell_kinds(&mut kinds, root, &analyzed);
    }
    kinds
}

fn extend_shell_kinds(kinds: &mut Vec<Kind>, root: &Path, analyzed: &ShellAnalysis<'_>) {
    let written = analyzed
        .body_targets
        .iter()
        .chain(&analyzed.stdin_code_targets);
    kinds.extend(written.map(|target| target.kind));
    for stmt in &analyzed.statements {
        for operand in shell_operands(&stmt.words) {
            let resolved = resolve_operand(
                root,
                &stmt.dir,
                stmt.uncertain,
                &operand,
                &analyzed.walk_budget,
            );
            kinds.extend(resolved.targets.iter().map(|target| target.kind));
        }
    }
}

fn next_step(kinds: &[Kind]) -> Option<&'static str> {
    if kinds.contains(&Kind::Entrypoint) {
        Some(ENTRYPOINT_EDIT)
    } else if kinds.contains(&Kind::Feature) {
        Some(
            "Updated feature spec. Run 'bluffproof compile' to sync formal/Specs/ before proving or verifying.",
        )
    } else if kinds.contains(&Kind::Lean) || kinds.contains(&Kind::Wire) {
        Some(
            "Updated Lean spec. Run 'bluffproof verify --proof-only' to verify the proofs. While you work on one spec, add '--spec <Name>' to check it alone.",
        )
    } else {
        None
    }
}

fn stop(root: &Path, agent: Agent, payload: &Value) -> i32 {
    let continuing = payload["stop_hook_active"].as_bool() == Some(true)
        || (agent == Agent::Antigravity
            && (payload["continuationActive"].as_bool() == Some(true)
                || payload["terminationReason"]
                    .as_str()
                    .is_some_and(|reason| reason != "NO_TOOL_CALL")));
    let changed = protected_changes(root, agent, payload, continuing);
    let unverified = (!continuing)
        .then(|| verify_reason(root, payload))
        .flatten();
    let user = changed.as_ref().map(|(report, _)| report.user.clone());
    let reasons: Vec<_> = changed
        .filter(|(_, block)| *block)
        .map(|(report, _)| report.agent)
        .into_iter()
        .chain(unverified)
        .collect();
    if reasons.is_empty() {
        let mut response = allow_output(agent, Some(Event::Stop));
        if agent != Agent::Antigravity
            && let Some(user) = user
        {
            response["systemMessage"] = json!(user);
        }
        println!("{response}");
        return 0;
    }
    let reason = reasons.join("\n\n");
    match agent {
        Agent::Claude => {
            let mut response = json!({"decision": "block", "reason": reason});
            if let Some(user) = user {
                response["systemMessage"] = json!(user);
            }
            println!("{response}");
        }
        Agent::Antigravity => println!("{}", json!({"decision": "continue", "reason": reason})),
        Agent::Codex => {
            eprintln!("{reason}");
            return 2;
        }
    }
    0
}

/// What the guard has to raise before the agent stops, and whether that sends the agent back.
fn protected_changes(
    root: &Path,
    agent: Agent,
    payload: &Value,
    continuing: bool,
) -> Option<(guard::Report, bool)> {
    // Antigravity also reports a canceled run this way. Its next stop raises the change.
    if continuing && agent == Agent::Antigravity {
        return None;
    }
    let key = session_key(payload);
    let known = matches!(session_baseline(root, key), Ok(Some(_)));
    let mut guard = Guard::open(root, payload, key, spec_edits_approved(), true)?;
    guard.settle();
    let found = guard.before_stop(continuing, known);
    // Without a saved record the same change would send a continuing agent back forever.
    let saved = guard.save();
    found.map(|(report, block)| (report, block && (saved || !continuing)))
}

/// Why the agent has to verify before it stops, or `None` when the current files are verified or
/// unchanged.
fn verify_reason(root: &Path, payload: &Value) -> Option<String> {
    let require_suites = parity_suites_exist(root);
    if stamp_matches(root, require_suites) {
        return None;
    }
    let flag = if require_suites {
        "--require-suites"
    } else {
        "--proof-only"
    };
    let reason = format!("Run `bluffproof verify {flag}` before stopping.");
    let current = match fingerprint(root) {
        Ok(current) => current,
        Err(err) => {
            return Some(format!(
                "{reason} Then tell the user that this hook cannot check whether the files are verified: {err}"
            ));
        }
    };
    let hooks_installed = root.join(super::WRAPPER_PATH).exists();
    let unchanged = match session_baseline(root, session_key(payload)) {
        Ok(Some(expected)) => current == expected,
        Ok(None) => !hooks_installed,
        Err(_) => false,
    };
    (!unchanged || !is_as_committed(root)).then_some(reason)
}

/// Whether the inputs are the files of the current commit, byte for byte. `git status` would run
/// the programs the repository's own configuration names, so this compares the files itself. When
/// anything cannot be compared, the answer is no.
fn is_as_committed(root: &Path) -> bool {
    let compared = Repository::find(root).and_then(|(repository, prefix)| {
        let head = repository.commit("HEAD", "HEAD")?;
        let is_input = |path: &[u8]| {
            within(path, &prefix) && {
                let start = if prefix.is_empty() {
                    0
                } else {
                    prefix.len() + 1
                };
                let relative = path.get(start..).unwrap_or_default();
                !ignored_path(Path::new(OsStr::from_bytes(relative)))
            }
        };
        holds_commit(&repository, &head, &is_input, 0)
    });
    compared.unwrap_or(false)
}

/// Whether the files `is_input` accepts are those of `commit`, with nothing new beside them.
fn holds_commit(
    repository: &Repository,
    commit: &str,
    is_input: &dyn Fn(&[u8]) -> bool,
    depth: usize,
) -> Result<bool, String> {
    const MAX_SUBMODULES: usize = 8;
    let tree = repository.tree_files(commit)?;
    for (path, entry) in tree.iter().filter(|(path, _)| is_input(path)) {
        let same = if entry.kind == TreeKind::Submodule {
            let top = repository.top.join(OsStr::from_bytes(path));
            let below = |inner: &[u8]| is_input(&join(path, inner));
            depth < MAX_SUBMODULES
                && if top.join(".git").symlink_metadata().is_ok() {
                    holds_commit(&Repository { top }, &entry.oid, &below, depth + 1)?
                } else {
                    // Not checked out, which leaves an empty directory.
                    fs::read_dir(&top).is_ok_and(|mut entries| entries.next().is_none())
                }
        } else {
            compare_entry(repository, path, entry)?.is_none()
        };
        if !same {
            return Ok(false);
        }
    }
    let output = repository
        .git()
        .args([
            "ls-files",
            "-z",
            "--cached",
            "--others",
            "--exclude-standard",
        ])
        .output()
        .map_err(|err| format!("cannot run git: {err}"))?;
    if !output.status.success() {
        return Err(git_failure("ls-files", &output));
    }
    Ok(records(&output.stdout)
        .map(|path| path.strip_suffix(b"/").unwrap_or(path))
        .all(|path| tree.contains_key(path) || !is_input(path)))
}
