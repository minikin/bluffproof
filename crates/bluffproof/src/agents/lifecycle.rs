use std::borrow::Cow;
use std::cell::Cell;
use std::env;
use std::fs;
use std::io::{self, Read};
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::{Value, json};

use super::{fingerprint, ignored_path, session_baseline, stamp_matches, write_session};
use crate::gherkin::compiler::{exists_or_symlink, has_generated_markers, protected_blocks};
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

pub(crate) fn run_hook(cwd: &Path, agent: Agent, event: Option<Event>) -> i32 {
    let mut stdin = String::new();
    if let Err(err) = io::stdin().read_to_string(&mut stdin) {
        eprintln!("error: reading hook input: {err}");
        return 2;
    }
    let payload: Value = match serde_json::from_str(if stdin.trim().is_empty() {
        "{}"
    } else {
        &stdin
    }) {
        Ok(value) => value,
        Err(err) => {
            eprintln!("error: invalid hook input: {err}");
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
    let has_spec_project =
        root.join("formal/lakefile.toml").is_file() || root.join("specs").is_dir();
    let wrapper_root = if !has_spec_project && event == Some(Event::PreToolUse) {
        directory
            .ancestors()
            .find(|dir| dir.join(super::WRAPPER_PATH).is_file())
            .map(Path::to_path_buf)
    } else {
        None
    };
    if !has_spec_project && wrapper_root.is_none() {
        println!("{}", allow_output(agent, event));
        return 0;
    }
    let root = wrapper_root.unwrap_or(root);
    match event {
        Some(Event::SessionStart) => {
            let source = string_at(&payload, &["source"]);
            if let Err(error) = write_session(&root, session_key(&payload), source) {
                eprintln!("warning: could not record Bluffproof session: {error}");
            }
            println!("{{}}");
        }
        Some(Event::PreToolUse) => match pre_tool(&root, &directory, agent, &payload) {
            HookAction::Json(response) => println!("{response}"),
            HookAction::DenyCodex(reason) => {
                eprintln!("{reason}");
                return 2;
            }
        },
        Some(Event::PostToolUse) => println!("{}", post_tool(&root, &directory, agent, &payload)),
        Some(Event::Stop) => return stop(&root, agent, &payload),
        None => println!("{{}}"),
    }
    0
}

enum HookAction {
    Json(Value),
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
    .unwrap_or("default")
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

fn classify_path(root: &Path, relative: &Path) -> Option<Kind> {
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
    if HOOK_ENDS_WITH
        .iter()
        .any(|name| relative == Path::new(name) || relative.ends_with(name))
        || EXTRA_HOOK_EXACT
            .iter()
            .any(|name| relative == Path::new(name))
    {
        return Some(Kind::Hook);
    }
    if [
        "formal/Main.lean",
        "formal/Specs.lean",
        "formal/lakefile.toml",
    ]
    .iter()
    .any(|name| relative == Path::new(name))
        && crate::gherkin::compiler::specs_dir_state(root)
            != crate::gherkin::compiler::SpecsDirState::Empty
    {
        return Some(Kind::Entrypoint);
    }
    match relative.file_name()?.to_str()? {
        _ if relative.parent() == Some(Path::new("specs"))
            && crate::gherkin::feature_stem(relative).is_some() =>
        {
            Some(Kind::Feature)
        }
        "OracleWire.lean" if relative.parent() == Some(Path::new("formal/Specs")) => {
            Some(Kind::Wire)
        }
        _ if relative.extension().is_some_and(|ext| ext == "lean")
            && relative.starts_with("formal/Specs") =>
        {
            Some(Kind::Lean)
        }
        _ => None,
    }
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

const RUN_COMPILE: &str = "Update the feature with human approval, then run `bluffproof compile`.";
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

fn feature_edit_decision(agent: Agent) -> HookAction {
    ask_decision(agent, RUN_COMPILE)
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

fn pre_tool(root: &Path, cwd: &Path, agent: Agent, payload: &Value) -> HookAction {
    let input = tool_input(payload);
    let approved = env::var("BLUFFPROOF_ALLOW_SPEC_EDIT").as_deref() == Ok("1");
    let is_apply_patch = is_apply_patch_payload(payload);
    let patches = native_patches(payload);
    if !patches.is_empty() {
        for patch in patches {
            if let Some(result) = patch_decision(root, cwd, agent, patch, approved) {
                return result;
            }
        }
        if direct_target(input).is_none() && (is_apply_patch || command(input).is_none()) {
            return HookAction::Json(allow_output(agent, Some(Event::PreToolUse)));
        }
    }
    let shell_cmd = command(input);
    let analysis = shell_cmd.map(|cmd| analyze_shell(root, cwd, cmd));
    let mut doubt = Doubt::default();
    if let Some(ref analyzed) = analysis {
        for patch in &analyzed.patches {
            if let Some(result) = patch_decision(root, &patch.dir, agent, &patch.text, approved) {
                if !patch.uncertain {
                    return result;
                }
                doubt.forced = true;
            }
        }
    }
    if let Some(target) = direct_target(input).and_then(|path| direct_path_kind(root, cwd, path))
        && (exists_or_symlink(&target.path)
            || matches!(target.kind, Kind::Hook | Kind::Wire | Kind::Entrypoint))
    {
        return match target.kind {
            Kind::Hook => decision(agent, "deny", HOOK_EDIT),
            Kind::Wire => decision(agent, "deny", WIRE_EDIT),
            Kind::Entrypoint => decision(agent, "deny", ENTRYPOINT_EDIT),
            Kind::Lean if !direct_edit_preserves_generated(&target.path, input) => {
                decision(agent, "deny", GENERATED_EDIT)
            }
            Kind::Feature if !approved => feature_edit_decision(agent),
            Kind::Lean | Kind::Feature => {
                HookAction::Json(allow_output(agent, Some(Event::PreToolUse)))
            }
        };
    }
    let (Some(analyzed), Some(cmd)) = (analysis, shell_cmd) else {
        return HookAction::Json(allow_output(agent, Some(Event::PreToolUse)));
    };
    if is_apply_patch {
        return HookAction::Json(allow_output(agent, Some(Event::PreToolUse)));
    }
    let shell = ShellContext {
        root,
        cwd,
        agent,
        approved,
    };
    shell_decision(&shell, cmd, &analyzed, doubt)
}

/// Why a shell command may need a question rather than an answer.
#[derive(Default)]
struct Doubt {
    /// It edits an existing feature spec.
    feature: bool,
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
    let ShellContext {
        root,
        cwd,
        agent,
        approved,
    } = *shell;
    doubt.gated |= analyzed.runs_script;
    let mut seen = std::collections::HashSet::new();
    let assigned = assigned_vars(&analyzed.statements);
    for stmt in &analyzed.statements {
        if bypasses_hooks(&stmt.words) {
            return decision(
                agent,
                "deny",
                "Keep the Bluffproof lifecycle hook installed and enabled.",
            );
        }
        doubt.gated |= unmodelled_program(&stmt.words);
        doubt.forced |= names_protected_unmodelled(root, stmt, approved, &analyzed.walk_budget);
        for operand in shell_operands(&stmt.words) {
            doubt.gated |= std::iter::once(operand.raw)
                .chain(operand.sources.iter().copied())
                .chain(operand.bases.iter().copied())
                .any(|raw| uses_var(raw, &assigned));
            let plain = operand.sources.is_empty() && operand.bases.is_empty();
            let key = (
                stmt.dir.clone(),
                stmt.uncertain,
                operand.raw,
                operand.op,
                (operand.recursive, operand.soft, operand.literal),
            );
            if plain && !seen.insert(key) {
                continue;
            }
            let resolved = resolve_operand(
                root,
                &stmt.dir,
                stmt.uncertain,
                &operand,
                &analyzed.walk_budget,
            );
            doubt.gated |= resolved.unknown;
            doubt.forced |= resolved.forced;
            let firm = !resolved.approximate && !operand.soft;
            for target in &resolved.targets {
                match shell_verdict(root, operand.op, target, approved) {
                    Some(Verdict::Deny(reason)) if firm => return decision(agent, "deny", reason),
                    Some(Verdict::Deny(_)) => doubt.forced = true,
                    Some(Verdict::Feature) => doubt.feature = true,
                    None => {}
                }
            }
        }
    }
    for body in &analyzed.body_targets {
        match shell_verdict(root, ShellOp::Write, &body.target, approved) {
            Some(Verdict::Deny(reason)) if !body.uncertain => {
                return decision(agent, "deny", reason);
            }
            Some(Verdict::Deny(_)) => doubt.forced = true,
            Some(Verdict::Feature) => doubt.feature = true,
            None => {}
        }
    }
    let reachable = || {
        mentions_protected(command)
            || inside_protected_tree(root, cwd)
            || analyzed
                .statements
                .iter()
                .any(|stmt| inside_protected_tree(root, &stmt.dir))
    };
    if doubt.feature {
        feature_edit_decision(agent)
    } else if doubt.forced || (doubt.gated && reachable()) {
        ask_decision(agent, UNSURE_EDIT)
    } else {
        HookAction::Json(allow_output(agent, Some(Event::PreToolUse)))
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum ShellOp {
    Write,
    Remove,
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
    let (command, args, hook_override) = parse_git_args(args);
    if hook_override {
        return true;
    }
    match command {
        "commit" => commit_skips_hooks(args),
        "config" => hook_config_write(args),
        _ => false,
    }
}

fn parse_git_args(mut args: &[Word]) -> (&str, &[Word], bool) {
    let mut hook_override = false;
    let hook_path = |value: &str| {
        value
            .split('=')
            .next()
            .is_some_and(|key| key.eq_ignore_ascii_case("core.hooksPath"))
    };
    while let Some((arg, rest)) = args.split_first() {
        let text = arg.as_str();
        if !text.starts_with('-') {
            return (text, rest, hook_override);
        }
        if matches!(text, "-c" | "--config-env") {
            hook_override |= rest.first().is_some_and(|value| hook_path(value.as_str()));
        } else if let Some(value) = text
            .strip_prefix("--config-env=")
            .or_else(|| text.strip_prefix("-c"))
        {
            hook_override |= hook_path(value);
        }
        args = if matches!(
            text,
            "-C" | "-c" | "--git-dir" | "--work-tree" | "--namespace" | "--config-env"
        ) {
            rest.get(1..).unwrap_or_default()
        } else {
            rest
        };
    }
    ("", &[], hook_override)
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
    /// operator rather than being a word of its own.
    fn push_redirect(&mut self, operator: &str) {
        if self.role == WordRole::Bare
            && !self.word.is_empty()
            && self.raw == self.word
            && self.word.bytes().all(|b| b.is_ascii_digit())
        {
            self.word.clear();
            self.raw.clear();
        }
        self.push_word();
        self.statement.push(Word {
            text: operator.into(),
            raw: operator.into(),
            role: WordRole::Redirect,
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
            sc.push_redirect(">");
        } else if matches!(ch, ';' | '|' | '&' | '\n') {
            sc.end_statement(end);
            sc.note_sep(ch);
        } else if ch == '>' {
            iter.next_if(|&(_, next)| matches!(next, '>' | '|' | '&'));
            sc.push_redirect(">");
        } else if ch == '<' && next != Some('(') {
            while iter.next_if(|&(_, next)| next == '<').is_some() {}
            let read_write = iter.next_if(|&(_, next)| next == '>').is_some();
            iter.next_if(|&(_, next)| next == '&');
            sc.push_redirect(if read_write { ">" } else { "<" });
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
    sc.end_statement(command.len());
    let tail = if sc.sep.fresh { sc.sep.last } else { Sep::Semi };
    let mut statements = sc.statements;
    for i in 1..statements.len() {
        statements[i - 1].after = statements[i].before;
    }
    if let Some(last) = statements.last_mut() {
        last.after = tail;
    }
    statements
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

/// Compound commands open at the current statement.
#[derive(Clone, Default)]
struct Blocks {
    /// Open `if`, `while`, `until`, `for`, `select` and `case` blocks.
    control_depth: usize,
    brace_depth: usize,
    /// The brace depths at which function bodies opened.
    function_braces: Vec<usize>,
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
                if self.function_braces.last() == Some(&self.brace_depth) {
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
}

struct ShellPatch<'a> {
    dir: PathBuf,
    uncertain: bool,
    text: Cow<'a, str>,
}

struct BodyTarget {
    target: ClassifiedTarget,
    uncertain: bool,
}

struct ShellAnalysis<'a> {
    statements: Vec<ShellStmt>,
    patches: Vec<ShellPatch<'a>>,
    body_targets: Vec<BodyTarget>,
    /// A heredoc feeds code that writes files to an interpreter, which the hook reads only for
    /// literal paths.
    runs_script: bool,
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
            words: stmt.words,
        };
        push_statement(stmt, 0, out);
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

fn push_statement(stmt: ShellStmt, depth: usize, out: &mut ShellAnalysis<'_>) {
    push_patch_args(&stmt, out);
    for word in &stmt.words {
        push_substitution_statements(word.raw_str(), &stmt.dir, stmt.uncertain, depth, out);
    }
    out.statements.push(stmt);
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
    if !spans
        .iter()
        .any(|span| matches!(span.role, HeredocRole::Data { .. }))
    {
        return Cow::Borrowed(body);
    }
    let mut kept = String::with_capacity(body.len());
    let mut cursor = 0;
    for span in spans {
        let HeredocRole::Data { quoted } = span.role else {
            continue;
        };
        let text = &body[span.body_start..span.body_end];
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
            words: stmt.words,
        };
        push_patch_args(&stmt, out);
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
    if !inline_script_writes(body) || !header_runs_interpreter(cmd, base_off, span.op_pos, out) {
        return;
    }
    out.runs_script = true;
    let targets: Vec<_> = script_paths(body)
        .flat_map(|name| resolve_literal(root, &header_dir.path, name, &out.walk_budget).targets)
        .collect();
    out.body_targets
        .extend(targets.into_iter().map(|target| BodyTarget {
            target,
            uncertain: header_dir.uncertain,
        }));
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
        HeredocRole::Data { quoted } => {
            ctx.cover(span);
            if !quoted {
                let text = body.replace(['\'', '"'], " ");
                push_substitution_statements(
                    &text,
                    &header_dir.path,
                    header_dir.uncertain,
                    0,
                    ctx.out,
                );
            }
        }
        _ if ctx.depth >= MAX_HEREDOC_NESTING => {
            // Past the nesting limit, read the body as plain statements instead of skipping it.
            let mut body_dir = header_dir;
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
                let mut body_dir = header_dir;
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
    let mut dir = DirState::new(cwd.to_path_buf());
    let mut dir_checkpoints = vec![(0usize, cwd.to_path_buf(), false)];
    let mut covered = Vec::new();
    let mut body_bounds: [Vec<Range<usize>>; MAX_HEREDOC_NESTING + 1] = Default::default();
    let mut out = ShellAnalysis {
        statements: Vec::new(),
        patches: Vec::new(),
        body_targets: Vec::new(),
        runs_script: false,
        header_line: None,
        walk_budget: Cell::new(MAX_OPERAND_WALK_ENTRIES),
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
    /// Directories `raw` is relative to, applied in order, as with `git -C dir`.
    bases: Vec<&'w str>,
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
            bases: Vec::new(),
        }
    }

    fn recursive(mut self, recursive: bool) -> Self {
        self.recursive = recursive;
        self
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
    let paths = non_options(args, &["-t", "--suffix", "-m", "--mode", "-o", "-g"]);
    let target_dir = args
        .windows(2)
        .find(|pair| pair[0].as_str() == "-t")
        .map(|pair| pair[1].raw_str())
        .or_else(|| {
            args.iter()
                .find_map(|arg| arg.raw_str().strip_prefix("--target-directory="))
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
        let recursive = program == "cp"
            && (has_flag(args, &['r', 'R', 'a'], "--recursive")
                || args.iter().any(|arg| arg.as_str() == "--archive"));
        let mut operand = Operand::new(ShellOp::Write, dest).recursive(recursive);
        operand.sources = sources.iter().map(|word| word.raw_str()).collect();
        out.push(operand);
    }
}

/// Whether a git subcommand rewrites the whole working tree, such as `git reset --hard`. The
/// hook does not read patch files, so `git apply` and `git am` count as touching any file.
fn git_rewrites_tree(sub: &str, sub_args: &[Word]) -> bool {
    let flag = |names: &[&str]| sub_args.iter().any(|arg| names.contains(&arg.as_str()));
    match sub {
        "apply" => !flag(&["--check", "--stat", "--numstat", "--summary", "--cached"]),
        "am" => true,
        "reset" => flag(&["--hard", "--merge", "--keep"]),
        "clean" => has_flag(sub_args, &['f'], "--force"),
        "stash" => !non_options(sub_args, &["-m", "--message"])
            .first()
            .is_some_and(|action| {
                matches!(
                    action.as_str(),
                    "list" | "show" | "branch" | "create" | "store"
                )
            }),
        _ => false,
    }
}

fn git_operands<'w>(args: &'w [Word], out: &mut Vec<Operand<'w>>) {
    let (sub, sub_args, _) = parse_git_args(args);
    let bases: Vec<&str> = args
        .windows(2)
        .take_while(|pair| pair[0].as_str() != sub)
        .filter(|pair| pair[0].as_str() == "-C")
        .map(|pair| pair[1].raw_str())
        .collect();
    let flag = |name: &str| sub_args.iter().any(|arg| arg.as_str() == name);
    let index_only = match sub {
        "restore" => (flag("--staged") || flag("-S")) && !flag("--worktree") && !flag("-W"),
        "rm" => flag("--cached"),
        _ => false,
    };
    let start = out.len();
    if git_rewrites_tree(sub, sub_args) {
        let mut operand = Operand::new(ShellOp::Write, ".").recursive(true);
        operand.soft = true;
        out.push(operand);
    } else if !index_only && matches!(sub, "restore" | "checkout" | "rm" | "mv") {
        let op = if sub == "rm" {
            ShellOp::Remove
        } else {
            ShellOp::Write
        };
        let takes_value = ["-s", "--source", "-b", "-B", "--orphan", "--conflict"];
        out.extend(
            non_options(sub_args, &takes_value)
                .into_iter()
                .map(|word| Operand::new(op, word.raw_str()).recursive(true)),
        );
    }
    for operand in &mut out[start..] {
        operand.bases.clone_from(&bases);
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
    let mut words = args.iter().map(Word::raw_str);
    while let Some(text) = words.next() {
        if text.starts_with("--") {
            let (name, value) = text
                .split_once('=')
                .map_or((text, None), |(n, v)| (n, Some(v)));
            download.remote_named |= remote_long.contains(&name);
            if write_long.contains(&name) {
                named_document |= name == document_long;
                download.files.extend(value.or_else(|| words.next()));
            }
        } else if let Some(cluster) = text.strip_prefix('-') {
            for (at, letter) in cluster.char_indices() {
                download.remote_named |= program == "curl" && matches!(letter, 'O' | 'J');
                if !value_letters.contains(letter) {
                    continue;
                }
                let rest = &cluster[at + letter.len_utf8()..];
                let value = if rest.is_empty() {
                    words.next()
                } else {
                    Some(rest)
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
                .filter_map(|arg| arg.raw_str().strip_prefix("of="))
                .map(|raw| Operand::new(ShellOp::Write, raw)),
        ),
        "git" => git_operands(args, &mut out),
        "python" | "python3" | "node" | "ruby" | "perl" | "awk"
            if args.iter().any(|arg| inline_script_writes(arg.as_str())) =>
        {
            out.extend(
                args.iter()
                    .flat_map(|arg| script_paths(arg.as_str()))
                    .filter(|name| !name.is_empty() && !name.starts_with('-'))
                    .map(|name| Operand {
                        literal: true,
                        ..Operand::new(ShellOp::Write, name)
                    }),
            );
        }
        "sed" | "gsed" | "perl" | "ruby" | "awk" | "gawk" => {
            edit_in_place_operands(program, args, &mut out);
        }
        _ => {}
    }
    out
}

/// Words in a command that suggest it can reach a protected file: the generated and specified
/// trees, Lean and feature files, the wire module, entrypoints and hook files.
const PROTECTED_TOKENS: [&str; 13] = [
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
    "bluffproof",
    "target",
];

fn mentions_protected(text: &str) -> bool {
    let lower = text.to_ascii_lowercase();
    PROTECTED_TOKENS.iter().any(|token| lower.contains(token))
}

/// Whether `dir` lies in a tree that holds protected files, so any unknown path there could be
/// one of them.
fn inside_protected_tree(root: &Path, dir: &Path) -> bool {
    dir.strip_prefix(root).is_ok_and(|rel| {
        ["formal", "specs", ".agents", ".claude", ".codex"]
            .iter()
            .any(|top| rel.starts_with(top))
    })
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
/// as in `rsync src formal/Specs/X.lean` and `tar -xf a.tar -C formal/Specs`, or inline code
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
    let mut after_redirect = false;
    args.iter().any(|arg| {
        if std::mem::take(&mut after_redirect) || arg.is_redirection() {
            after_redirect = arg.is_redirection();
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
    let mut base = dir.to_path_buf();
    for raw in &operand.bases {
        match expand_shell_word(&base, raw, true) {
            Some(expanded) if !expanded.flags.unresolved => base.push(expanded.text),
            _ => return Resolved::unknown(),
        }
    }
    let dir = base.as_path();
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
    if !path.is_dir() {
        return Resolved::default();
    }
    if !operand.sources.is_empty() {
        return resolve_sources(root, dir, path, operand, budget);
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

/// Files that copies into the directory `path` land on. A recursive copy of a directory lands
/// its whole tree, so each file it holds that the destination already has is a target.
fn resolve_sources(
    root: &Path,
    dir: &Path,
    path: &Path,
    operand: &Operand<'_>,
    budget: &Cell<usize>,
) -> Resolved {
    let mut resolved = Resolved::default();
    for source in &operand.sources {
        let Some(text) = expand_shell_word(dir, source, true)
            .filter(|expanded| {
                !expanded.flags.unresolved && !expanded.flags.wildcard && !expanded.flags.complex
            })
            .map(|expanded| expanded.text)
        else {
            resolved.unknown = true;
            continue;
        };
        // `cp -r src/. dest` copies the contents of `src`, not `src` itself.
        let landing = if text == "." || text.ends_with("/.") {
            path.to_path_buf()
        } else if let Some(name) = Path::new(&text).file_name() {
            path.join(name)
        } else {
            resolved.unknown = true;
            continue;
        };
        resolved.targets.extend(literal_path_kind(root, &landing));
        let source = dir.join(&text);
        if !operand.recursive || !source.is_dir() || !landing.is_dir() {
            continue;
        }
        let Some(targets) = collect_dir_descendants(root, &landing, budget) else {
            resolved.forced = true;
            continue;
        };
        let landing = lexical_path(&landing);
        resolved
            .targets
            .extend(targets.into_iter().filter(|target| {
                target
                    .lexical
                    .strip_prefix(&landing)
                    .is_ok_and(|rel| exists_or_symlink(&source.join(rel)))
            }));
    }
    resolved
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
    Other,
}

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
            _ => HeredocRole::Other,
        };
    }
    let role = classify_first_heredoc(command, st, op_pos, delim_quoted, has_patch_override);
    st.stmt_role = Some(role);
    role
}

fn classify_first_heredoc(
    command: &str,
    st: &mut HeredocScanState,
    op_pos: usize,
    delim_quoted: bool,
    has_patch_override: bool,
) -> HeredocRole {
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
    } else if DATA_PROGRAMS.contains(&raw_prog) && !st.line_feeds_program(command, op_pos) {
        HeredocRole::Data {
            quoted: delim_quoted,
        }
    } else {
        HeredocRole::Other
    }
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
    line_start: usize,
    /// Whether the line starting at the given offset pipes or substitutes into another program.
    feeds_line: Option<(usize, bool)>,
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
            line_start: 0,
            feeds_line: None,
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
    let role = classify_heredoc_header(command, st, i, delim_quoted, has_patch_override);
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
    if skip_operand_walk(dir) {
        return false;
    }
    let canonical = |path: &Path| fs::canonicalize(path).unwrap_or_else(|_| lexical_path(path));
    let (root, dir) = (canonical(root), canonical(dir));
    dir.starts_with(&root) || root.starts_with(&dir)
}

/// Paths matching a glob that may have wildcards in any component, or `None` once the walk
/// budget runs out. Directories that cannot hold a project file are not listed.
fn glob_paths(
    root: &Path,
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
            if !walk_reaches_project(root, parent) {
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
    let Some(paths) = glob_paths(root, dir, &pattern, budget) else {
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

fn post_tool(root: &Path, cwd: &Path, agent: Agent, payload: &Value) -> Value {
    if agent == Agent::Antigravity {
        return json!({});
    }
    let input = tool_input(payload);
    let mut kinds: Vec<_> = direct_target(input)
        .and_then(|name| direct_path_kind(root, cwd, name))
        .map(|target| target.kind)
        .into_iter()
        .collect();
    let is_apply_patch = is_apply_patch_payload(payload);
    let native = native_patches(payload);
    let has_native_patch = !native.is_empty();
    for patch in native {
        extend_patch_kinds(&mut kinds, root, cwd, patch);
    }
    let analysis = command(input).map(|cmd| analyze_shell(root, cwd, cmd));
    if !has_native_patch && let Some(ref analyzed) = analysis {
        for patch in &analyzed.patches {
            extend_patch_kinds(&mut kinds, root, &patch.dir, &patch.text);
        }
    }
    if (!has_native_patch || !is_apply_patch)
        && let Some(analyzed) = analysis
    {
        kinds.extend(analyzed.body_targets.iter().map(|body| body.target.kind));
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
    let context = if kinds.contains(&Kind::Entrypoint) {
        ENTRYPOINT_EDIT
    } else if kinds.contains(&Kind::Feature) {
        "Updated feature spec. Run 'bluffproof compile' to sync formal/Specs/ before proving or verifying."
    } else if kinds.contains(&Kind::Lean) || kinds.contains(&Kind::Wire) {
        "Updated Lean spec. Run 'bluffproof verify --proof-only' to verify the proofs."
    } else {
        return json!({});
    };
    json!({"hookSpecificOutput": {"hookEventName": "PostToolUse", "additionalContext": context}})
}

fn stop(root: &Path, agent: Agent, payload: &Value) -> i32 {
    let continuing = payload["stop_hook_active"].as_bool() == Some(true)
        || (agent == Agent::Antigravity
            && (payload["continuationActive"].as_bool() == Some(true)
                || payload["terminationReason"]
                    .as_str()
                    .is_some_and(|reason| reason != "NO_TOOL_CALL")));
    let require_suites = parity_suites_exist(root);
    if continuing || stamp_matches(root, require_suites) {
        println!("{}", allow_output(agent, Some(Event::Stop)));
        return 0;
    }
    let hooks_installed = root.join(super::WRAPPER_PATH).exists();
    let baseline_matches = match session_baseline(root, session_key(payload)) {
        Ok(Some(expected)) => fingerprint(root).is_ok_and(|hash| hash == expected),
        Ok(None) => !hooks_installed,
        Err(_) => false,
    };
    if clean_workspace(root) && baseline_matches {
        println!("{}", allow_output(agent, Some(Event::Stop)));
        return 0;
    }
    let flag = if require_suites {
        "--require-suites"
    } else {
        "--proof-only"
    };
    let reason = format!("Run `bluffproof verify {flag}` before stopping.");
    match agent {
        Agent::Claude => println!("{}", json!({"decision": "block", "reason": reason})),
        Agent::Antigravity => println!("{}", json!({"decision": "continue", "reason": reason})),
        Agent::Codex => {
            eprintln!("{reason}");
            return 2;
        }
    }
    0
}

fn clean_workspace(root: &Path) -> bool {
    let output = Command::new("git")
        .current_dir(root)
        .env("GIT_OPTIONAL_LOCKS", "0")
        .args([
            "status",
            "--porcelain",
            "--untracked-files=all",
            "-z",
            "--",
            ".",
        ])
        .output();
    let Ok(output) = output else {
        return false;
    };
    if !output.status.success() {
        return false;
    }
    // Porcelain paths use the Git worktree root even when the project is in a subdirectory.
    let project_prefix = root
        .ancestors()
        .find(|ancestor| ancestor.join(".git").exists())
        .and_then(|worktree| root.strip_prefix(worktree).ok())
        .unwrap_or_else(|| Path::new(""));
    let ignored = |path: &Path| ignored_path(path.strip_prefix(project_prefix).unwrap_or(path));
    let bytes = output.stdout.strip_suffix(&[0]).unwrap_or(&output.stdout);
    let mut entries = bytes
        .split(|byte| *byte == 0)
        .filter(|entry| !entry.is_empty());
    while let Some(entry) = entries.next() {
        let Some(path) = entry.get(3..) else {
            return false;
        };
        let ignored_bytes = |path: &[u8]| {
            #[cfg(unix)]
            {
                use std::os::unix::ffi::OsStrExt as _;
                ignored(Path::new(std::ffi::OsStr::from_bytes(path)))
            }
            #[cfg(not(unix))]
            std::str::from_utf8(path).is_ok_and(|path| ignored(Path::new(path)))
        };
        if !ignored_bytes(path) {
            return false;
        }
        if entry[..2].iter().any(|byte| matches!(byte, b'R' | b'C'))
            && !entries.next().is_some_and(ignored_bytes)
        {
            return false;
        }
    }
    true
}
