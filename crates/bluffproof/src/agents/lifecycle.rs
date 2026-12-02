use std::borrow::Cow;
use std::env;
use std::fs;
use std::io::{self, Read};
use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::{Value, json};

use super::{fingerprint, ignored_path, session_baseline, stamp_matches, write_session};
use crate::gherkin::compiler::{has_generated_markers, protected_blocks};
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

#[derive(Debug, Clone, Copy)]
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
    if !root.join("formal/lakefile.toml").is_file() && !root.join("specs").is_dir() {
        println!("{}", allow_output(agent, event));
        return 0;
    }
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

fn path_kind(root: &Path, cwd: &Path, name: &str) -> Option<(Kind, PathBuf)> {
    let path = cwd.join(name);
    let mut lexical = PathBuf::new();
    for part in path.components() {
        if part == std::path::Component::ParentDir {
            lexical.pop();
        } else {
            lexical.push(part);
        }
    }
    let canonical = canonical_target(&path);
    let relative_kind = |path: &Path| classify_path(root, path.strip_prefix(root).ok()?);
    let lexical_kind = relative_kind(&lexical);
    let canonical_kind = canonical.as_deref().and_then(relative_kind);
    match (lexical_kind, canonical_kind, canonical) {
        (lexical_kind, Some(kind), Some(resolved)) if lexical_kind <= Some(kind) => {
            Some((kind, resolved))
        }
        (Some(kind), _, _) => Some((kind, lexical)),
        _ => None,
    }
}

fn classify_path(root: &Path, relative: &Path) -> Option<Kind> {
    if [
        super::WRAPPER_PATH,
        ".claude/settings.json",
        ".claude/settings.local.json",
        ".codex/hooks.json",
        ".agents/hooks.json",
        "target/debug/bluffproof",
        "target/release/bluffproof",
        super::STAMP,
        "formal/.lake/bluffproof-session.json",
        super::SESSION,
        super::SESSION_LOCK,
    ]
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
        && crate::gherkin::compiler::has_features(root)
    {
        return Some(Kind::Entrypoint);
    }
    match relative.file_name()?.to_str()? {
        name if name.ends_with(".feature") && relative.parent() == Some(Path::new("specs")) => {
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
    fs::read_to_string(path).map_or_else(|_| path.exists(), |source| has_generated_markers(&source))
}

fn direct_edit_preserves_generated(path: &Path, input: &Value) -> bool {
    let Ok(source) = fs::read_to_string(path) else {
        return !path.exists();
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

fn feature_edit_decision(agent: Agent) -> HookAction {
    let action = match agent {
        Agent::Codex => "deny",
        Agent::Claude => "ask",
        Agent::Antigravity => "force_ask",
    };
    decision(agent, action, RUN_COMPILE)
}

fn pre_tool(root: &Path, cwd: &Path, agent: Agent, payload: &Value) -> HookAction {
    let input = tool_input(payload);
    let approved = env::var("BLUFFPROOF_ALLOW_SPEC_EDIT").as_deref() == Ok("1");
    if let Some(patch) = native_patch(payload) {
        return patch_decision(root, cwd, agent, patch, approved)
            .unwrap_or_else(|| HookAction::Json(allow_output(agent, Some(Event::PreToolUse))));
    }
    if let Some((directory, patch)) = command(input).and_then(|command| shell_patch(cwd, command))
        && let Some(result) = patch_decision(root, &directory, agent, &patch, approved)
    {
        return result;
    }
    if let Some((kind, target)) = direct_target(input).and_then(|path| path_kind(root, cwd, path))
        && (target.exists() || matches!(kind, Kind::Hook | Kind::Wire | Kind::Entrypoint))
    {
        return match kind {
            Kind::Hook => decision(
                agent,
                "deny",
                "Keep the Bluffproof lifecycle hook installed.",
            ),
            Kind::Wire => decision(agent, "deny", "Keep the shared OracleWire module intact."),
            Kind::Entrypoint => decision(agent, "deny", ENTRYPOINT_EDIT),
            Kind::Lean if !direct_edit_preserves_generated(&target, input) => {
                decision(agent, "deny", GENERATED_EDIT)
            }
            Kind::Feature if !approved => feature_edit_decision(agent),
            Kind::Lean | Kind::Feature => {
                HookAction::Json(allow_output(agent, Some(Event::PreToolUse)))
            }
        };
    }
    let Some(command) = command(input) else {
        return HookAction::Json(allow_output(agent, Some(Event::PreToolUse)));
    };
    for (directory, statement) in commands_with_cwd(cwd, command) {
        if bypasses_hooks(&statement) {
            return decision(
                agent,
                "deny",
                "Keep the Bluffproof lifecycle hook installed and enabled.",
            );
        }
        for target in shell_targets(root, &directory, &statement) {
            if let Some(result) = shell_edit_decision(agent, target, approved) {
                return result;
            }
        }
    }
    for target in shell_body_targets(root, cwd, command) {
        if let Some(result) = shell_edit_decision(agent, target, approved) {
            return result;
        }
    }
    HookAction::Json(allow_output(agent, Some(Event::PreToolUse)))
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

fn git_subcommand(args: &[Word]) -> &str {
    parse_git_args(args).0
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
    role: WordRole,
}

impl Word {
    fn as_str(&self) -> &str {
        &self.text
    }

    fn is_redirection(&self) -> bool {
        self.role == WordRole::Redirect
    }
}

fn shell_statements(command: &str) -> Vec<Vec<Word>> {
    let mut statements = Vec::new();
    let mut statement = Vec::new();
    let mut word = String::new();
    let mut role = WordRole::Bare;
    let mut quote = None;
    let mut escaped = false;
    let push = |statement: &mut Vec<Word>, word: &mut String, role: &mut WordRole| {
        if !word.is_empty() || *role == WordRole::Quoted {
            statement.push(Word {
                text: std::mem::take(word),
                role: *role,
            });
        }
        *role = WordRole::Bare;
    };
    let mut chars = command.chars().peekable();
    while let Some(ch) = chars.next() {
        if escaped {
            if ch != '\n' {
                word.push(ch);
            }
            escaped = false;
        } else if ch == '\\' && quote != Some('\'') {
            escaped = true;
            role = WordRole::Quoted;
        } else if quote == Some(ch) {
            quote = None;
        } else if quote.is_some() {
            word.push(ch);
        } else if matches!(ch, '\'' | '"') {
            quote = Some(ch);
            role = WordRole::Quoted;
        } else if matches!(ch, ';' | '|' | '&' | '\n') {
            push(&mut statement, &mut word, &mut role);
            if !statement.is_empty() {
                statements.push(std::mem::take(&mut statement));
            }
        } else if ch == '>' {
            push(&mut statement, &mut word, &mut role);
            chars.next_if_eq(&'>');
            statement.push(Word {
                text: ">".into(),
                role: WordRole::Redirect,
            });
        } else if ch.is_whitespace() {
            push(&mut statement, &mut word, &mut role);
        } else {
            word.push(ch);
        }
    }
    push(&mut statement, &mut word, &mut role);
    if !statement.is_empty() {
        statements.push(statement);
    }
    statements
}

fn shell_program(words: &[Word]) -> (&str, &[Word]) {
    let program = words.iter().position(|word| {
        let text = word.as_str();
        !word.is_redirection()
            && !text.contains('=')
            && !matches!(text, "env" | "sudo" | "command" | "exec")
    });
    program.map_or(("", &[]), |index| {
        (
            words[index].text.rsplit('/').next().unwrap_or(""),
            &words[index + 1..],
        )
    })
}

fn commands_with_cwd(cwd: &Path, command: &str) -> impl Iterator<Item = (PathBuf, Vec<Word>)> {
    let mut directory = cwd.to_path_buf();
    shell_statements(command).into_iter().map(move |statement| {
        let previous = directory.clone();
        let (program, args) = shell_program(&statement);
        if program == "cd"
            && let Some(path) = args.first()
        {
            let target = directory.join(path.as_str());
            directory = fs::canonicalize(&target).unwrap_or(target);
        }
        (previous, statement)
    })
}

fn shell_targets(root: &Path, cwd: &Path, words: &[Word]) -> Vec<(Kind, PathBuf)> {
    let (program, args) = shell_program(words);
    let mut candidates: Vec<&str> = words
        .windows(2)
        .filter(|pair| pair[0].is_redirection() && !pair[1].is_redirection())
        .map(|pair| pair[1].as_str())
        .collect();
    match program {
        "cp" | "install" | "ln" => candidates.extend(args.last().map(Word::as_str)),
        "tee" | "rm" | "mv" | "touch" | "truncate" | "chmod" => {
            candidates.extend(args.iter().map(Word::as_str));
        }
        "sed" | "perl" | "ruby"
            if args.iter().any(|word| {
                word.text.starts_with("-i")
                    || word.text.starts_with("-pi")
                    || word.text.starts_with("-ni")
                    || word.text.starts_with("--in-place")
            }) =>
        {
            candidates.extend(args.iter().map(Word::as_str));
        }
        "git"
            if matches!(
                git_subcommand(args),
                "restore" | "checkout" | "apply" | "rm" | "mv"
            ) =>
        {
            candidates.extend(args.iter().map(Word::as_str));
        }
        "python" | "python3" | "node" | "ruby" | "perl" | "awk"
            if args.iter().any(|arg| inline_script_writes(arg.as_str())) =>
        {
            candidates.extend(args.iter().flat_map(|arg| script_paths(arg.as_str())));
        }
        _ => {}
    }
    candidates
        .into_iter()
        .flat_map(|name| expand_target(root, cwd, name))
        .collect()
}

fn shell_edit_decision(
    agent: Agent,
    (kind, path): (Kind, PathBuf),
    approved: bool,
) -> Option<HookAction> {
    match kind {
        Kind::Hook => Some(decision(
            agent,
            "deny",
            "Keep the Bluffproof lifecycle hook installed.",
        )),
        Kind::Wire => Some(decision(
            agent,
            "deny",
            "Keep the shared OracleWire module intact.",
        )),
        Kind::Entrypoint => Some(decision(agent, "deny", ENTRYPOINT_EDIT)),
        Kind::Lean if protected_lean(&path) => Some(decision(agent, "deny", GENERATED_EDIT)),
        Kind::Feature if path.exists() && !approved => Some(feature_edit_decision(agent)),
        _ => None,
    }
}

fn native_patch(payload: &Value) -> Option<&str> {
    let input = tool_input(payload);
    let is_apply_patch = string_at(payload, &["tool_name", "toolName"]) == Some("apply_patch");
    let patch = input.as_str().or_else(|| {
        if is_apply_patch {
            string_at(
                input,
                &["command", "CommandLine", "input", "patch", "content"],
            )
        } else {
            string_at(input, &["input", "patch", "content"]).or_else(|| {
                command(input).filter(|cmd| cmd.trim_start().starts_with("*** Begin Patch"))
            })
        }
    })?;
    (is_apply_patch || patch.trim_start().starts_with("*** Begin Patch")).then_some(patch)
}

fn shell_patch<'a>(cwd: &Path, command: &'a str) -> Option<(PathBuf, Cow<'a, str>)> {
    if let Some((header, _)) = command.split_once("\n*** Begin Patch")
        && let Some((directory, words)) = commands_with_cwd(cwd, header).last()
        && shell_program(&words).0 == "apply_patch"
    {
        return Some((directory, Cow::Borrowed(&command[header.len() + 1..])));
    }
    for (directory, words) in commands_with_cwd(cwd, command) {
        let (program, args) = shell_program(&words);
        if program == "apply_patch"
            && let Some(arg) = args
                .iter()
                .find(|word| word.text.trim_start().starts_with("*** Begin Patch"))
        {
            return Some((directory, Cow::Owned(arg.text.clone())));
        }
    }
    None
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

fn patch_edits(patch: &str) -> Vec<PatchEdit<'_>> {
    let mut edits: Vec<PatchEdit<'_>> = Vec::new();
    for line in patch.trim_start().lines() {
        if line == "*** End Patch" {
            break;
        }
        let header = [
            ("*** Update File: ", PatchOperation::Update),
            ("*** Add File: ", PatchOperation::Add),
            ("*** Delete File: ", PatchOperation::Delete),
            ("*** Move to: ", PatchOperation::Move),
        ]
        .into_iter()
        .find_map(|(prefix, operation)| line.strip_prefix(prefix).map(|name| (operation, name)));
        if let Some((operation, name)) = header {
            edits.push(PatchEdit {
                operation,
                name,
                lines: Vec::new(),
            });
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
        let Some((kind, target)) = path_kind(root, cwd, edit.name) else {
            continue;
        };
        if kind == Kind::Lean && protected_lean(&target) {
            let moves = edits
                .get(index + 1)
                .is_some_and(|next| next.operation == PatchOperation::Move);
            if edit.lines.is_empty()
                || edit.operation != PatchOperation::Update
                || moves
                || !updated.insert(target.clone())
                || !fs::read_to_string(&target).is_ok_and(|source| {
                    preserves_generated(&source, simulate_patch(&source, &edit.lines).as_deref())
                })
            {
                return Some(decision(agent, "deny", GENERATED_EDIT));
            }
        } else if let Some(result) = shell_edit_decision(agent, (kind, target), approved) {
            return Some(result);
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

fn shell_body_targets(root: &Path, cwd: &Path, command: &str) -> Vec<(Kind, PathBuf)> {
    let Some((header, body)) = command.split_once('\n') else {
        return Vec::new();
    };
    let directory = commands_with_cwd(cwd, header)
        .last()
        .map_or_else(|| cwd.to_path_buf(), |(cwd, _)| cwd);
    if header.contains("<<")
        && inline_script_writes(body)
        && ["python", "node", "ruby", "perl"]
            .iter()
            .any(|program| header.contains(program))
    {
        return script_paths(body)
            .flat_map(|name| expand_target(root, &directory, name))
            .collect();
    }
    Vec::new()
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
        "os.remove",
        ", 'w",
        ", \"w",
        ",'w",
        ",\"w",
        ", 'a",
        ", \"a",
        ",'a",
        ",\"a",
        " > ",
    ]
    .iter()
    .any(|pattern| script.contains(pattern))
}

fn expand_target(root: &Path, cwd: &Path, name: &str) -> Vec<(Kind, PathBuf)> {
    if name.is_empty() || name.starts_with('-') {
        return Vec::new();
    }
    if let Some(target) = path_kind(root, cwd, name)
        && !name.contains('*')
    {
        return vec![target];
    }
    let path = cwd.join(name);
    let (directory, pattern) = if path.is_dir() {
        (path.as_path(), "*")
    } else {
        let Some(pattern) = path
            .file_name()
            .and_then(|name| name.to_str())
            .filter(|name| name.contains('*'))
        else {
            return Vec::new();
        };
        let Some(parent) = path.parent() else {
            return Vec::new();
        };
        (parent, pattern)
    };
    let Ok(entries) = fs::read_dir(directory) else {
        return Vec::new();
    };
    let (prefix, suffix) = pattern.split_once('*').unwrap_or((pattern, ""));
    entries
        .flatten()
        .filter(|entry| {
            entry
                .file_name()
                .to_str()
                .is_some_and(|name| name.starts_with(prefix) && name.ends_with(suffix))
        })
        .filter_map(|entry| {
            entry
                .path()
                .to_str()
                .and_then(|name| path_kind(root, cwd, name))
        })
        .collect()
}

fn post_tool(root: &Path, cwd: &Path, agent: Agent, payload: &Value) -> Value {
    if agent == Agent::Antigravity {
        return json!({});
    }
    let input = tool_input(payload);
    let mut kinds: Vec<_> = direct_target(input)
        .and_then(|name| path_kind(root, cwd, name))
        .map(|(kind, _)| kind)
        .into_iter()
        .collect();
    let native = native_patch(payload);
    let is_native_patch = native.is_some();
    let patch = native
        .map(|patch| (cwd.to_path_buf(), Cow::Borrowed(patch)))
        .or_else(|| command(input).and_then(|command| shell_patch(cwd, command)));
    if let Some((directory, patch)) = patch {
        kinds.extend(
            patch_edits(&patch)
                .iter()
                .filter_map(|edit| path_kind(root, &directory, edit.name))
                .map(|(kind, _)| kind),
        );
    }
    if !is_native_patch && let Some(command) = command(input) {
        kinds.extend(
            shell_body_targets(root, cwd, command)
                .into_iter()
                .map(|(kind, _)| kind),
        );
        for (directory, statement) in commands_with_cwd(cwd, command) {
            kinds.extend(
                shell_targets(root, &directory, &statement)
                    .into_iter()
                    .map(|(kind, _)| kind),
            );
        }
    }
    let context = if kinds.contains(&Kind::Entrypoint) {
        ENTRYPOINT_EDIT
    } else if kinds.contains(&Kind::Feature) {
        "Updated .feature spec. Run 'bluffproof compile' to sync formal/Specs/ before proving or verifying."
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
