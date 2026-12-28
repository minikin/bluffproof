mod expand;
mod heredoc;
mod paths;
mod shell_eval;
mod shell_scan;
mod stop;
#[cfg(test)]
mod tests;

use std::env;
use std::fs;
use std::io::{self, Read as _};
use std::path::{Path, PathBuf};

use serde_json::{Value, json};

use crate::gherkin::openspec;
use crate::verify::find_repo_root;

use super::guard::{self, Guard, Scope};
use super::{session_baseline, write_session};

pub(super) use paths::is_feature;

use paths::{
    ClassifiedTarget, Kind, direct_edit_decision, direct_path_kind, extend_patch_kinds,
    is_apply_patch_payload, native_patches, patch_decision,
};
use shell_eval::{Doubt, ShellContext, extend_shell_kinds, shell_decision};
use shell_scan::analyze_shell;
use stop::stop;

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

fn resolve_hook_target(
    cwd: &Path,
    payload: &Value,
    event: Option<Event>,
) -> (PathBuf, Option<PathBuf>, bool) {
    let directory = string_at(payload, &["cwd"])
        .or_else(|| payload.pointer("/workspacePaths/0").and_then(Value::as_str))
        .map_or_else(|| cwd.to_path_buf(), |path| cwd.join(path));
    let directory = fs::canonicalize(&directory).unwrap_or(directory);
    let root = find_repo_root(&directory);
    let has_project = has_spec_project(&root);
    let resolved_root = if has_project {
        Some(root)
    } else if event == Some(Event::PreToolUse) {
        directory
            .ancestors()
            .find(|dir| dir.join(super::WRAPPER_PATH).is_file())
            .map(Path::to_path_buf)
    } else {
        None
    };
    (directory, resolved_root, has_project)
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
    let (directory, Some(root), has_project) = resolve_hook_target(cwd, &payload, event) else {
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

const RUN_COMPILE: &str = "Update the feature with human approval, then run `bluffproof compile`. If this session cannot show the human a prompt, ask them to make the edit.";
const ENTRYPOINT_EDIT: &str =
    "Keep generated formal entrypoints intact; run 'bluffproof compile' instead.";
const GENERATED_EDIT: &str = "Edit the feature and run `bluffproof compile` to update generated Lean. Edit the model and proofs outside the generated regions.";
const UNSURE_EDIT: &str = "Bluffproof cannot tell which files this command changes. Confirm it leaves generated Lean, feature specs, OracleWire, the formal entrypoints and the hooks alone.";
// `.bluffproof.toml` can switch the hook's unsure answer to allow, so a change to it always asks,
// whatever that setting says.
const CONFIG_EDIT: &str = "Changing .bluffproof.toml changes how Bluffproof verifies this project and how this hook answers. Confirm the change.";
const HOOK_EDIT: &str = "Keep the Bluffproof lifecycle hook installed.";
const WIRE_EDIT: &str = "Keep the shared OracleWire module intact.";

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

fn allow(agent: Agent) -> HookAction {
    HookAction::Json(allow_output(agent, Some(Event::PreToolUse)))
}

fn pre_tool_shell(
    root: &Path,
    cwd: &Path,
    agent: Agent,
    input: &Value,
    shell_cmd: Option<&str>,
    is_apply_patch: bool,
    approved: bool,
) -> HookAction {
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
    pre_tool_shell(root, cwd, agent, input, shell_cmd, is_apply_patch, approved)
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
