//! Notices protected files that changed without an approval the hook saw.
//!
//! `PreToolUse` reads a command before it runs, so it cannot tell what a script, a Makefile or a
//! patch will write. The guard compares the files themselves instead. Each session has a record
//! of the last accepted state of every protected file, and `PostToolUse` and `Stop` report what
//! differs from it. This is a guard rail, not a sandbox: a process that can write the project can
//! also write the record, so a lost record is reported and review in CI stays the real control.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::gherkin::openspec::{self, Verified};
use crate::project_fs::{ProjectRoot, read_regular};

use super::{Fnv, WRAPPER_PATH, is_executable, is_managed_hook, plan_install, write_record};

/// Holds one record per session, named after a digest of the session's key.
pub(super) const GUARD_DIR: &str = "formal/.lake/bluffproof-guard";
const SCHEMA: u64 = 1;
const CONFIG: &str = ".bluffproof.toml";
const CORPUS: &str = "specs/corpus";
/// The directories that hold protected files, and which of their direct entries count.
/// `PreToolUse` classifies paths with this list and the guard walks it, so both protect the same
/// files. The specs of verified `OpenSpec` capabilities come from `openspec`.
const FEATURE_DIRS: [(&str, Counts); 2] = [("specs", is_feature_name), (CORPUS, is_corpus_name)];

/// Whether a file with this path counts, whatever directory it is in.
type Counts = fn(&Path) -> bool;

fn is_feature_name(path: &Path) -> bool {
    crate::gherkin::feature_stem(path).is_some()
}

/// A saved counterexample guards against the bug it found, so removing one needs approval.
fn is_corpus_name(path: &Path) -> bool {
    path.extension().is_some_and(|ext| ext == "jsonl")
}

/// Whether `relative`, a lower-case path, is protected because of the directory it is in.
pub(super) fn is_in_feature_dir(relative: &Path) -> bool {
    FEATURE_DIRS
        .iter()
        .any(|(dir, counts)| relative.parent() == Some(Path::new(dir)) && counts(relative))
}
const HOOK_SETTINGS: [&str; 4] = [
    ".claude/settings.json",
    ".claude/settings.local.json",
    ".codex/hooks.json",
    ".agents/hooks.json",
];
const ABSENT: &str = "absent";
const UNREADABLE: &str = "unreadable";
const RETENTION: Duration = Duration::from_secs(30 * 24 * 60 * 60);

/// What an approval prompt covered.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum Scope {
    Feature(String),
    Features,
    Config,
}

impl Scope {
    fn covers(&self, path: &str) -> bool {
        match self {
            Self::Feature(feature) => feature == path,
            Self::Features => is_feature_key(path),
            Self::Config => path == CONFIG,
        }
    }
}

#[derive(Clone, Serialize, Deserialize)]
struct Approval {
    agent: String,
    call: Option<String>,
    scope: Scope,
}

#[derive(Default, Serialize, Deserialize)]
struct Record {
    schema_version: u64,
    /// The last approved state of each protected file.
    accepted: BTreeMap<String, String>,
    /// What each verified `OpenSpec` capability required then. Archiving a listed change moves
    /// text between files and leaves this as it was.
    #[serde(default)]
    requirements: BTreeMap<String, String>,
    /// Changes `PostToolUse` already reported, so it reports each one once.
    told: BTreeMap<String, String>,
    /// Changes `Stop` already asked about, so it asks about each one once.
    asked: BTreeMap<String, String>,
    /// Prompts shown for calls that have not finished.
    approvals: Vec<Approval>,
    /// Whether `Stop` already sent the agent back since it last started on its own.
    blocked: bool,
    /// Whether an earlier record was lost and nobody has been told.
    missing: bool,
}

impl Record {
    /// Accepts the files as they are now.
    fn fresh(root: &Path) -> Self {
        let verified = openspec::verified(root);
        Self {
            schema_version: SCHEMA,
            accepted: snapshot(root, &verified),
            requirements: digests(&verified),
            ..Self::default()
        }
    }
}

struct Change {
    path: String,
    state: String,
    what: String,
}

/// One message for the agent and one for the user.
pub(super) struct Report {
    pub(super) agent: String,
    pub(super) user: String,
}

pub(super) struct Guard<'p> {
    root: &'p Path,
    path: PathBuf,
    record: Record,
    saved: Option<Value>,
    /// Whether the agent process was started with feature edits approved.
    approved: bool,
    agent: String,
    call: Option<String>,
}

fn is_feature_key(path: &str) -> bool {
    path != CONFIG && path != WRAPPER_PATH && !HOOK_SETTINGS.contains(&path)
}

/// Whether a protected feature is an `OpenSpec` spec, which has a fixed name.
fn is_openspec(path: &str) -> bool {
    is_feature_key(path) && path.ends_with("/spec.md")
}

fn capability(root: &Path, path: &str) -> Option<String> {
    is_openspec(path)
        .then(|| openspec::capability_of(root, Path::new(path)))
        .flatten()
}

fn digests(verified: &Verified) -> BTreeMap<String, String> {
    verified
        .requirements
        .iter()
        .map(|(id, text)| (id.clone(), digest(text.as_bytes())))
        .collect()
}

fn text(payload: &Value, keys: &[&str]) -> Option<String> {
    keys.iter()
        .find_map(|key| payload.get(key).and_then(Value::as_str))
        .map(str::to_owned)
}

impl<'p> Guard<'p> {
    /// Loads the session's record, or starts one from the files as they are now. `lost` says
    /// whether a missing record means that an earlier one is gone. Without the installed wrapper
    /// or a record there is nothing to guard.
    pub(super) fn open(
        root: &'p Path,
        payload: &Value,
        key: &str,
        approved: bool,
        lost: bool,
    ) -> Option<Self> {
        let path = record_path(key);
        // A record behind a link reads as lost, so the session is told and nothing is written.
        let stored = ProjectRoot::new(root).read(&path);
        let exists = !matches!(stored, Ok(None));
        let saved = stored
            .ok()
            .flatten()
            .and_then(|bytes| serde_json::from_slice::<Value>(&bytes).ok());
        let loaded = saved
            .clone()
            .and_then(|value| serde_json::from_value::<Record>(value).ok())
            .filter(|record| record.schema_version == SCHEMA);
        if loaded.is_none() && !root.join(WRAPPER_PATH).exists() {
            return None;
        }
        let record = loaded.unwrap_or_else(|| Record {
            missing: lost || exists,
            ..Record::fresh(root)
        });
        Some(Self {
            root,
            path,
            record,
            saved,
            approved,
            agent: text(payload, &["agent_id", "agentId"]).unwrap_or_default(),
            call: text(
                payload,
                &["tool_use_id", "toolUseId", "call_id", "tool_call_id"],
            ),
        })
    }

    /// Starts over from the current files, for an agent whose payload names no session.
    pub(super) fn restart(&mut self) {
        self.record = Record::fresh(self.root);
    }

    /// Settles prompts left by earlier calls of the same agent. No other call of that agent ran
    /// in between, so a covered file that changed was changed by the approved call. A prompt the
    /// user declined left no change, and must not cover a later command.
    pub(super) fn settle(&mut self) {
        let agent = self.agent.clone();
        self.settle_where(|approval| approval.agent == agent);
    }

    /// Settles the prompt of the call that just finished.
    pub(super) fn settle_call(&mut self) {
        let (agent, call) = (self.agent.clone(), self.call.clone());
        self.settle_where(|approval| approval.agent == agent && approval.call == call);
    }

    fn settle_where(&mut self, matches: impl Fn(&Approval) -> bool) {
        let (settled, open): (Vec<_>, Vec<_>) =
            self.record.approvals.drain(..).partition(|a| matches(a));
        self.record.approvals = open;
        if settled.is_empty() {
            return;
        }
        let accepted: Vec<_> = self
            .changes()
            .into_iter()
            .filter(|change| settled.iter().any(|a| a.scope.covers(&change.path)))
            .map(|change| (change.path, change.state))
            .collect();
        if accepted.is_empty() {
            return;
        }
        accept(&mut self.record, &accepted);
        self.share(&accepted);
        // Records what the approved OpenSpec specs require now.
        self.changes();
    }

    /// Records an approval for the other sessions of this project too. A record another session
    /// is writing at this moment may lose it, which only makes that session ask once.
    fn share(&self, accepted: &[(String, String)]) {
        let project = ProjectRoot::new(self.root);
        for name in project.list(Path::new(GUARD_DIR), is_record) {
            let path = Path::new(GUARD_DIR).join(name);
            if path == self.path {
                continue;
            }
            let Some(mut record) = project
                .read(&path)
                .ok()
                .flatten()
                .and_then(|bytes| serde_json::from_slice::<Record>(&bytes).ok())
            else {
                continue;
            };
            accept(&mut record, accepted);
            if let Ok(value) = serde_json::to_value(&record) {
                let _ = write_record(self.root, &path, &value);
            }
        }
    }

    /// Remembers a prompt shown for the current call.
    pub(super) fn expect(&mut self, scope: Scope) {
        self.record.approvals.push(Approval {
            agent: self.agent.clone(),
            call: self.call.clone(),
            scope,
        });
    }

    /// The unapproved changes. New features and hook files that match what this release installs
    /// are accepted on the way.
    fn changes(&mut self) -> Vec<Change> {
        let verified = openspec::verified(self.root);
        let requirements = digests(&verified);
        let current = snapshot(self.root, &verified);
        // A spec the approved config no longer lists is not protected any more. While a config
        // change is open it still is, so the change cannot hide an edit.
        if current.get(CONFIG) == self.record.accepted.get(CONFIG) {
            let root = self.root;
            self.record.accepted.retain(|path, _| {
                current.contains_key(path) || !is_openspec(path) || !root.join(path).is_file()
            });
        }
        let accepted = &self.record.accepted;
        let added: Vec<_> = current
            .iter()
            .filter(|(path, state)| {
                accepted.get(*path).is_none_or(|before| {
                    before != *state && is_corpus(path) && only_adds_lines(before, state)
                })
            })
            .map(|(path, state)| (path.clone(), state.clone()))
            .collect();
        let changes: Vec<_> = accepted
            .iter()
            .filter(|(path, _)| !added.iter().any(|(name, _)| name == *path))
            .filter_map(|(path, before)| changed(self.root, path, before, &current))
            .collect();
        let hooks_changed = changes
            .iter()
            .any(|change| !is_feature_key(&change.path) && change.path != CONFIG);
        let installed = if hooks_changed {
            installed_hooks(self.root)
        } else {
            Vec::new()
        };
        let (settled, open): (Vec<_>, Vec<_>) = changes.into_iter().partition(|change| {
            installed.contains(&change.path)
                || (self.approved && is_feature_key(&change.path))
                || capability(self.root, &change.path).is_some_and(|id| {
                    let before = self.record.requirements.get(&id);
                    before.is_some() && before == requirements.get(&id)
                })
        });
        for (path, state) in added
            .into_iter()
            .chain(settled.into_iter().map(|c| (c.path, c.state)))
        {
            set(&mut self.record.accepted, path, state);
        }
        for seen in [&mut self.record.told, &mut self.record.asked] {
            seen.retain(|path, _| open.iter().any(|change| change.path == *path));
        }
        let disputed: Vec<_> = open
            .iter()
            .filter_map(|change| capability(self.root, &change.path))
            .collect();
        for (id, state) in requirements {
            if !disputed.contains(&id) {
                self.record.requirements.insert(id, state);
            }
        }
        open
    }

    /// What to tell the agent after a tool call. Each change is reported once.
    pub(super) fn after_tool(&mut self) -> Option<Report> {
        let mut changes = self.changes();
        changes.retain(|change| {
            self.record.told.get(&change.path) != Some(&change.state)
                && self.record.asked.get(&change.path) != Some(&change.state)
        });
        for change in &changes {
            self.record
                .told
                .insert(change.path.clone(), change.state.clone());
        }
        let missing = std::mem::take(&mut self.record.missing);
        report(
            &changes,
            missing,
            "If the user made the change, or asked for the Git checkout, pull or merge that did, carry on. Otherwise show the user the diff now, ask whether to keep it, and restore the file if they say no.",
        )
    }

    /// What to raise before the agent stops, and whether to send it back. Each change is raised
    /// once, and an agent that is already continuing is sent back at most once more, so a file
    /// that keeps changing cannot hold the session open.
    pub(super) fn before_stop(&mut self, continuing: bool, known: bool) -> Option<(Report, bool)> {
        if !continuing {
            self.record.blocked = false;
        }
        let mut changes = self.changes();
        changes.retain(|change| self.record.asked.get(&change.path) != Some(&change.state));
        for change in &changes {
            self.record
                .asked
                .insert(change.path.clone(), change.state.clone());
        }
        let missing = std::mem::take(&mut self.record.missing);
        let found = report(
            &changes,
            missing,
            "Before you finish, tell the user about each change. If they did not make it or approve it, show them the diff, ask whether to keep it, and restore the file if they say no.",
        )?;
        let block = !self.record.blocked && (known || !changes.is_empty());
        self.record.blocked |= block;
        Some((found, block))
    }

    /// Writes the record when it changed, and reports whether it is on disk.
    pub(super) fn save(&self) -> bool {
        let result = serde_json::to_value(&self.record)
            .map_err(|err| err.to_string())
            .and_then(|record| {
                if self.saved.as_ref() == Some(&record) {
                    return Ok(());
                }
                write_record(self.root, &self.path, &record)
            });
        if let Err(err) = &result {
            eprintln!("warning: could not record the protected files: {err}");
        }
        result.is_ok()
    }
}

/// How a protected file differs from its accepted state, if it does.
fn changed(
    root: &Path,
    path: &str,
    before: &str,
    current: &BTreeMap<String, String>,
) -> Option<Change> {
    let state = match current.get(path) {
        Some(state) => state.clone(),
        None if is_openspec(path) => file_state(&root.join(path)),
        None => ABSENT.into(),
    };
    if state == before {
        return None;
    }
    let what = if !is_feature_key(path) && path != CONFIG {
        "no longer runs the Bluffproof hook as it did".into()
    } else if state == ABSENT {
        deleted(path, before, current)
    } else if before == ABSENT {
        "was created".into()
    } else if is_corpus(path) {
        "lost saved failing inputs".into()
    } else {
        "was modified".into()
    };
    Some(Change {
        path: path.to_owned(),
        state,
        what,
    })
}

/// Features have distinct slugs, so the same text elsewhere is this file moved. Two `OpenSpec`
/// capabilities may say the same, and two features may have saved the same inputs.
fn deleted(path: &str, before: &str, current: &BTreeMap<String, String>) -> String {
    let moved = (!is_openspec(path) && !is_corpus(path))
        .then(|| {
            current
                .iter()
                .find(|(other, state)| *state == before && is_feature_key(other))
        })
        .flatten();
    moved.map_or_else(
        || "was deleted".into(),
        |(other, _)| format!("was renamed to {other}"),
    )
}

/// Removes records no session has written for a month, and what an interrupted write left.
pub(super) fn prune(root: &Path) {
    ProjectRoot::new(root).remove_older(Path::new(GUARD_DIR), RETENTION, |name| {
        is_record(name) || is_unfinished_record(name)
    });
}

/// Whether `name` is one [`record_path`] gives: 32 hexadecimal digits and `.json`.
fn is_record(name: &str) -> bool {
    name.strip_suffix(".json").is_some_and(is_digest)
}

/// Whether `name` is a record's temporary name: its digest, `.tmp-`, a process and a counter.
fn is_unfinished_record(name: &str) -> bool {
    name.split_once(".tmp-").is_some_and(|(digest, rest)| {
        is_digest(digest)
            && rest.split('-').count() == 2
            && rest
                .split('-')
                .all(|part| !part.is_empty() && part.bytes().all(|byte| byte.is_ascii_digit()))
    })
}

fn is_digest(text: &str) -> bool {
    text.len() == 32
        && text
            .bytes()
            .all(|byte| matches!(byte, b'0'..=b'9' | b'a'..=b'f'))
}

fn set(states: &mut BTreeMap<String, String>, path: String, state: String) {
    // A deleted feature leaves the record, so creating it again counts as a new feature.
    if state == ABSENT && is_feature_key(&path) {
        states.remove(&path);
    } else {
        states.insert(path, state);
    }
}

fn accept(record: &mut Record, accepted: &[(String, String)]) {
    for (path, state) in accepted {
        record.told.remove(path);
        record.asked.remove(path);
        set(&mut record.accepted, path.clone(), state.clone());
    }
}

fn report(changes: &[Change], missing: bool, next: &str) -> Option<Report> {
    if changes.is_empty() && !missing {
        return None;
    }
    let mut agent = Vec::new();
    let mut user = Vec::new();
    if !changes.is_empty() {
        let lines: Vec<_> = changes
            .iter()
            .map(|change| format!("{} {}", change.path, change.what))
            .collect();
        agent.push(format!(
            "Protected files changed without an approval that Bluffproof saw:\n- {}\n{next}",
            lines.join("\n- ")
        ));
        user.push(format!(
            "Bluffproof: {} without an approval prompt. If you did not make or approve this, review it with `git diff`.",
            lines.join(", ")
        ));
    }
    if missing {
        agent.push(format!(
            "Bluffproof has no record of the protected files for this session in {GUARD_DIR}, so it cannot tell whether they changed before now. Ask the user to review `git status` and `git diff` for specs/, .bluffproof.toml and the agent hook settings."
        ));
        user.push(
            "Bluffproof: the session's record of protected files is missing, so earlier changes to them are unchecked. Review specs/, .bluffproof.toml and the hook settings with `git diff`."
                .into(),
        );
    }
    Some(Report {
        agent: agent.join("\n\n"),
        user: user.join("\n"),
    })
}

fn digest(bytes: &[u8]) -> String {
    let mut hash = Fnv::new();
    hash.feed(bytes);
    format!("{:032x}", hash.0)
}

fn record_path(key: &str) -> PathBuf {
    Path::new(GUARD_DIR).join(format!("{}.json", digest(key.as_bytes())))
}

fn file_state(path: &Path) -> String {
    match read_regular(path) {
        Ok(bytes) => digest(&bytes),
        Err(_) if fs::symlink_metadata(path).is_err() => ABSENT.into(),
        Err(_) => UNREADABLE.into(),
    }
}

/// Whether a protected feature is a file of saved counterexamples.
fn is_corpus(path: &str) -> bool {
    Path::new(path).parent() == Some(Path::new(CORPUS))
}

fn feature_state(name: &str, path: &Path) -> String {
    if is_corpus(name) {
        corpus_state(path)
    } else {
        file_state(path)
    }
}

/// The digest of each line. A failed `verify` adds lines, and only a line that is gone matters.
fn corpus_state(path: &Path) -> String {
    let Ok(bytes) = read_regular(path) else {
        return file_state(path);
    };
    let lines = bytes
        .split(|byte| *byte == b'\n')
        .map(<[u8]>::trim_ascii)
        .filter(|line| !line.is_empty())
        .map(digest);
    let lines: BTreeSet<_> = lines.collect();
    format!("lines {}", Vec::from_iter(lines).join(" "))
}

/// Whether `after` has every line of `before`, both from [`corpus_state`].
fn only_adds_lines(before: &str, after: &str) -> bool {
    let (Some(before), Some(after)) = (before.strip_prefix("lines"), after.strip_prefix("lines"))
    else {
        return false;
    };
    let after: BTreeSet<_> = after.split_whitespace().collect();
    before.split_whitespace().all(|line| after.contains(line))
}

/// The state of every protected file. Generated Lean is left out, because `verify` compares it
/// with the features.
fn snapshot(root: &Path, verified: &Verified) -> BTreeMap<String, String> {
    let mut states = BTreeMap::from([(CONFIG.to_owned(), file_state(&root.join(CONFIG)))]);
    for (dir, _) in FEATURE_DIRS {
        for entry in fs::read_dir(root.join(dir)).into_iter().flatten().flatten() {
            let relative = Path::new(dir).join(entry.file_name());
            if super::lifecycle::is_feature(root, &relative)
                && let Some(name) = relative.to_str()
            {
                states.insert(name.to_owned(), feature_state(name, &entry.path()));
            }
        }
    }
    for path in &verified.files {
        if let Some(name) = path.to_str() {
            states.insert(name.replace('\\', "/"), file_state(&root.join(path)));
        }
    }
    let wrapper = root.join(WRAPPER_PATH);
    let mode = if is_executable(&wrapper) { "+x" } else { "" };
    states.insert(
        WRAPPER_PATH.into(),
        format!("{}{mode}", file_state(&wrapper)),
    );
    for name in HOOK_SETTINGS {
        states.insert(name.into(), hook_state(&root.join(name)));
    }
    states
}

/// The part of a settings file that decides whether the Bluffproof hooks run. Agents and users
/// edit the rest of these files, such as saved permissions, all the time.
fn hook_state(path: &Path) -> String {
    let settings = match read_regular(path) {
        Ok(bytes) => serde_json::from_slice::<Value>(&bytes).unwrap_or(Value::Null),
        Err(_) => Value::Object(serde_json::Map::new()),
    };
    if settings.is_null() {
        return UNREADABLE.into();
    }
    let mut managed = Vec::new();
    for key in ["hooks", "bluffproof"] {
        for (event, entries) in settings[key].as_object().into_iter().flatten() {
            for entry in entries.as_array().into_iter().flatten() {
                let hooks = entry["hooks"]
                    .as_array()
                    .map_or(std::slice::from_ref(entry), Vec::as_slice);
                for hook in hooks.iter().filter(|hook| is_managed_hook(hook)) {
                    managed.push(format!("{event} {} {hook}", entry["matcher"]));
                }
            }
        }
    }
    if settings["disableAllHooks"] == true {
        managed.push("disabled".into());
    }
    if managed.is_empty() {
        "none".into()
    } else {
        digest(managed.join("\n").as_bytes())
    }
}

/// The hook files that are what `bluffproof agents` writes, as after an upgrade.
fn installed_hooks(root: &Path) -> Vec<String> {
    let Ok(plan) = plan_install(root) else {
        return Vec::new();
    };
    let disabled = |path: &Path| {
        read_regular(path)
            .ok()
            .and_then(|bytes| serde_json::from_slice::<Value>(&bytes).ok())
            .is_some_and(|settings| settings["disableAllHooks"] == true)
    };
    plan.files
        .iter()
        .filter(|(path, changed, _)| {
            !changed && !disabled(path) && (*path != plan.wrapper || plan.executable)
        })
        .filter_map(|(path, _, _)| path.strip_prefix(root).ok()?.to_str())
        .map(str::to_owned)
        .collect()
}
