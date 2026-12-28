use std::ffi::OsStr;
use std::fs;
use std::os::unix::ffi::OsStrExt as _;
use std::path::Path;

use serde_json::{Value, json};

use crate::plan::compare_entry;
use crate::repository::{Repository, TreeKind, join, within};
use crate::spec_diff::{git_failure, records};
use crate::verify::parity_suites_exist;

use super::super::{
    WRAPPER_PATH, fingerprint, guard, ignored_path, session_baseline, stamp_matches,
};
use super::{Agent, Event, allow_output, session_key, spec_edits_approved};

fn is_continuing(agent: Agent, payload: &Value) -> bool {
    payload["stop_hook_active"].as_bool() == Some(true)
        || (agent == Agent::Antigravity
            && (payload["continuationActive"].as_bool() == Some(true)
                || payload["terminationReason"]
                    .as_str()
                    .is_some_and(|reason| reason != "NO_TOOL_CALL")))
}

fn emit_stop_block(agent: Agent, reason: &str, user: Option<String>) -> i32 {
    match agent {
        Agent::Claude => {
            let mut response = json!({"decision": "block", "reason": reason});
            if let Some(user) = user {
                response["systemMessage"] = json!(user);
            }
            println!("{response}");
            0
        }
        Agent::Antigravity => {
            println!("{}", json!({"decision": "continue", "reason": reason}));
            0
        }
        Agent::Codex => {
            eprintln!("{reason}");
            2
        }
    }
}

pub(super) fn stop(root: &Path, agent: Agent, payload: &Value) -> i32 {
    let continuing = is_continuing(agent, payload);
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
    emit_stop_block(agent, &reasons.join("\n\n"), user)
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
    let mut guard = guard::Guard::open(root, payload, key, spec_edits_approved(), true)?;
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
    let hooks_installed = root.join(WRAPPER_PATH).exists();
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

fn holds_commit_submodule(
    repository: &Repository,
    path: &[u8],
    oid: &str,
    is_input: &dyn Fn(&[u8]) -> bool,
    depth: usize,
) -> Result<bool, String> {
    const MAX_SUBMODULES: usize = 8;
    let top = repository.top.join(OsStr::from_bytes(path));
    let below = |inner: &[u8]| is_input(&join(path, inner));
    if depth >= MAX_SUBMODULES {
        return Ok(false);
    }
    if top.join(".git").symlink_metadata().is_ok() {
        holds_commit(&Repository { top }, oid, &below, depth + 1)
    } else {
        // Not checked out, which leaves an empty directory.
        Ok(fs::read_dir(&top).is_ok_and(|mut entries| entries.next().is_none()))
    }
}

/// Whether the files `is_input` accepts are those of `commit`, with nothing new beside them.
fn holds_commit(
    repository: &Repository,
    commit: &str,
    is_input: &dyn Fn(&[u8]) -> bool,
    depth: usize,
) -> Result<bool, String> {
    let tree = repository.tree_files(commit)?;
    for (path, entry) in tree.iter().filter(|(path, _)| is_input(path)) {
        let same = if entry.kind == TreeKind::Submodule {
            holds_commit_submodule(repository, path, &entry.oid, is_input, depth)?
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
