use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use serde_json::Value;

use crate::gherkin::compiler::{exists_or_symlink, has_generated_markers, protected_blocks};
use crate::gherkin::openspec;
use crate::verify::canonical_target;

use super::super::{SESSION, SESSION_LOCK, STAMP, WRAPPER_PATH, guard};
use super::shell_eval::ShellOp;
use super::{
    Agent, ENTRYPOINT_EDIT, GENERATED_EDIT, HOOK_EDIT, HookAction, WIRE_EDIT, allow,
    config_edit_decision, decision, direct_target, feature_edit_decision, feature_file_decision,
    string_at, tool_input,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Kind {
    Lean,
    Feature,
    Wire,
    Entrypoint,
    Hook,
    Config,
}

pub(super) struct ClassifiedTarget {
    pub(super) kind: Kind,
    pub(super) path: PathBuf,
    pub(super) lexical: PathBuf,
}

pub(super) fn lexical_path(path: &Path) -> PathBuf {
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

pub(super) fn literal_path_kind(root: &Path, path: &Path) -> Option<ClassifiedTarget> {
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

pub(super) fn direct_path_kind(root: &Path, cwd: &Path, name: &str) -> Option<ClassifiedTarget> {
    literal_path_kind(root, &cwd.join(name))
}

/// Matches without regard to case, because on a case-insensitive volume
/// `.claude/Settings.local.json` is `.claude/settings.local.json`. On a case-sensitive volume
/// this can deny a distinct file, which is the safe side.
pub(super) fn classify_path(root: &Path, relative: &Path) -> Option<Kind> {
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
        WRAPPER_PATH,
        ".claude/settings.json",
        ".claude/settings.local.json",
        ".codex/hooks.json",
        ".agents/hooks.json",
    ];
    const EXTRA_HOOK_EXACT: [&str; 6] = [
        "target/debug/bluffproof",
        "target/release/bluffproof",
        STAMP,
        "formal/.lake/bluffproof-session.json",
        SESSION,
        SESSION_LOCK,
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

pub(in crate::agents) fn is_feature(root: &Path, relative: &Path) -> bool {
    classify_path(root, relative) == Some(Kind::Feature)
}

pub(super) fn protected_lean(path: &Path) -> bool {
    fs::read_to_string(path).map_or_else(|_| exists_or_symlink(path), |s| has_generated_markers(&s))
}

/// The answer for a file tool that writes `target`, or `None` when it creates a file that needs
/// no approval.
pub(super) fn direct_edit_decision(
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

pub(super) fn can_delete_orphan_lean(root: &Path, target: &ClassifiedTarget) -> bool {
    let regular = |path: &Path| {
        fs::symlink_metadata(path)
            .is_ok_and(|meta| !meta.file_type().is_symlink() && meta.is_file())
    };
    regular(&target.lexical)
        && regular(&target.path)
        && !crate::gherkin::compiler::has_matching_feature_for_lean(root, &target.lexical)
        && !crate::gherkin::compiler::has_matching_feature_for_lean(root, &target.path)
}

pub(super) enum Verdict {
    Deny(&'static str),
    Feature,
    Config,
}

/// An unmodelled command that names the config could rewrite it, and the unsure setting must
/// not be able to approve its own change.
pub(super) fn mentions_config(command: &str) -> bool {
    command.to_lowercase().contains("bluffproof.toml")
}

pub(super) fn shell_verdict(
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

pub(super) fn is_patch_tool(name: &str) -> bool {
    matches!(name, "apply_patch" | "applypatch")
}

pub(super) fn is_apply_patch_payload(payload: &Value) -> bool {
    string_at(payload, &["tool_name", "toolName"]).is_some_and(is_patch_tool)
}

pub(super) fn extend_patch_kinds(kinds: &mut Vec<Kind>, root: &Path, cwd: &Path, patch: &str) {
    kinds.extend(
        patch_edits(patch)
            .iter()
            .filter_map(|edit| direct_path_kind(root, cwd, edit.name))
            .map(|target| target.kind),
    );
}

pub(super) fn native_patches(payload: &Value) -> Vec<&str> {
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

#[derive(Default)]
struct PatchParser<'a> {
    edits: Vec<PatchEdit<'a>>,
    in_patch: bool,
    in_update_section: bool,
    in_update_hunk: bool,
    active_update: Option<usize>,
}

impl<'a> PatchParser<'a> {
    fn step_outside_patch(&mut self, line: &'a str, trimmed: &str) {
        if trimmed == "*** Begin Patch" {
            self.in_patch = true;
        } else if let Some((operation, name)) = patch_header(line) {
            self.in_patch = true;
            self.in_update_section = operation == PatchOperation::Update;
            self.active_update = self.in_update_section.then_some(self.edits.len());
            self.edits.push(PatchEdit {
                operation,
                name,
                lines: Vec::new(),
            });
        }
    }

    fn step_in_hunk(&mut self, line: &'a str, trimmed: &str) -> bool {
        if line.is_empty() {
            if let Some(idx) = self.active_update {
                self.edits[idx].lines.push(" ");
            }
            return true;
        }
        if line.starts_with([' ', '+', '-']) || trimmed == "@@" || trimmed.starts_with("@@ ") {
            if let Some(idx) = self.active_update {
                self.edits[idx].lines.push(line);
            }
            return true;
        }
        if trimmed == "*** End of File" {
            if let Some(idx) = self.active_update {
                self.edits[idx].lines.push(line);
            }
            self.in_update_hunk = false;
            return true;
        }
        self.in_update_hunk = false;
        false
    }

    fn apply_header(&mut self, operation: PatchOperation, name: &'a str) {
        match operation {
            PatchOperation::Update => {
                self.in_update_section = true;
                self.in_update_hunk = false;
                self.active_update = Some(self.edits.len());
            }
            PatchOperation::Move => {}
            PatchOperation::Add | PatchOperation::Delete => {
                self.in_update_section = false;
                self.in_update_hunk = false;
                self.active_update = None;
            }
        }
        self.edits.push(PatchEdit {
            operation,
            name,
            lines: Vec::new(),
        });
    }

    fn step_body(&mut self, line: &'a str, trimmed: &str) {
        let allow_header = !(self.in_update_section && line.starts_with([' ', '+', '-']));
        if allow_header && let Some((operation, name)) = patch_header(line) {
            self.apply_header(operation, name);
        } else if self.in_update_section
            && let Some(idx) = self.active_update
        {
            if trimmed == "@@" || trimmed.starts_with("@@ ") {
                self.in_update_hunk = true;
            }
            self.edits[idx].lines.push(line);
        } else if let Some(edit) = self.edits.last_mut() {
            edit.lines.push(line);
        }
    }
}

fn patch_edits(patch: &str) -> Vec<PatchEdit<'_>> {
    let mut parser = PatchParser::default();
    for raw_line in patch.lines() {
        let line = raw_line.trim_end_matches('\r');
        let trimmed = line.trim();
        if !parser.in_patch {
            parser.step_outside_patch(line, trimmed);
            continue;
        }
        if is_end_patch_line(line, parser.in_update_section, parser.in_update_hunk) {
            parser.in_patch = false;
            parser.in_update_section = false;
            parser.in_update_hunk = false;
            parser.active_update = None;
            continue;
        }
        if parser.in_update_hunk && parser.step_in_hunk(line, trimmed) {
            continue;
        }
        parser.step_body(line, trimmed);
    }
    parser.edits
}

fn lean_patch_decision(
    root: &Path,
    agent: Agent,
    target: &ClassifiedTarget,
    edit: &PatchEdit<'_>,
    next: Option<&PatchEdit<'_>>,
    updated: &mut BTreeSet<PathBuf>,
) -> Option<HookAction> {
    let moves = next.is_some_and(|next| next.operation == PatchOperation::Move);
    if edit.operation == PatchOperation::Delete && !moves && can_delete_orphan_lean(root, target) {
        return None;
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
    None
}

fn other_patch_decision(
    root: &Path,
    agent: Agent,
    target: &ClassifiedTarget,
    operation: PatchOperation,
    approved: bool,
) -> Option<HookAction> {
    let op = match operation {
        PatchOperation::Delete => ShellOp::Remove,
        PatchOperation::Update | PatchOperation::Add | PatchOperation::Move => ShellOp::Write,
    };
    match shell_verdict(root, op, target, approved) {
        Some(Verdict::Deny(reason)) => Some(decision(agent, "deny", reason)),
        Some(Verdict::Feature) => Some(feature_edit_decision(agent)),
        Some(Verdict::Config) => Some(config_edit_decision(agent)),
        None => None,
    }
}

pub(super) fn patch_decision(
    root: &Path,
    cwd: &Path,
    agent: Agent,
    patch: &str,
    approved: bool,
) -> Option<HookAction> {
    let edits = patch_edits(patch);
    let mut updated = BTreeSet::new();
    for (index, edit) in edits.iter().enumerate() {
        let Some(target) = direct_path_kind(root, cwd, edit.name) else {
            continue;
        };
        let action = if target.kind == Kind::Lean && protected_lean(&target.path) {
            lean_patch_decision(
                root,
                agent,
                &target,
                edit,
                edits.get(index + 1),
                &mut updated,
            )
        } else {
            other_patch_decision(root, agent, &target, edit.operation, approved)
        };
        if action.is_some() {
            return action;
        }
    }
    None
}

fn seek_hunk_anchor<'a>(
    original: &[&'a str],
    offset: &mut usize,
    output: &mut Vec<&'a str>,
    line: &str,
    patch: &mut std::iter::Peekable<impl Iterator<Item = &'a str>>,
) -> Option<()> {
    if let Some(anchor) = line.strip_prefix("@@ ") {
        let found = original[*offset..]
            .iter()
            .position(|line| *line == anchor)?;
        output.extend_from_slice(&original[*offset..=*offset + found]);
        *offset += found + 1;
        patch.next();
    } else if line == "@@" {
        patch.next();
    }
    Some(())
}

fn collect_hunk_lines<'a>(
    patch: &mut std::iter::Peekable<impl Iterator<Item = &'a str>>,
) -> Option<(Vec<&'a str>, Vec<&'a str>, bool)> {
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
    Some((removed, added, at_eof))
}

fn apply_hunk<'a>(
    original: &[&'a str],
    offset: &mut usize,
    output: &mut Vec<&'a str>,
    removed: &[&'a str],
    added: Vec<&'a str>,
    at_eof: bool,
) -> Option<()> {
    let position = if at_eof {
        let start = original.len().checked_sub(removed.len())?;
        (start >= *offset && original[start..] == *removed).then_some(start)?
    } else if removed.is_empty() {
        original.len()
    } else {
        *offset
            + original[*offset..]
                .windows(removed.len())
                .position(|lines| lines == removed)?
    };
    output.extend_from_slice(&original[*offset..position]);
    output.extend(added);
    *offset = position + removed.len();
    Some(())
}

fn simulate_patch(source: &str, patch: &[&str]) -> Option<String> {
    let original: Vec<_> = source.lines().collect();
    let mut output = Vec::new();
    let mut offset = 0;
    let mut patch = patch.iter().copied().peekable();
    while let Some(line) = patch.peek().copied() {
        seek_hunk_anchor(&original, &mut offset, &mut output, line, &mut patch)?;
        let (removed, added, at_eof) = collect_hunk_lines(&mut patch)?;
        apply_hunk(&original, &mut offset, &mut output, &removed, added, at_eof)?;
    }
    output.extend_from_slice(&original[offset..]);
    let mut result = output.join("\n");
    result.push('\n');
    Some(result)
}
