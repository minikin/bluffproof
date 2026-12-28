use std::cell::Cell;
use std::collections::{HashSet, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};
use std::rc::Rc;

use crate::gherkin::compiler::exists_or_symlink;
use crate::gherkin::openspec;
use crate::verify::canonical_target;

use super::expand::{ExpandedWord, expand_shell_word};
use super::heredoc::{DATA_PROGRAMS, StdinSource, StdinTracker};
use super::paths::{
    ClassifiedTarget, Kind, Verdict, is_patch_tool, lexical_path, literal_path_kind,
    mentions_config, shell_verdict,
};
use super::shell_scan::{
    ShellAnalysis, ShellStmt, Word, assigned_vars, shell_program, shell_program_word_index,
    shell_statements, uses_var,
};
use super::{
    Agent, HookAction, config_edit_decision, decision, feature_edit_decision, unsure_decision,
};

/// Why a shell command may need a question rather than an answer.
#[derive(Default)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "each one is a separate doubt"
)]
pub(super) struct Doubt {
    /// It edits an existing feature spec.
    pub(super) feature: bool,
    /// It edits the configuration.
    pub(super) config: bool,
    /// The hook lost track of a path that may be protected, whatever the command mentions.
    pub(super) forced: bool,
    /// The command does something the hook does not model. It only matters when the command
    /// could reach a protected file.
    pub(super) gated: bool,
}

pub(super) struct ShellContext<'p> {
    pub(super) root: &'p Path,
    pub(super) cwd: &'p Path,
    pub(super) agent: Agent,
    pub(super) approved: bool,
}

/// Denies a proven write to a protected file, asks when the hook cannot tell, and allows the
/// rest.
pub(super) fn shell_decision(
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
        super::allow(agent)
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

type SeenKey<'w> = (PathBuf, bool, &'w str, ShellOp, (bool, bool, bool));

struct OperandEvalState<'a, 'w> {
    bases: BaseCache<'w>,
    assigned: &'a [&'a str],
    seen: HashSet<SeenKey<'w>>,
}

fn statement_operand_verdict<'w>(
    shell: &ShellContext<'_>,
    stmt: &ShellStmt,
    operand: &Operand<'w>,
    state: &mut OperandEvalState<'_, 'w>,
    walk_budget: &Cell<usize>,
    doubt: &mut Doubt,
) -> Option<&'static str> {
    let (dir, base_vars) = state
        .bases
        .dir(&stmt.dir, operand.bases.as_ref(), state.assigned);
    doubt.gated |= base_vars
        || std::iter::once(operand.raw)
            .chain(operand.sources.iter().copied())
            .any(|raw| uses_var(raw, state.assigned));
    let key = (
        stmt.dir.clone(),
        stmt.uncertain,
        operand.raw,
        operand.op,
        (operand.recursive, operand.soft, operand.literal),
    );
    if is_plain(operand) && !state.seen.insert(key) {
        return None;
    }
    let resolved = match dir {
        Some(dir) => resolve_operand(shell.root, &dir, stmt.uncertain, operand, walk_budget),
        None if operand.op == ShellOp::Unseen => Resolved::forced(),
        None => Resolved::unknown(),
    };
    operand_verdict(shell, operand, &resolved, doubt)
}

/// Why a statement is denied, or `None` after noting in `doubt` what may need a question.
fn statement_verdicts(
    shell: &ShellContext<'_>,
    analyzed: &ShellAnalysis<'_>,
    doubt: &mut Doubt,
) -> Option<&'static str> {
    let (root, approved) = (shell.root, shell.approved);
    let assigned = assigned_vars(&analyzed.statements);
    let mut state = OperandEvalState {
        bases: BaseCache::default(),
        assigned: &assigned,
        seen: HashSet::new(),
    };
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
        state.bases = BaseCache::default();
        for operand in shell_operands(&stmt.words) {
            if let Some(reason) = statement_operand_verdict(
                shell,
                stmt,
                &operand,
                &mut state,
                &analyzed.walk_budget,
                doubt,
            ) {
                return Some(reason);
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
pub(super) enum ShellOp {
    Write,
    Remove,
    /// Writes files whose names the hook cannot see under a directory, as `tar -x` and
    /// `git pull` do. Any protected file there may be created or replaced.
    Unseen,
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

const COMMIT_VALUE_OPTIONS: [&str; 12] = [
    "--message",
    "--file",
    "--reuse-message",
    "--reedit-message",
    "--template",
    "--author",
    "--date",
    "--fixup",
    "--squash",
    "--trailer",
    "--cleanup",
    "--pathspec-from-file",
];

fn short_cluster_skips_hooks(short: &str) -> (bool, bool) {
    let mut flags = short.chars().peekable();
    while let Some(flag) = flags.next() {
        if flag == 'n' {
            return (true, false);
        }
        if "mFCctSu".contains(flag) {
            return (false, "mFCct".contains(flag) && flags.peek().is_none());
        }
    }
    (false, false)
}

fn commit_skips_hooks(args: &[Word]) -> bool {
    let mut skip_value = false;
    for arg in args.iter().take_while(|word| !word.is_redirection()) {
        let text = arg.text.as_str();
        if std::mem::take(&mut skip_value) {
            continue;
        }
        if text == "--" {
            break;
        }
        if text == "--no-verify" {
            return true;
        }
        if COMMIT_VALUE_OPTIONS.contains(&text) {
            skip_value = true;
        } else if !text.starts_with("--")
            && let Some(short) = text.strip_prefix('-')
        {
            let (skips, next_is_value) = short_cluster_skips_hooks(short);
            if skips {
                return true;
            }
            skip_value = next_is_value;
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

/// A path a statement writes or removes.
pub(super) struct Operand<'w> {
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

fn rsync_is_blind(args: &[Word], sources: &[&str], recursive: bool) -> bool {
    sources.iter().any(|raw| remote_path(raw))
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
        })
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
    if rsync_is_blind(args, &sources, recursive) {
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
    pending: VecDeque<char>,
}

const TAR_NOOP_LONG_FLAGS: [&str; 38] = [
    "gzip",
    "gunzip",
    "ungzip",
    "bzip2",
    "xz",
    "zstd",
    "lzma",
    "lzip",
    "lzop",
    "compress",
    "uncompress",
    "auto-compress",
    "verbose",
    "totals",
    "dereference",
    "hard-dereference",
    "sparse",
    "numeric-owner",
    "no-recursion",
    "recursion",
    "one-file-system",
    "exclude-vcs",
    "exclude-caches",
    "exclude-backups",
    "ignore-failed-read",
    "null",
    "verify",
    "wildcards",
    "keep-old-files",
    "skip-old-files",
    "overwrite",
    "preserve-permissions",
    "same-permissions",
    "same-owner",
    "no-same-owner",
    "no-same-permissions",
    "absolute-names",
    "absolute-paths",
];

const TAR_LONG_LETTERS: &[(&str, char)] = &[
    ("extract", 'x'),
    ("get", 'x'),
    ("create", 'c'),
    ("append", 'r'),
    ("update", 'u'),
    ("catenate", 'A'),
    ("concatenate", 'A'),
    ("delete", 'd'),
    ("list", 't'),
    ("file", 'f'),
    ("directory", 'C'),
];

fn tar_long_letter(name: &str) -> Option<char> {
    TAR_LONG_LETTERS
        .iter()
        .find_map(|&(long, letter)| (long == name).then_some(letter))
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
        let key = name.split('=').next().unwrap_or("");
        match key {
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
            _ if TAR_NOOP_LONG_FLAGS.contains(&key) => return true,
            _ => {}
        }
        let Some(letter) = tar_long_letter(key) else {
            return false;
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

    fn apply_long_flag(&mut self, name: &str) -> bool {
        match name {
            "extract" => self.flag('i'),
            "create" => self.flag('o'),
            "pass-through" => self.flag('p'),
            "list" => self.flag('t'),
            "rename" => self.flag('r'),
            "to-stdout" => self.no_files = true,
            "no-absolute-filenames" => self.relative_names = true,
            "insecure" => self.any_name = true,
            _ => return false,
        }
        true
    }

    fn long_option(&mut self, word: &'w Word, name: &str) {
        let (name, attached) = match name.split_once('=') {
            Some((name, _)) => (name, attached_value(word, &format!("--{name}="))),
            None => (name, None),
        };
        if self.apply_long_flag(name) {
            return;
        }
        let letter = match name {
            "file" => 'F',
            "directory" => 'D',
            // Options whose values the hook does not read.
            "pattern-file" | "format" | "message" | "owner" | "io-size" | "block-size"
            | "rsh-command" => 'E',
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
    pending: VecDeque<char>,
}

fn jar_long_mode(name: &str) -> Option<char> {
    Some(match name {
        "create" => 'c',
        "update" => 'u',
        "extract" => 'x',
        "list" => 't',
        "describe-module" => 'd',
        _ => return None,
    })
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
        if let Some(mode) = jar_long_mode(name) {
            self.mode = Some(mode);
        } else if let Some(&(_, letter)) =
            Self::LONG_VALUES.iter().find(|(known, _)| *known == name)
        {
            match attached {
                Some(value) => self.value(letter, value, None),
                None => self.pending.push_back(letter),
            }
        } else if !Self::LONG_FLAGS.contains(&name) {
            self.unsure = true;
        }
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

fn git_config_writes(args: &[Word]) -> bool {
    !args.iter().any(|arg| {
        let text = arg.as_str();
        text.starts_with("--get") || matches!(text, "--list" | "-l" | "get" | "list")
    })
}

fn git_restore_operands<'w>(args: &'w [Word], out: &mut Vec<Operand<'w>>) {
    let flag = |names: &[&str]| args.iter().any(|arg| names.contains(&arg.as_str()));
    let index_only = flag(&["--staged", "-S"]) && !flag(&["--worktree", "-W"]);
    if args
        .iter()
        .any(|arg| arg.as_str().starts_with("--pathspec-from-file"))
    {
        out.push(Operand::opaque("."));
    } else if !index_only {
        let (before, after) = split_at_dashdash(args, &["-s", "--source", "--conflict"]);
        paths(ShellOp::Write, &before, out);
        paths(ShellOp::Write, &after, out);
    }
}

fn git_stash_operands<'w>(args: &'w [Word], out: &mut Vec<Operand<'w>>) {
    let action = non_options(args, &["-m", "--message"]);
    let keeps_tree = action.first().is_some_and(|action| {
        matches!(
            action.as_str(),
            "list" | "show" | "create" | "store" | "drop" | "clear"
        )
    });
    if !keeps_tree {
        out.push(Operand::opaque("."));
    }
}

fn git_clean_operands<'w>(args: &'w [Word], out: &mut Vec<Operand<'w>>) {
    if has_flag(args, &['n'], "--dry-run") {
        return;
    }
    let pathspecs = non_options(args, &["-e", "--exclude"]);
    if pathspecs.is_empty() {
        out.push(Operand::opaque("."));
    } else {
        out.extend(pathspecs.iter().map(|word| {
            Operand::new(ShellOp::Remove, word.raw_str())
                .recursive(true)
                .soft()
        }));
    }
}

fn git_tree_subcommand_operands<'w>(
    sub: &str,
    args: &'w [Word],
    out: &mut Vec<Operand<'w>>,
) -> bool {
    match sub {
        "checkout" => git_checkout_operands(args, out),
        "switch" => git_switch_operands(args, out),
        "checkout-index" => git_checkout_index_operands(args, out),
        "worktree" => git_worktree_operands(args, out),
        "clone" => git_clone_operands(args, out),
        "restore" => git_restore_operands(args, out),
        "stash" => git_stash_operands(args, out),
        "clean" => git_clean_operands(args, out),
        _ => return false,
    }
    true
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
    if git_tree_subcommand_operands(sub, args, out) {
        return;
    }
    let tree = |out: &mut Vec<Operand<'w>>| out.push(Operand::opaque("."));
    match sub {
        _ if GIT_SAFE.contains(&sub) => {}
        "config" if git_config_writes(args) => tree(out),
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
        "config" | "rm" | "reset" | "read-tree" => {}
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

struct DownloadSpec {
    value_letters: &'static str,
    write_letters: &'static str,
    document: char,
    write_long: &'static [&'static str],
    document_long: &'static str,
    remote_long: &'static [&'static str],
    is_curl: bool,
}

fn download_spec(program: &str) -> DownloadSpec {
    if program == "curl" {
        DownloadSpec {
            value_letters: "AbcCdDeEFhHKmoPQrtTuUwxXyYz",
            write_letters: "ocD",
            document: 'o',
            write_long: &["--output", "--cookie-jar", "--dump-header"],
            document_long: "--output",
            remote_long: &[
                "--remote-name",
                "--remote-name-all",
                "--remote-header-name",
                "--output-dir",
            ],
            is_curl: true,
        }
    } else {
        DownloadSpec {
            value_letters: "oaeiBtOTwQPUlARDXI",
            write_letters: "Ooa",
            document: 'O',
            write_long: &["--output-document", "--output-file", "--append-output"],
            document_long: "--output-document",
            remote_long: &["--directory-prefix"],
            is_curl: false,
        }
    }
}

fn parse_download_long<'w>(
    spec: &DownloadSpec,
    word: &'w Word,
    words: &mut std::slice::Iter<'w, Word>,
    download: &mut Download<'w>,
    named_document: &mut bool,
) {
    let text = word.as_str();
    let (name, value) = text.split_once('=').map_or((text, None), |(name, _)| {
        (name, attached_value(word, &format!("{name}=")))
    });
    download.remote_named |= spec.remote_long.contains(&name);
    if spec.write_long.contains(&name) {
        *named_document |= name == spec.document_long;
        download
            .files
            .extend(value.or_else(|| words.next().map(Word::raw_str)));
    }
}

fn parse_download_short<'w>(
    spec: &DownloadSpec,
    word: &'w Word,
    cluster: &str,
    words: &mut std::slice::Iter<'w, Word>,
    download: &mut Download<'w>,
    named_document: &mut bool,
) {
    let text = word.as_str();
    for (at, letter) in cluster.char_indices() {
        download.remote_named |= spec.is_curl && matches!(letter, 'O' | 'J');
        if !spec.value_letters.contains(letter) {
            continue;
        }
        let end = at + letter.len_utf8();
        let value = if end == cluster.len() {
            words.next().map(Word::raw_str)
        } else {
            Some(short_value(word, &text[..=end]))
        };
        if spec.write_letters.contains(letter) {
            *named_document |= letter == spec.document;
            download.files.extend(value);
        }
        break;
    }
}

/// Reads `curl` and `wget` options, including clusters such as `-sSo FILE` and attached values
/// such as `-oFILE`.
fn parse_download<'w>(program: &str, args: &'w [Word]) -> Download<'w> {
    let spec = download_spec(program);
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
            parse_download_long(&spec, word, &mut words, &mut download, &mut named_document);
        } else if let Some(cluster) = text.strip_prefix('-') {
            parse_download_short(
                &spec,
                word,
                cluster,
                &mut words,
                &mut download,
                &mut named_document,
            );
        }
    }
    download.remote_named |= !spec.is_curl && !named_document;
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

fn chmod_operands<'w>(args: &'w [Word], out: &mut Vec<Operand<'w>>) {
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
                let mut operand = Operand::new(ShellOp::Write, word.raw_str()).recursive(recursive);
                operand.soft = recursive;
                operand
            }),
    );
}

fn archive_or_copy_operands<'w>(
    program: &str,
    args: &'w [Word],
    out: &mut Vec<Operand<'w>>,
) -> bool {
    match program {
        "cp" | "install" | "ln" | "mv" => copy_operands(program, args, out),
        "ditto" => ditto_operands(args, out),
        "rsync" => rsync_operands(args, out),
        "tar" | "gtar" | "bsdtar" => tar_operands(args, out),
        "unzip" => unzip_operands(args, out),
        "7z" | "7za" | "7zr" | "7zz" => sevenzip_operands(args, out),
        "jar" => jar_operands(args, out),
        "cpio" | "bsdcpio" => cpio_operands(args, out),
        "patch" | "gpatch" => patch_operands(args, out),
        "gzip" | "gunzip" | "pigz" | "unpigz" => {
            let program = if program == "unpigz" {
                "gunzip"
            } else {
                program
            };
            gzip_operands(program, args, out);
        }
        _ => return false,
    }
    true
}

pub(super) fn shell_operands(words: &[Word]) -> Vec<Operand<'_>> {
    let mut out: Vec<Operand<'_>> = words
        .windows(2)
        .filter(|pair| pair[0].is_redirection() && pair[0].text == ">" && !pair[1].is_redirection())
        .map(|pair| Operand::new(ShellOp::Write, pair[1].raw_str()))
        .collect();
    let (program, args) = shell_program(words);
    if archive_or_copy_operands(program, args, &mut out) {
        return out;
    }
    match program {
        "rm" | "unlink" | "shred" => {
            let recursive = has_flag(args, &['r', 'R'], "--recursive");
            out.extend(
                non_options(args, &["-n", "-s", "--iterations"])
                    .into_iter()
                    .map(|word| Operand::new(ShellOp::Remove, word.raw_str()).recursive(recursive)),
            );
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
        "chmod" | "chown" | "chgrp" => chmod_operands(args, &mut out),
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

fn env_splits_string(words: &[Word]) -> bool {
    words
        .iter()
        .any(|word| word.as_str().rsplit('/').next() == Some("env"))
        && words
            .iter()
            .any(|word| word.as_str() == "-S" || word.as_str().starts_with("--split-string"))
}

fn find_mutates(args: &[Word]) -> bool {
    args.iter().any(|arg| {
        matches!(
            arg.as_str(),
            "-delete" | "-exec" | "-execdir" | "-ok" | "-okdir" | "-fprint" | "-fprintf" | "-fls"
        )
    })
}

fn is_unmodelled_command(program: &str, env: &[Word], args: &[Word]) -> bool {
    match program {
        "eval" | "xargs" | "source" | "." | "parallel" => true,
        "python" | "python3" | "node" | "ruby" | "perl" | "awk" | "deno" | "bun" | "php" => {
            args.iter().any(|arg| inline_script_writes(arg.as_str()))
        }
        "bash" | "sh" | "zsh" | "dash" | "ksh" | "fish" => has_flag(args, &['c'], "-c"),
        "git" => git_runs_configured_code(env, args),
        "curl" | "wget" => parse_download(program, args).remote_named,
        "find" => find_mutates(args),
        _ => false,
    }
}

/// Commands whose effect on files the hook does not read: code passed as a string, files run as
/// scripts, programs that take their targets from input, and programs named by an expansion.
pub(super) fn unmodelled_program(words: &[Word]) -> bool {
    let splits_string = env_splits_string(words);
    let Some(index) = shell_program_word_index(words) else {
        return splits_string;
    };
    let word = &words[index];
    let program = word.text.rsplit('/').next().unwrap_or("");
    let raw = word.raw_str();
    let brace_expanded = raw.contains('{') && (raw.contains(',') || raw.contains(".."));
    splits_string
        || brace_expanded
        || raw.contains(['$', '`'])
        || is_unmodelled_command(program, &words[..index], &words[index + 1..])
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

pub(super) const INTERPRETERS: [&str; 10] = [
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
pub(super) fn words_after_heredoc_op(rest: &str) -> Vec<Word> {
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
pub(super) struct InterpreterRun {
    /// The interpreter reads its program from stdin, so input fed to it there is the program.
    pub(super) stdin_program: bool,
    /// An option such as `ruby -C dir` or `perl -xdir` changes the working directory before the
    /// program runs, so its relative paths start somewhere the hook does not follow.
    pub(super) moves_dir: bool,
}

/// Reads an interpreter's options and operand. It reads its program from stdin when no script
/// operand is named, or the operand is `-` or a stdin device such as `/dev/stdin`. Code given in
/// an option such as `-c`, a module such as `python3 -m`, or a named script makes stdin plain
/// input. Words after the operand are the program's own arguments.
pub(super) fn interpreter_run(program: &str, before: &[Word], after: &[Word]) -> InterpreterRun {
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

enum ClusterStep {
    Done(OptionWord),
    Break,
    Advance(usize),
}

fn perl_zero_or_debug_skip(letter: char, rest: &str) -> Option<usize> {
    let digits = |s: &str| s.trim_start_matches(|c: char| c.is_ascii_digit()).len();
    match letter {
        '0' => Some(match rest.strip_prefix(['x', 'X']) {
            Some(hex) => {
                rest.len()
                    - hex
                        .trim_start_matches(|c: char| c.is_ascii_hexdigit())
                        .len()
            }
            None => rest.len() - digits(rest),
        }),
        'd' => {
            let module = rest.strip_prefix('t').unwrap_or(rest);
            (!module.starts_with([':', '='])).then_some(rest.len() - module.len())
        }
        _ => None,
    }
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

    fn cluster_letter_step(self, letter: char, rest: &str, moves_dir: &mut bool) -> ClusterStep {
        use StdinInterpreter::{Node, Perl, Python, Ruby};
        let digits = |s: &str| s.trim_start_matches(|c: char| c.is_ascii_digit()).len();
        match (self, letter) {
            (Python, 'c' | 'm') | (Node, 'e' | 'p') | (Ruby, 'e') | (Perl, 'e' | 'E') => {
                ClusterStep::Done(OptionWord::Code)
            }
            (Python, 'W' | 'X')
            | (Node, 'r' | 'C')
            | (Ruby, 'I' | 'r' | 'E' | 'C' | 'X')
            | (Perl, 'I') => ClusterStep::Done(OptionWord::Switches {
                takes_next: rest.is_empty(),
                moves_dir: *moves_dir || matches!((self, letter), (Ruby, 'C' | 'X')),
            }),
            (Ruby | Perl, 'x') => {
                *moves_dir |= !rest.is_empty();
                ClusterStep::Break
            }
            (Ruby, 'F' | 'i') | (Perl, 'M' | 'm' | 'i' | 'C' | 'F' | 'D') => ClusterStep::Break,
            (Ruby, 'W') | (Perl, 'V') if rest.starts_with(':') => ClusterStep::Break,
            (Ruby, 'K') => ClusterStep::Advance(rest.chars().next().map_or(0, char::len_utf8)),
            (Ruby, '0' | 'T' | 'W') | (Perl, 'l') => {
                ClusterStep::Advance(rest.len() - digits(rest))
            }
            (Perl, '0' | 'd') => perl_zero_or_debug_skip(letter, rest)
                .map_or(ClusterStep::Break, ClusterStep::Advance),
            _ => ClusterStep::Advance(0),
        }
    }

    /// Reads a short option cluster letter by letter. An option with a value takes the rest of
    /// the cluster, so `perl -MFile::Copy` loads a module and `ruby -Ke` sets an encoding, while
    /// `perl -le` and `perl -de` still give code with `-e`, since `-l` and `-d` only take digits
    /// or a `:module`. `ruby -C`/`-X` and an attached `-x` directory for ruby or perl change the
    /// working directory.
    fn short_cluster(self, cluster: &str) -> OptionWord {
        let mut rest = cluster;
        let mut moves_dir = false;
        while let Some(letter) = rest.chars().next() {
            rest = &rest[letter.len_utf8()..];
            match self.cluster_letter_step(letter, rest, &mut moves_dir) {
                ClusterStep::Done(result) => return result,
                ClusterStep::Break => break,
                ClusterStep::Advance(skip) => rest = &rest[skip..],
            }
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

/// What the hook found about an operand.
#[derive(Default)]
pub(super) struct Resolved {
    pub(super) targets: Vec<ClassifiedTarget>,
    /// The targets come from a looser match than the shell's, such as a bracket glob read as `?`.
    pub(super) approximate: bool,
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

fn resolve_uncertain_relative(root: &Path, raw: &str, expanded: &ExpandedWord) -> Resolved {
    let text = &expanded.text;
    let names_project = root
        .file_name()
        .is_some_and(|name| Path::new(text).iter().any(|part| part == name));
    let suspicious = mentions_protected(raw)
        || names_project
        || expanded.flags.wildcard
        || expanded.flags.complex
        || expanded.flags.unresolved
        || matches!(text.as_str(), "" | "." | "..");
    if suspicious {
        Resolved::forced()
    } else {
        Resolved::default()
    }
}

pub(super) fn resolve_operand(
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
    let text = &expanded.text;
    if uncertain && !Path::new(text).is_absolute() {
        return resolve_uncertain_relative(root, operand.raw, &expanded);
    }
    if expanded.flags.unresolved {
        return Resolved::unknown();
    }
    if text.is_empty() {
        return Resolved::default();
    }
    if expanded.flags.wildcard || expanded.flags.complex {
        let glob = Glob {
            text,
            widened: expanded.flags.complex,
            recursive: operand.recursive,
        };
        return resolve_glob(root, dir, &glob, budget);
    }
    resolve_path(root, dir, &dir.join(text), operand, budget)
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

fn landings_cp(operand: &Operand<'_>, text: &str, dest: &Path) -> Vec<PathBuf> {
    let contents = text == "." || text.ends_with("/.");
    if contents || !dest.is_dir() {
        return vec![dest.to_path_buf()];
    }
    let slash = text.ends_with('/');
    let named = Path::new(text).file_name().map(|name| dest.join(name));
    // BSD `cp -R src/ dst` copies the contents, GNU copies by name, so both count.
    named
        .into_iter()
        .chain((slash && operand.recursive).then(|| dest.to_path_buf()))
        .collect()
}

fn landings_rsync(operand: &Operand<'_>, text: &str, source: &Path, dest: &Path) -> Vec<PathBuf> {
    if text.ends_with('/')
        || text == "."
        || text.ends_with("/.")
        || (!source.is_dir() && !dest.is_dir() && !operand.raw.ends_with('/'))
    {
        vec![dest.to_path_buf()]
    } else {
        Path::new(text)
            .file_name()
            .map(|name| dest.join(name))
            .into_iter()
            .collect()
    }
}

fn landings_ditto(operand: &Operand<'_>, text: &str, source: &Path, dest: &Path) -> Vec<PathBuf> {
    if operand.sources.len() == 1 && (source.is_dir() || unlisted(source)) {
        vec![dest.to_path_buf()]
    } else if dest.is_dir() {
        Path::new(text)
            .file_name()
            .map(|name| dest.join(name))
            .into_iter()
            .collect()
    } else {
        vec![dest.to_path_buf()]
    }
}

/// Where a copy puts one source under `dest`, by the program's layout.
fn landings(operand: &Operand<'_>, text: &str, source: &Path, dest: &Path) -> Vec<PathBuf> {
    match operand.layout {
        Layout::Cp => landings_cp(operand, text, dest),
        Layout::Rsync => landings_rsync(operand, text, source, dest),
        Layout::Ditto => landings_ditto(operand, text, source, dest),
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

pub(super) fn resolve_literal(
    root: &Path,
    dir: &Path,
    name: &str,
    budget: &Cell<usize>,
) -> Resolved {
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

pub(super) fn script_paths(script: &str) -> impl Iterator<Item = &str> {
    script.split(|ch: char| ch.is_whitespace() || "'\"(),[]{:".contains(ch))
}

pub(super) fn inline_script_writes(script: &str) -> bool {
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
pub(super) const MAX_OPERAND_WALK_ENTRIES: usize = 20_000;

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

pub(super) fn extend_shell_kinds(kinds: &mut Vec<Kind>, root: &Path, analyzed: &ShellAnalysis<'_>) {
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

#[cfg(test)]
mod tests {
    use super::super::shell_scan::{RedirectFd, WordRole};
    use super::{OptionWord, StdinInterpreter, Word, edit_in_place_operands, tar_long_letter};

    fn words(items: &[&str]) -> Vec<Word> {
        items
            .iter()
            .map(|s| Word {
                text: (*s).to_owned(),
                raw: (*s).to_owned(),
                role: WordRole::Bare,
                redirect: RedirectFd::default(),
            })
            .collect()
    }

    #[test]
    fn tar_long_letter_maps_known_and_unknown_options() {
        assert_eq!(tar_long_letter("extract"), Some('x'));
        assert_eq!(tar_long_letter("concatenate"), Some('A'));
        assert_eq!(tar_long_letter("directory"), Some('C'));
        assert_eq!(tar_long_letter("unknown"), None);
    }

    #[test]
    fn edit_in_place_operands_covers_sed_perl_ruby_awk_and_readonly() {
        let mut out = Vec::new();
        let sed_args = words(&["--in-place=.bak", "-e", "s/a/b/", "file.txt"]);
        edit_in_place_operands("sed", &sed_args, &mut out);
        assert_eq!(out.len(), 1);

        out.clear();
        let perl_args = words(&["-i", "-e", "s/a/b/", "file.txt"]);
        edit_in_place_operands("perl", &perl_args, &mut out);
        assert_eq!(out.len(), 1);

        out.clear();
        let ruby_args = words(&["-i", "-e", "gsub", "file.txt"]);
        edit_in_place_operands("ruby", &ruby_args, &mut out);
        assert_eq!(out.len(), 1);

        out.clear();
        let awk_args = words(&["-i", "inplace", "-f", "prog.awk", "file.txt"]);
        edit_in_place_operands("gawk", &awk_args, &mut out);
        assert_eq!(out.len(), 1);

        out.clear();
        let readonly = words(&["-e", "s/a/b/", "file.txt"]);
        edit_in_place_operands("sed", &readonly, &mut out);
        assert!(out.is_empty());
    }

    #[test]
    fn stdin_interpreter_option_handles_long_and_short_forms() {
        assert!(matches!(
            StdinInterpreter::Node.option("--eval"),
            OptionWord::Code
        ));
        assert!(matches!(
            StdinInterpreter::Node.option("--print=1"),
            OptionWord::Code
        ));
        assert!(matches!(
            StdinInterpreter::Node.option("--require"),
            OptionWord::Switches {
                takes_next: true,
                moves_dir: false
            }
        ));
        assert!(matches!(
            StdinInterpreter::Node.option("--require=mod"),
            OptionWord::Switches {
                takes_next: false,
                moves_dir: false
            }
        ));
        assert!(matches!(
            StdinInterpreter::Python.option("--check-hash-based-pycs"),
            OptionWord::Switches {
                takes_next: true,
                moves_dir: false
            }
        ));
        assert!(matches!(
            StdinInterpreter::Ruby.option("--verbose"),
            OptionWord::Switches {
                takes_next: false,
                moves_dir: false
            }
        ));
        assert!(matches!(
            StdinInterpreter::Perl.option("-E"),
            OptionWord::Code
        ));
    }
}
