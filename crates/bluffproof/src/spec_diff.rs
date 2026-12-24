//! `bluffproof diff`: which specs, theorem statements and verification settings changed since the
//! merge base, and which of the base's later changes this version lacks. It compares text for a
//! human reviewer and does not judge meaning. A comparison that cannot be made is an error, never
//! an empty report.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::ffi::OsStr;
use std::fmt::Write as _;
use std::fs;
use std::io::{Read as _, Write as _};
use std::os::unix::ffi::OsStrExt as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::rc::Rc;
use std::str::FromStr;

use serde::Serialize;

use crate::config::{Capabilities, Config, OpenSpecConfig};
use crate::diagnostics::Code;
use crate::digest::{Algorithm, object_id};
use crate::gherkin::openspec::{self, Capability, Tree};
use crate::gherkin::ranges::{DeclaredRange, NumberRange};
use crate::gherkin::{self, FeatureSpec};
use crate::lean_audit::{self, LeanText};
use crate::repository::{
    Layout, MAX_CONTENT_BYTES, Node, NodeKind, ReadFile, RepoPath, Repository, Start, TreeEntry,
    TreeKind, Visit, algorithm, file_name, join, parent, within, within_any_case,
};

const SCHEMA_VERSION: u32 = 1;
const DISCLAIMER: &str = "This compares text and flags changes for a human to review. It does not judge what a change means.";
/// Leaves room for the verification report in a 65,536-character GitHub comment.
const MAX_GITHUB_BYTES: usize = 20_000;
const MAX_NAME_CHARS: usize = 160;
const MAX_TEXT_CHARS: usize = 300;
const MAX_SUBMODULE_DEPTH: usize = 5;
const OUTDATED: &str = "This version does not contain the latest commits of the base. They change nothing that is compared here, but it can lack other files, such as fixes to the implementation.";
const BEHIND: &str = "The base has changes that this version lacks. A merge brings them in. Using this version as it is, for example an older checkout, drops them.";

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum DiffFormat {
    #[default]
    Human,
    Json,
    Github,
}

impl FromStr for DiffFormat {
    type Err = String;

    fn from_str(value: &str) -> Result<Self, String> {
        match value {
            "human" => Ok(Self::Human),
            "json" => Ok(Self::Json),
            "github" => Ok(Self::Github),
            other => Err(format!(
                "unknown diff format '{other}' (expected human, json, or github)"
            )),
        }
    }
}

#[derive(Debug, Default)]
pub(crate) struct DiffOptions {
    pub(crate) base: String,
    pub(crate) head: Option<String>,
    pub(crate) config: Option<PathBuf>,
    pub(crate) format: DiffFormat,
    pub(crate) fail_on_weakening: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "lowercase")]
enum Class {
    /// Something that was checked is gone or reads differently.
    Weakening,
    /// A change this comparison cannot place, such as an edited Lean definition.
    Other,
    Addition,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "lowercase")]
enum Action {
    Removed,
    Changed,
    Added,
}

impl Action {
    fn label(self) -> &'static str {
        match self {
            Self::Removed => "Removed",
            Self::Changed => "Changed",
            Self::Added => "Added",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
struct Change {
    class: Class,
    action: Action,
    kind: &'static str,
    path: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    name: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    before: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    after: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    detail: Option<String>,
    /// Why a file was compared as a whole. It can quote the file.
    #[serde(skip_serializing_if = "Option::is_none")]
    error: Option<String>,
}

impl Change {
    fn file(class: Class, action: Action, kind: &'static str, path: &str) -> Self {
        Self {
            class,
            action,
            kind,
            path: path.to_owned(),
            name: None,
            before: None,
            after: None,
            detail: None,
            error: None,
        }
    }

    fn named(mut self, name: &str) -> Self {
        self.name = Some(name.to_owned());
        self
    }

    fn texts(mut self, before: Option<&str>, after: Option<&str>) -> Self {
        let present = |text: Option<&str>| text.filter(|text| !text.is_empty()).map(str::to_owned);
        self.before = present(before);
        self.after = present(after);
        self
    }

    fn because(mut self, detail: impl Into<String>) -> Self {
        self.detail = Some(detail.into());
        self
    }
}

/// A remark on the whole comparison. What it quotes from the repository stays apart from the
/// text, because each format has its own way to show untrusted text.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Note {
    text: String,
    quoted: Option<String>,
}

impl Note {
    fn new(text: impl Into<String>) -> Self {
        Self {
            text: text.into(),
            quoted: None,
        }
    }

    fn quoting(text: impl Into<String>, quoted: &str) -> Self {
        Self {
            text: text.into(),
            quoted: Some(quoted.to_owned()),
        }
    }

    fn render(&self, quote: impl Fn(&str) -> String) -> String {
        match &self.quoted {
            None => self.text.clone(),
            Some(quoted) => format!("{} {}", self.text, quote(&clip(quoted, MAX_TEXT_CHARS))),
        }
    }
}

impl Serialize for Note {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match &self.quoted {
            None => serializer.serialize_str(&self.text),
            Some(quoted) => serializer.collect_str(&format_args!("{} {quoted}", self.text)),
        }
    }
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
struct Revision {
    #[serde(rename = "ref")]
    name: Option<String>,
    commit: String,
    working_tree: bool,
}

#[derive(Debug, Serialize)]
struct Summary {
    weakening: usize,
    other: usize,
    addition: usize,
    behind: usize,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
struct DiffReport {
    schema_version: u32,
    status: &'static str,
    base: Revision,
    head: Revision,
    merge_bases: Vec<String>,
    summary: Summary,
    changes: Vec<Change>,
    /// Changes the base has since the merge base and the compared version lacks. They are not
    /// changes of this version, but it would drop them if it replaced the base.
    behind: Vec<Change>,
    notes: Vec<Note>,
    disclaimer: &'static str,
}

/// Exits 0, 14 for a weakening under `--fail-on-weakening`, and 2 when the comparison failed.
pub(crate) fn run_diff(cwd: &Path, root: &Path, options: &DiffOptions) -> i32 {
    let (text, code) = match compare(cwd, root, options) {
        Ok(report) => {
            let text = match options.format {
                DiffFormat::Human => render_human(&report),
                DiffFormat::Json => json_text(&report),
                DiffFormat::Github => render_github(&report),
            };
            let blocked = options.fail_on_weakening && report.summary.weakening > 0;
            let code = if blocked {
                Code::Weakening.exit_code()
            } else {
                0
            };
            (text, code)
        }
        Err(message) => {
            eprintln!("error: {message}");
            if options.format != DiffFormat::Json {
                return 2;
            }
            let failure = serde_json::json!({
                "schemaVersion": SCHEMA_VERSION,
                "status": "unavailable",
                "error": message,
            });
            (json_text(&failure), 2)
        }
    };
    print!("{text}");
    code
}

pub(crate) fn json_text(value: &impl Serialize) -> String {
    serde_json::to_string_pretty(value).map_or_else(
        |err| format!("{{\"error\": \"{err}\"}}\n"),
        |text| text + "\n",
    )
}

fn compare(cwd: &Path, root: &Path, options: &DiffOptions) -> Result<DiffReport, String> {
    let (repository, package) = Repository::find(root)
        .map_err(|err| format!("bluffproof diff needs a Git working tree. {err}"))?;
    let base = repository.commit("--base", &options.base)?;
    let head_name = options.head.as_deref();
    let head = repository.commit("--head", head_name.unwrap_or("HEAD"))?;
    let merge_bases = repository.merge_bases(&options.base, &base, &head)?;

    let mut sides = Sides::read(
        (&repository, &package),
        cwd,
        options,
        (&merge_bases, &base, &head),
    )?;
    sides.check_extra_config(&merge_bases)?;
    let (changes, behind) = sides.compare(root, &merge_bases, &base)?;
    let mut notes = sides.notes;
    if merge_bases.len() > 1 {
        notes.push(Note::new(
            "The history has several merge bases. Changes against each of them are listed.",
        ));
    }
    if !behind.is_empty() {
        notes.push(Note::new(BEHIND));
    } else if merge_bases != [base.clone()] {
        notes.push(Note::new(OUTDATED));
    }
    Ok(DiffReport {
        schema_version: SCHEMA_VERSION,
        status: match (changes.is_empty(), behind.is_empty()) {
            (false, _) => "changed",
            (true, false) => "behind",
            (true, true) => "unchanged",
        },
        summary: Summary::new(&changes, behind.len()),
        base: Revision {
            name: Some(options.base.clone()),
            commit: base,
            working_tree: false,
        },
        head: Revision {
            name: options.head.clone(),
            commit: head,
            working_tree: options.head.is_none(),
        },
        merge_bases,
        changes: changes.into_iter().collect(),
        behind: behind.into_iter().collect(),
        notes,
        disclaimer: DISCLAIMER,
    })
}

impl Summary {
    fn new(changes: &BTreeSet<Change>, behind: usize) -> Self {
        let count = |class| {
            changes
                .iter()
                .filter(|change| change.class == class)
                .count()
        };
        Self {
            weakening: count(Class::Weakening),
            other: count(Class::Other),
            addition: count(Class::Addition),
            behind,
        }
    }
}

/// What is compared: the files of every commit involved and those of the version under review.
struct Sides {
    scope: Scope,
    snapshots: BTreeMap<String, Snapshot>,
    after: Snapshot,
    notes: Vec<Note>,
}

impl Sides {
    fn read(
        (repository, package): (&Repository, &[u8]),
        cwd: &Path,
        options: &DiffOptions,
        (merge_bases, base, head): (&[String], &String, &String),
    ) -> Result<Self, String> {
        let mut scope = Scope::new(package);
        if let Some(config) = &options.config {
            scope.add_config(repository, cwd, config)?;
        }
        let commits = merge_bases
            .iter()
            .chain([base, head])
            .map(|commit| Ok((commit, tree_files(repository, commit, 0)?)))
            .collect::<Result<BTreeMap<_, _>, String>>()?;
        let mut notes = Vec::new();
        for (commit, files) in &commits {
            if *commit == head && options.head.is_none() {
                continue;
            }
            let read = |path: &[u8]| match files.get(path) {
                Some((entry, holder)) if matches!(entry.kind, TreeKind::File { .. }) => {
                    holder.blob(&entry.oid).map(Some)
                }
                _ => Ok(None),
            };
            scope.add_layout(package, &format!("commit {commit}"), &read, &mut notes);
        }
        let mut builds = Vec::new();
        if options.head.is_none() {
            let read = |path: &[u8]| repository.read_file(path);
            builds = scope.add_layout(package, "the working tree", &read, &mut notes);
        }

        let mut snapshots = BTreeMap::new();
        for (commit, files) in &commits {
            snapshots.insert((*commit).clone(), scope.snapshot(files)?);
        }
        let after = if options.head.is_some() {
            snapshots[head].clone()
        } else {
            scope.working_tree(repository, &builds, &snapshots, &commits[head])?
        };
        Ok(Self {
            scope,
            snapshots,
            after,
            notes,
        })
    }
}

impl Sides {
    /// Refuses a `--config` file that no side holds.
    fn check_extra_config(&self, merge_bases: &[String]) -> Result<(), String> {
        let Some(config) = &self.scope.extra_config else {
            return Ok(());
        };
        let mut before = merge_bases.iter().map(|commit| &self.snapshots[commit]);
        if self.after.contains_key(config) || before.any(|side| side.contains_key(config)) {
            return Ok(());
        }
        Err(format!(
            "--config {} is in neither side of the comparison",
            sanitize(&path_text(config))
        ))
    }

    /// The changes since each merge base, and those of `base` that the compared version lacks.
    fn compare(
        &mut self,
        root: &Path,
        merge_bases: &[String],
        base: &str,
    ) -> Result<(BTreeSet<Change>, BTreeSet<Change>), String> {
        let latest = &self.snapshots[base];
        let mut changes = BTreeSet::new();
        let mut behind = BTreeSet::new();
        for merge_base in merge_bases {
            let before = &self.snapshots[merge_base];
            if before.is_empty() && self.after.is_empty() && latest.is_empty() {
                return Err(format!(
                    "found no Bluffproof files in {} or in commit {merge_base}. Run the command inside the project",
                    sanitize(&root.display().to_string())
                ));
            }
            if before.is_empty() {
                self.notes.push(Note::new(format!(
                    "Commit {merge_base} has no Bluffproof files at this path, so everything counts as added. If the project moved, compare its old directory by hand."
                )));
            }
            let own: BTreeSet<Change> = diff_snapshots(&self.scope, before, &self.after)
                .into_iter()
                .collect();
            let differs = differing_paths(latest, &self.after);
            behind.extend(
                diff_snapshots(&self.scope, before, latest)
                    .into_iter()
                    .filter(|change| lacks(change, &own, &differs)),
            );
            changes.extend(own);
        }
        Ok((changes, behind))
    }
}

/// The shown paths at which two sides do not hold the same.
fn differing_paths(one: &Snapshot, other: &Snapshot) -> BTreeSet<String> {
    one.keys()
        .chain(other.keys())
        .filter(|path| one.get(*path) != other.get(*path))
        .map(|path| path_text(path))
        .collect()
}

/// Whether the compared version lacks `change`, which the base made since the merge base. The
/// same edit on both sides is not listed. An entry for a whole file does not say what the edit
/// was, so there only equal files count as the same edit.
fn lacks(change: &Change, own: &BTreeSet<Change>, differs: &BTreeSet<String>) -> bool {
    let whole_file = change.name.is_none() && change.before.is_none() && change.after.is_none();
    !own.contains(change) || (whole_file && differs.contains(&change.path))
}

// ---------------------------------------------------------------------------------------------
// Git

/// A file of one side. Line endings are normalized, because a checkout may convert them.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Entry {
    File(Vec<u8>),
    /// A symlink's target, a submodule's commit or the name of a toolchain file's content.
    Pointer(Vec<u8>),
}

/// Stands for a toolchain on disk that no commit holds.
const UNCOMMITTED: &[u8] = b"not in a commit";
/// Stands for a socket, pipe or device.
const SPECIAL: &[u8] = b"not a regular file";

impl Entry {
    fn object(oid: &str) -> Self {
        Self::Pointer(oid.as_bytes().to_vec())
    }

    fn file(bytes: &[u8]) -> Self {
        let mut text = Vec::with_capacity(bytes.len());
        for (index, &byte) in bytes.iter().enumerate() {
            if byte != b'\r' || bytes.get(index + 1) != Some(&b'\n') {
                text.push(byte);
            }
        }
        Self::File(text)
    }
}

/// Files by their path from the top of the Git repository.
type Snapshot = BTreeMap<Vec<u8>, Entry>;

/// Files of a commit with the repository that holds their content, which is another one for a file
/// in a submodule.
type CommitFiles = BTreeMap<RepoPath, (TreeEntry, Rc<Repository>)>;

/// The files of `commit`, those of checked-out submodules included. A submodule whose commit is
/// not there stays a pointer.
fn tree_files(repository: &Repository, commit: &str, depth: usize) -> Result<CommitFiles, String> {
    let holder = Rc::new(Repository {
        top: repository.top.clone(),
    });
    let mut files = CommitFiles::new();
    for (path, entry) in repository.tree_files(commit)? {
        if entry.kind == TreeKind::Submodule && depth < MAX_SUBMODULE_DEPTH {
            let inner = Repository {
                top: repository.top.join(OsStr::from_bytes(&path)),
            };
            if repository.node(&join(&path, b".git"))?.is_some()
                && let Ok(found) = tree_files(&inner, &entry.oid, depth + 1)
            {
                files.extend(
                    found
                        .into_iter()
                        .map(|(below, entry)| (join(&path, &below), entry)),
                );
                continue;
            }
        }
        files.insert(path, (entry, Rc::clone(&holder)));
    }
    Ok(files)
}

struct Scope {
    /// The project directory from the top of the repository, empty or ending in `/`.
    prefix: Vec<u8>,
    paths: BTreeSet<RepoPath>,
    configs: BTreeSet<RepoPath>,
    /// The `OpenSpec` directories of both sides, from the project directory.
    openspec: BTreeSet<PathBuf>,
    /// The directories of the Lake packages of every side, `formal/` among them.
    lake: BTreeSet<RepoPath>,
    /// Where `verify` looks for a Lean toolchain: `.elan` in the project and above it.
    elan: Vec<RepoPath>,
    /// The file `--config` names, unless it is the default one.
    extra_config: Option<RepoPath>,
}

/// Adds the files of the committed toolchain in `dir` as the objects a commit would hold.
fn add_toolchain(
    repository: &Repository,
    dir: &RepoPath,
    head: &CommitFiles,
    snapshot: &mut Snapshot,
) -> Result<(), String> {
    // The names of a commit's objects tell which hash the repository uses.
    let algorithm = head
        .values()
        .next()
        .map_or(Ok(Algorithm::Sha1), |(entry, _)| algorithm(&entry.oid))?;
    for (path, node) in walk_all(repository, [dir], &|_| false)? {
        let content = match node.kind {
            NodeKind::Dir => continue,
            NodeKind::File { .. } => repository.read(&path, &node)?,
            NodeKind::Link { .. } => repository.read_link(&path)?,
            NodeKind::Special => SPECIAL.to_vec(),
        };
        let entry = Entry::object(&object_id(algorithm, "blob", &content));
        snapshot.insert(path, entry);
    }
    Ok(())
}

impl Scope {
    fn new(package: &[u8]) -> Self {
        let within = |name: &[u8]| join(package, name);
        let config = within(b".bluffproof.toml");
        let above =
            std::iter::successors(Some(package), |dir| (!dir.is_empty()).then(|| parent(dir)));
        Self {
            paths: BTreeSet::from([
                within(b"specs"),
                within(b"formal"),
                within(b"openspec"),
                config.clone(),
            ]),
            elan: above.map(|dir| join(dir, b".elan")).collect(),
            configs: BTreeSet::from([config]),
            openspec: BTreeSet::from([PathBuf::from("openspec")]),
            lake: BTreeSet::from([within(b"formal")]),
            extra_config: None,
            prefix: within(b""),
        }
    }

    /// Adds the directories that the configuration of one side names, and returns where its build
    /// output is. A configuration that cannot be read is compared as a file.
    fn add_layout(
        &mut self,
        package: &[u8],
        side: &str,
        read: &ReadFile<'_>,
        notes: &mut Vec<Note>,
    ) -> Vec<RepoPath> {
        let config = join(package, b".bluffproof.toml");
        let without = |path: &[u8]| if path == config { Ok(None) } else { read(path) };
        let explored =
            Layout::explore(package, read).or_else(|_| Layout::explore(package, &without));
        let (layout, problem) = match explored {
            Ok((layout, problem)) => (Some(layout), problem),
            Err(err) => (None, Some(err)),
        };
        if let Some(problem) = problem {
            notes.push(Note::quoting(
                format!("Lean packages that {side} uses may be missing here:"),
                &problem,
            ));
        }
        let Some(layout) = layout else {
            return Vec::new();
        };
        if let Some(openspec) = &layout.config.openspec {
            self.openspec.insert(openspec.root().to_path_buf());
        }
        self.paths.extend(layout.openspec);
        self.paths.extend(layout.lake.iter().cloned());
        self.lake.extend(layout.lake);
        layout.builds
    }

    fn add_config(
        &mut self,
        repository: &Repository,
        cwd: &Path,
        config: &Path,
    ) -> Result<(), String> {
        let shown = sanitize(&config.display().to_string());
        let joined = cwd.join(config);
        let name = joined
            .file_name()
            .ok_or_else(|| format!("--config {shown} does not name a file"))?;
        let dir = joined.parent().unwrap_or(cwd);
        let dir = fs::canonicalize(dir)
            .map_err(|err| format!("cannot resolve the directory of --config {shown}: {err}"))?;
        let path = dir.join(name);
        let path = path.strip_prefix(&repository.top).map_err(|_| {
            format!("--config {shown} is outside the Git repository, so it has no base version")
        })?;
        let path = path.as_os_str().as_bytes().to_vec();
        if self.configs.insert(path.clone()) {
            self.paths.insert(path.clone());
            self.extra_config = Some(path);
        }
        Ok(())
    }

    /// Whether `path` is part of a toolchain in the project. Some file systems ignore case.
    fn is_toolchain(&self, path: &[u8]) -> bool {
        self.elan.iter().any(|dir| within_any_case(path, dir))
    }

    /// The compared files of a commit. A link or submodule above a compared path stands for it.
    fn snapshot(&self, files: &CommitFiles) -> Result<Snapshot, String> {
        let mut wanted: BTreeMap<&Path, Vec<(&RepoPath, &TreeEntry)>> = BTreeMap::new();
        let mut snapshot = Snapshot::new();
        for (path, (entry, holder)) in files {
            let toolchain = self.is_toolchain(path);
            let compared = |root: &RepoPath| within(path, root) || within(root, path);
            if !toolchain && !self.paths.iter().any(compared) {
                continue;
            }
            // A toolchain is large and its files are not text, so their names are enough.
            if toolchain || entry.kind == TreeKind::Submodule {
                snapshot.insert(path.clone(), Entry::object(&entry.oid));
            } else {
                wanted.entry(&holder.top).or_default().push((path, entry));
            }
        }
        for (top, files) in wanted {
            let repository = Repository {
                top: top.to_path_buf(),
            };
            let contents = blobs(&repository, &files)?;
            for (path, entry) in files {
                let bytes = &contents[entry.oid.as_str()];
                let entry = if entry.kind == TreeKind::Link {
                    Entry::Pointer(bytes.clone())
                } else {
                    Entry::file(bytes)
                };
                snapshot.insert(path.clone(), entry);
            }
        }
        Ok(snapshot)
    }

    /// The compared files as they are on disk. `verify` reads them whether Git ignores them or
    /// not, so only build output is left out, and that only where no commit holds it.
    fn working_tree(
        &self,
        repository: &Repository,
        builds: &[RepoPath],
        commits: &BTreeMap<String, Snapshot>,
        head: &CommitFiles,
    ) -> Result<Snapshot, String> {
        let committed = |path: &[u8]| {
            commits
                .values()
                .flat_map(BTreeMap::keys)
                .any(|known| within(known, path))
        };
        let skipped =
            |path: &[u8]| builds.iter().any(|build| within(path, build)) && !committed(path);
        let nodes = walk_all(repository, &self.paths, &skipped)?;
        let mut snapshot = Snapshot::new();
        for (path, node) in &nodes {
            if let Some(entry) = disk_entry(repository, path, node, head)? {
                snapshot.insert(path.clone(), entry);
            }
        }
        self.add_empty_submodules(repository, head, &mut snapshot)?;
        self.add_toolchains(repository, &committed, head, &mut snapshot)?;
        Ok(snapshot)
    }

    /// Adds each submodule above a compared path that is not checked out.
    fn add_empty_submodules(
        &self,
        repository: &Repository,
        head: &CommitFiles,
        snapshot: &mut Snapshot,
    ) -> Result<(), String> {
        for (path, (entry, _)) in head {
            if entry.kind != TreeKind::Submodule
                || !self.paths.iter().any(|root| within(root, path))
                || snapshot.keys().any(|known| within(known, path))
            {
                continue;
            }
            let node = repository.node(path)?;
            if node.is_some_and(|node| node.kind == NodeKind::Dir) {
                snapshot.insert(path.clone(), Entry::object(&entry.oid));
            }
        }
        Ok(())
    }

    /// Adds the toolchains on disk. One that no commit holds is a single entry, because
    /// `bluffproof toolchain --local` leaves thousands of files there.
    fn add_toolchains(
        &self,
        repository: &Repository,
        committed: &dyn Fn(&[u8]) -> bool,
        head: &CommitFiles,
        snapshot: &mut Snapshot,
    ) -> Result<(), String> {
        for dir in &self.elan {
            if repository.node(dir)?.is_none() {
                continue;
            }
            if !committed(dir) {
                snapshot.insert(dir.clone(), Entry::Pointer(UNCOMMITTED.to_vec()));
                continue;
            }
            add_toolchain(repository, dir, head, snapshot)?;
        }
        Ok(())
    }
}

/// The content of each blob by its name. Many files can name the same one, so each is read
/// once, and what they hold together is limited.
fn blobs<'a>(
    repository: &Repository,
    files: &[(&RepoPath, &'a TreeEntry)],
) -> Result<BTreeMap<&'a str, Vec<u8>>, String> {
    let mut uses: BTreeMap<&str, usize> = BTreeMap::new();
    for (_, entry) in files {
        *uses.entry(&entry.oid).or_default() += 1;
    }
    let oids: Vec<&str> = uses.keys().copied().collect();
    let contents = repository.objects("blob", &oids)?;
    let total = contents
        .iter()
        .zip(uses.values())
        .fold(0_usize, |sum, (content, uses)| {
            sum.saturating_add(content.len().saturating_mul(*uses))
        });
    if total > MAX_CONTENT_BYTES {
        return Err(too_much_content("the compared files of a commit hold"));
    }
    Ok(oids.into_iter().zip(contents).collect())
}

fn too_much_content(what: &str) -> String {
    format!(
        "{what} more than {} MiB, which is too much to compare",
        MAX_CONTENT_BYTES >> 20
    )
}

/// Everything on disk at or below `roots` but not in `skipped`. A link in place of a directory
/// above a root stands for the root.
fn walk_all<'a>(
    repository: &Repository,
    roots: impl IntoIterator<Item = &'a RepoPath>,
    skipped: &dyn Fn(&[u8]) -> bool,
) -> Result<BTreeMap<RepoPath, Node>, String> {
    let mut nodes = BTreeMap::new();
    for root in roots {
        let start = repository.walk(root, &mut |path, node| {
            if file_name(path) == b".git" || skipped(path) {
                return Visit::Skip;
            }
            nodes.insert(path.to_vec(), *node);
            Visit::Enter
        })?;
        if let Start::Blocked(path) = start
            && let Some(node) = repository.node(&path)?
        {
            nodes.insert(path, node);
        }
    }
    Ok(nodes)
}

/// What is at `path` on disk, or `None` for a directory.
fn disk_entry(
    repository: &Repository,
    path: &RepoPath,
    node: &Node,
    head: &CommitFiles,
) -> Result<Option<Entry>, String> {
    Ok(match node.kind {
        NodeKind::File { .. } => Some(Entry::file(&repository.read(path, node)?)),
        NodeKind::Link { .. } => Some(Entry::Pointer(repository.read_link(path)?)),
        NodeKind::Special => Some(Entry::Pointer(SPECIAL.to_vec())),
        // An empty directory of a submodule that is not checked out.
        NodeKind::Dir => head
            .get(path)
            .filter(|(entry, _)| entry.kind == TreeKind::Submodule)
            .map(|(entry, _)| Entry::object(&entry.oid)),
    })
}

/// `git` without the variables a surrounding Git hook sets, without configured hooks, and with
/// pathspecs taken literally. Only plumbing commands run, so no diff driver or textconv does.
pub(crate) fn git_command(dir: &Path) -> Command {
    let mut command = Command::new("git");
    command.arg("-C").arg(dir).args([
        "--no-replace-objects",
        "--literal-pathspecs",
        "-c",
        "core.hooksPath=/dev/null",
        "-c",
        "core.fsmonitor=false",
        "-c",
        "core.commitGraph=false",
    ]);
    for name in [
        "GIT_DIR",
        "GIT_WORK_TREE",
        "GIT_INDEX_FILE",
        "GIT_COMMON_DIR",
        "GIT_OBJECT_DIRECTORY",
        "GIT_ALTERNATE_OBJECT_DIRECTORIES",
        "GIT_NAMESPACE",
        "GIT_PREFIX",
        "GIT_SHALLOW_FILE",
        "GIT_ICASE_PATHSPECS",
        "GIT_GLOB_PATHSPECS",
        "GIT_NOGLOB_PATHSPECS",
    ] {
        command.env_remove(name);
    }
    command
        .env("GIT_OPTIONAL_LOCKS", "0")
        .env("GIT_TERMINAL_PROMPT", "0")
        .env("GIT_NO_LAZY_FETCH", "1")
        // Older versions of Git fetch a missing object of a partial clone all the same.
        .env("GIT_ALLOW_PROTOCOL", "none")
        .env("GIT_GRAFT_FILE", "/dev/null")
        .stdin(Stdio::null());
    command
}

pub(crate) fn git_failure(name: &str, output: &Output) -> String {
    format!(
        "git {name} failed ({}): {}",
        output.status,
        sanitize(String::from_utf8_lossy(&output.stderr).trim())
    )
}

pub(crate) fn records(bytes: &[u8]) -> impl Iterator<Item = &[u8]> {
    bytes
        .split(|&byte| byte == 0)
        .filter(|record| !record.is_empty())
}

pub(crate) fn is_oid(text: &str) -> bool {
    matches!(text.len(), 40 | 64) && text.bytes().all(|byte| byte.is_ascii_hexdigit())
}

/// The type and content of each object, read with one `git cat-file --batch`.
pub(crate) fn read_objects(
    mut git: Command,
    oids: &[&str],
) -> Result<Vec<(String, Vec<u8>)>, String> {
    let mut child = git
        .args(["cat-file", "--batch"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|err| format!("cannot run git: {err}"))?;
    let mut stdin = child.stdin.take().ok_or("cannot write to git cat-file")?;
    let mut stdout = child.stdout.take().ok_or("cannot read git cat-file")?;
    let request: String = oids.iter().flat_map(|oid| [*oid, "\n"]).collect();
    // Git answers while it reads, so the request is written beside the reader.
    let writer = std::thread::spawn(move || stdin.write_all(request.as_bytes()));
    let mut answer = Vec::new();
    let read = (&mut stdout)
        .take(MAX_CONTENT_BYTES as u64 + 1)
        .read_to_end(&mut answer);
    if answer.len() > MAX_CONTENT_BYTES {
        // Both can fail only when Git has ended already.
        let _ = child.kill();
        let _ = child.wait();
        return Err(too_much_content("the files of a commit hold"));
    }
    let output = child
        .wait_with_output()
        .map_err(|err| format!("cannot read git cat-file: {err}"))?;
    let written = writer.join().is_ok_and(|result| result.is_ok());
    if !output.status.success() || !written || read.is_err() {
        return Err(git_failure("cat-file", &output));
    }
    let mut rest = &answer[..];
    let mut contents = Vec::with_capacity(oids.len());
    for oid in oids {
        let object = take_object(&mut rest, oid).ok_or_else(|| {
            format!("git has no content for object {oid}. Fetch the full history first")
        })?;
        contents.push(object);
    }
    Ok(contents)
}

/// Reads one `<oid> <type> <size>\n<bytes>\n` answer of `git cat-file --batch`.
fn take_object(rest: &mut &[u8], oid: &str) -> Option<(String, Vec<u8>)> {
    let newline = rest.iter().position(|&byte| byte == b'\n')?;
    let header = std::str::from_utf8(&rest[..newline]).ok()?;
    let (kind, size) = header
        .strip_prefix(oid)?
        .strip_prefix(' ')?
        .split_once(' ')?;
    let size: usize = size.parse().ok()?;
    let body = &rest[newline + 1..];
    let bytes = body.get(..size)?.to_vec();
    *rest = body.get(size + 1..)?;
    Some((kind.to_owned(), bytes))
}

// ---------------------------------------------------------------------------------------------
// Comparison

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Config,
    Corpus,
    Feature,
    Spec,
    Lean,
    OpenSpec,
    /// A file whose removal or edit is a weakening: the toolchain, lakefile or manifest.
    Build(&'static str),
    /// A file no stage reads as a spec.
    Plain(&'static str),
}

impl Kind {
    fn of(scope: &Scope, path: &[u8]) -> Self {
        if scope.configs.contains(path) {
            return Self::Config;
        }
        if scope.is_toolchain(path) {
            return Self::Build("toolchain");
        }
        let relative = path.strip_prefix(&scope.prefix[..]).unwrap_or(path);
        let relative = String::from_utf8_lossy(relative);
        Self::of_openspec(scope, &relative)
            .or_else(|| Self::of_lake(scope, path))
            .or_else(|| relative.strip_prefix("specs/").map(Self::of_specs))
            .unwrap_or(Self::Plain("file"))
    }

    fn of_openspec(scope: &Scope, relative: &str) -> Option<Self> {
        let rest = scope
            .openspec
            .iter()
            .find_map(|root| Path::new(relative).strip_prefix(root).ok())?;
        Some(if rest.starts_with("changes") {
            Self::Plain("openspec")
        } else {
            Self::OpenSpec
        })
    }

    /// The kind of a file in a Lake package.
    fn of_lake(scope: &Scope, path: &[u8]) -> Option<Self> {
        let packages = scope.lake.iter().filter(|dir| within(path, dir));
        let dir = packages.max_by_key(|dir| dir.len())?;
        let formal = *dir == [&scope.prefix[..], b"formal"].concat();
        let below = path.strip_prefix(&join(dir, b"")[..]).unwrap_or_default();
        Some(match below {
            b"lean-toolchain" if formal => Self::Build("toolchain"),
            b"lakefile.toml" | b"lakefile.lean" => Self::Build("lakefile"),
            b"lake-manifest.json" => Self::Build("manifest"),
            _ if file_name(path).to_ascii_lowercase().ends_with(b".lean") => Self::Lean,
            _ => Self::Plain("file"),
        })
    }

    /// The kind of the file at `path` in `specs/`.
    fn of_specs(path: &str) -> Self {
        let name = path.rsplit('/').next().unwrap_or_default();
        let ends = |suffix: &str| name.to_ascii_lowercase().ends_with(suffix);
        if gherkin::feature_stem(Path::new(name)).is_some() {
            Self::Feature
        } else if path.starts_with("corpus/") && ends(".jsonl") {
            Self::Corpus
        } else if ends(".md") && !name.eq_ignore_ascii_case("README.md") {
            Self::Spec
        } else {
            Self::Plain("file")
        }
    }

    fn label(self) -> &'static str {
        match self {
            Self::Config => "config",
            Self::Corpus => "corpus",
            Self::Feature => "feature",
            Self::Spec => "spec",
            Self::Lean => "lean",
            Self::OpenSpec => "openspec",
            Self::Build(label) | Self::Plain(label) => label,
        }
    }
}

fn diff_snapshots(scope: &Scope, before: &Snapshot, after: &Snapshot) -> Vec<Change> {
    let mut out = Vec::new();
    let compared = diff_openspec(scope, before, after, &mut out);
    let paths: BTreeSet<&Vec<u8>> = before.keys().chain(after.keys()).collect();
    for path in paths {
        let (old, new) = (before.get(path), after.get(path));
        if old == new {
            continue;
        }
        let both = old.is_some() && new.is_some();
        match compared.get(path).filter(|_| both) {
            // Its requirements and scenarios are listed already.
            Some(false) => {}
            Some(true) => out.push(
                Change::file(Class::Other, Action::Changed, "openspec", &path_text(path))
                    .because("text outside the requirements and the scenario values changed"),
            ),
            None => diff_entry(scope, before, path, (old, new), &mut out),
        }
    }
    out
}

/// Lists how the file at `path` differs. No file whose bytes differ goes without an entry.
fn diff_entry(
    scope: &Scope,
    before: &Snapshot,
    path: &[u8],
    (old, new): (Option<&Entry>, Option<&Entry>),
    out: &mut Vec<Change>,
) {
    let kind = Kind::of(scope, path);
    let shown = path_text(path);
    let is_pointer = |entry| matches!(entry, Some(&Entry::Pointer(_)));
    if scope.is_toolchain(path) {
        out.push(toolchain_change(old, new, &shown));
        return;
    }
    if is_pointer(old) || is_pointer(new) {
        out.push(
            file_change(kind, Class::Weakening, old.is_some(), new.is_some(), &shown)
                .because("a symlink or submodule, compared by its target only"),
        );
        return;
    }
    let (old, new) = (file_bytes(old), file_bytes(new));
    let listed = out.len();
    match kind {
        Kind::Feature => diff_feature(&shown, old, new, out),
        Kind::Lean => diff_lean(&shown, old, new, out),
        Kind::Config => diff_config(&shown, old, new, out),
        Kind::Corpus => diff_corpus(&shown, old, new, out),
        Kind::Spec | Kind::OpenSpec | Kind::Build(_) | Kind::Plain(_) => {
            out.push(diff_file(kind, before, path, old, new));
        }
    }
    if out.len() == listed {
        let detail = if old.is_some() && new.is_some() {
            "only comments, spacing or the order of entries differ"
        } else {
            "it holds no entries"
        };
        out.push(
            file_change(kind, Class::Other, old.is_some(), new.is_some(), &shown).because(detail),
        );
    }
}

/// A Lean toolchain in the project decides whether a proof is accepted.
fn toolchain_change(old: Option<&Entry>, new: Option<&Entry>, path: &str) -> Change {
    let uncommitted = new == Some(&Entry::Pointer(UNCOMMITTED.to_vec()));
    let (class, detail) = if uncommitted {
        (
            Class::Other,
            "a Lean toolchain that no commit holds, as `bluffproof toolchain --local` leaves it. Whoever can write there can make `verify` accept any proof. `verify --fresh` does not use it",
        )
    } else if new.is_none() {
        (Class::Other, "part of a Lean toolchain in the project")
    } else {
        (
            Class::Weakening,
            "part of a Lean toolchain in the project, which `verify` uses. A changed one can accept any proof",
        )
    };
    let kind = Kind::Build("toolchain");
    file_change(kind, class, old.is_some(), new.is_some(), path).because(detail)
}

/// The `[openspec]` table of one side, which has none when it has no config file.
fn openspec_config(scope: &Scope, snapshot: &Snapshot) -> Result<Option<OpenSpecConfig>, String> {
    match snapshot.get(&[&scope.prefix[..], b".bluffproof.toml"].concat()) {
        None => Ok(None),
        Some(Entry::Pointer(_)) => Err(".bluffproof.toml is a symlink".into()),
        Some(Entry::File(bytes)) => Ok(Config::parse(utf8(bytes)?)?.openspec),
    }
}

/// The capabilities one side verifies, with its listed changes applied.
fn openspec_side(
    scope: &Scope,
    snapshot: &Snapshot,
) -> Result<BTreeMap<String, Capability>, String> {
    let Some(config) = openspec_config(scope, snapshot)? else {
        return Ok(BTreeMap::new());
    };
    let mut files = openspec::Files::new();
    for (path, entry) in snapshot {
        if matches!(
            Kind::of(scope, path),
            Kind::OpenSpec | Kind::Plain("openspec")
        ) {
            let content = file_bytes(Some(entry)).map(<[u8]>::to_vec);
            let path = path.strip_prefix(&scope.prefix[..]).unwrap_or(path);
            files.insert(utf8(path)?.to_owned(), content);
        }
    }
    let project = openspec::load_from(Tree::Memory(&files), Some(&config))?;
    Ok(project
        .capabilities
        .into_iter()
        .map(|capability| (capability.id.clone(), capability))
        .collect())
}

/// Compares the capabilities that `[openspec]` lists by requirement and scenario. Returns the
/// spec files this covers, with whether a change to one only touched text outside of those.
/// Every other file is compared as a whole.
fn diff_openspec(
    scope: &Scope,
    before: &Snapshot,
    after: &Snapshot,
    out: &mut Vec<Change>,
) -> BTreeMap<Vec<u8>, bool> {
    let mut covered = BTreeMap::new();
    let config = [&scope.prefix[..], b".bluffproof.toml"].concat();
    let part = |path: &[u8]| {
        path == config
            || matches!(
                Kind::of(scope, path),
                Kind::OpenSpec | Kind::Plain("openspec")
            )
    };
    let relevant = |snapshot: &Snapshot| -> Snapshot {
        snapshot
            .iter()
            .filter(|(path, _)| part(path))
            .map(|(path, entry)| (path.clone(), entry.clone()))
            .collect()
    };
    let mentions = |snapshot: &Snapshot| {
        file_bytes(snapshot.get(&config))
            .is_some_and(|bytes| String::from_utf8_lossy(bytes).contains("openspec"))
    };
    if !(mentions(before) || mentions(after)) || relevant(before) == relevant(after) {
        return covered;
    }
    let (name, err) = match (openspec_side(scope, before), openspec_side(scope, after)) {
        (Ok(old), Ok(new)) => {
            let root = |snapshot| {
                openspec_config(scope, snapshot)
                    .ok()
                    .flatten()
                    .map(|config| config.root().to_path_buf())
            };
            let changes: BTreeSet<String> = [before, after]
                .into_iter()
                .filter_map(|snapshot| openspec_config(scope, snapshot).ok().flatten())
                .flat_map(|config| config.changes)
                .collect();
            let root = root(after).or_else(|| root(before)).unwrap_or_default();
            let within = |tail: &str| {
                let path = root.join(tail);
                [&scope.prefix[..], path.as_os_str().as_bytes()].concat()
            };
            let ids: BTreeSet<&String> = old.keys().chain(new.keys()).collect();
            for id in ids {
                let (old, new) = (old.get(id), new.get(id));
                let main = within(&format!("specs/{id}/spec.md"));
                let listed = diff_capability(&path_text(&main), old, new, out);
                let (Some(old), Some(new)) = (old, new) else {
                    continue;
                };
                let text_only = !listed || old.text.context != new.text.context;
                for change in &changes {
                    covered.insert(
                        within(&format!("changes/{change}/specs/{id}/spec.md")),
                        text_only,
                    );
                }
                covered.insert(main, text_only);
            }
            return covered;
        }
        (Err(err), _) => ("base", err),
        (_, Err(err)) => ("new", err),
    };
    let mut change = Change::file(
        Class::Weakening,
        Action::Changed,
        "openspec",
        &path_text(&config),
    )
    .because(format!(
        "OpenSpec specs compared as whole files, because the {name} version cannot be read"
    ));
    change.error = Some(err);
    out.push(change);
    covered
}

/// Lists what differs in one capability, and returns whether something does.
fn diff_capability(
    path: &str,
    old: Option<&Capability>,
    new: Option<&Capability>,
    out: &mut Vec<Change>,
) -> bool {
    let items = |side: Option<&Capability>| side.map(openspec_items).unwrap_or_default();
    let ranges = |side: Option<&Capability>| {
        side.map(|side| side.feature.ranges.clone())
            .unwrap_or_default()
    };
    let (mut before, mut after) = (items(old), items(new));
    let both = old.is_some() && new.is_some();
    if both {
        pair_types(&mut before, &mut after);
    }
    let listed = diff_items(path, before, after, out);
    diff_ranges(path, both, &ranges(old), &ranges(new), out) || listed
}

/// Requirements with their text, scenarios with their values, `@enum` variants, and the fields
/// that `@int` and `@optional` give a type.
/// Stands for the field whose type `@stateful` is.
const SEQUENCE: &str = "commands";

fn openspec_items(capability: &Capability) -> Items {
    let mut items = Items::new();
    let mut add = |kind, name: &str, text: String| {
        items.entry((kind, name.to_owned())).or_default().push(text);
    };
    for (name, text) in &capability.text.requirements {
        add("requirement", name, text.clone());
    }
    for (field, variants) in &capability.text.enums {
        add("enum", field, variants.clone());
    }
    for (field, tags) in &capability.feature.declared {
        add("type", field, tags.clone());
    }
    if capability.feature.machine.is_some() {
        add("type", SEQUENCE, "@stateful".to_owned());
    }
    for scenario in &capability.feature.scenarios {
        add("scenario", &scenario.title, scenario_values(scenario));
    }
    items
}

fn scenario_values(scenario: &gherkin::Scenario) -> String {
    let json = |values| serde_json::to_string(values).unwrap_or_default();
    format!(
        "given {} then {}",
        json(&scenario.input),
        json(&scenario.output)
    )
}

fn file_bytes(entry: Option<&Entry>) -> Option<&[u8]> {
    match entry {
        Some(Entry::File(bytes)) => Some(bytes),
        _ => None,
    }
}

fn action(old: bool, new: bool) -> Action {
    match (old, new) {
        (true, false) => Action::Removed,
        (false, true) => Action::Added,
        _ => Action::Changed,
    }
}

fn default_class(change: Action) -> Class {
    if change == Action::Added {
        Class::Addition
    } else {
        Class::Weakening
    }
}

fn file_change(kind: Kind, class: Class, old: bool, new: bool, path: &str) -> Change {
    Change::file(class, action(old, new), kind.label(), path)
}

fn diff_file(
    kind: Kind,
    before: &Snapshot,
    path: &[u8],
    old: Option<&[u8]>,
    new: Option<&[u8]>,
) -> Change {
    let mut class = default_class(action(old.is_some(), new.is_some()));
    if matches!(kind, Kind::Plain(_)) && class == Class::Weakening {
        class = Class::Other;
    }
    let change = file_change(kind, class, old.is_some(), new.is_some(), &path_text(path));
    match kind {
        Kind::Build("lakefile") if old.is_none() => {
            // Lake reads lakefile.lean before lakefile.toml, so a second file replaces the first.
            let replaces = [&b"lakefile.toml"[..], b"lakefile.lean"]
                .iter()
                .any(|name| before.contains_key(&join(parent(path), name)));
            if replaces {
                let mut change =
                    change.because("the base already has a lakefile, which this one can override");
                change.class = Class::Weakening;
                return change;
            }
            change
        }
        Kind::Build("toolchain") => {
            let text = |bytes: Option<&[u8]>| {
                bytes.map(|bytes| String::from_utf8_lossy(bytes).trim().to_owned())
            };
            change.texts(text(old).as_deref(), text(new).as_deref())
        }
        _ => change,
    }
}

/// Texts by kind and name. A name can occur more than once, as the rows of an outline do.
type Items = BTreeMap<(&'static str, String), Vec<String>>;

/// Gives a `type` that one version declares a text in the other version too. A tag added to a
/// feature changes which values a field accepts, so it is a change and not an addition.
fn pair_types(before: &mut Items, after: &mut Items) {
    let undeclared = || vec!["no type tag".to_owned()];
    for key in before.keys().filter(|(kind, _)| *kind == "type") {
        after.entry(key.clone()).or_insert_with(undeclared);
    }
    for key in after.keys().filter(|(kind, _)| *kind == "type") {
        before.entry(key.clone()).or_insert_with(undeclared);
    }
}

type Ranges = BTreeMap<String, DeclaredRange>;

/// Lists each `@range` that differs, and returns whether one does. `both` says that the feature is
/// in both versions, so that a range in one of them changes what is compared.
fn diff_ranges(
    path: &str,
    both: bool,
    before: &Ranges,
    after: &Ranges,
    out: &mut Vec<Change>,
) -> bool {
    let start = out.len();
    let fields: BTreeSet<&String> = before.keys().chain(after.keys()).collect();
    for field in fields {
        let (old, new) = (before.get(field), after.get(field));
        if old == new {
            continue;
        }
        let text = |side: Option<&DeclaredRange>| match side {
            Some(range) => Some(format!("{} for the {}", range.range, range.place())),
            None => both.then(|| "no range".to_owned()),
        };
        let change = action(both || old.is_some(), both || new.is_some());
        let (class, detail) = if both {
            range_class(old, new)
        } else {
            (default_class(change), None)
        };
        let mut change = Change::file(class, change, "range", path)
            .named(field)
            .texts(text(old).as_deref(), text(new).as_deref());
        change.detail = detail.map(str::to_owned);
        out.push(change);
    }
    out.len() > start
}

/// Every range that leaves out a number compared before is a possible weakening. A range on the
/// output also checks the result of the model, so losing that is one too.
fn range_class(
    old: Option<&DeclaredRange>,
    new: Option<&DeclaredRange>,
) -> (Class, Option<&'static str>) {
    let input =
        |side: Option<&DeclaredRange>| side.filter(|side| side.input).map(|side| side.range);
    let output =
        |side: Option<&DeclaredRange>| side.filter(|side| side.output).map(|side| side.range);
    // Whether `range` leaves out a number that `other` holds. Without a range all numbers are held.
    let leaves_out = |range: Option<NumberRange>, other: Option<NumberRange>| {
        range.is_some_and(|range| !other.is_some_and(|other| range.covers(other)))
    };
    if leaves_out(input(new), input(old)) {
        let detail = "numbers outside the range are not compared";
        return (Class::Weakening, Some(detail));
    }
    if leaves_out(output(old), output(new)) {
        let detail = if new.is_some_and(|new| !new.output) {
            "the output no longer has the field, so its range is not checked"
        } else {
            "the model can return numbers that were refused"
        };
        return (Class::Weakening, Some(detail));
    }
    if leaves_out(output(new), output(old)) {
        let detail = "the model must stay inside the range";
        return (Class::Weakening, Some(detail));
    }
    let detail = if new.is_some_and(|new| !new.input) {
        "the input no longer has the field"
    } else {
        "more numbers are compared"
    };
    (Class::Other, Some(detail))
}

fn diff_items(path: &str, mut before: Items, mut after: Items, out: &mut Vec<Change>) -> bool {
    let start = out.len();
    let keys: BTreeSet<_> = before.keys().chain(after.keys()).cloned().collect();
    for key in keys {
        let (gone, new) = unmatched(
            before.remove(&key).unwrap_or_default(),
            after.remove(&key).unwrap_or_default(),
        );
        let (kind, name) = key;
        for index in 0..gone.len().max(new.len()) {
            let (old, new) = (gone.get(index), new.get(index));
            let change = action(old.is_some(), new.is_some());
            out.push(
                Change::file(default_class(change), change, kind, path)
                    .named(&name)
                    .texts(old.map(String::as_str), new.map(String::as_str)),
            );
        }
    }
    out.len() > start
}

/// The texts of each side that the other lacks. A text can occur more than once.
fn unmatched(old: Vec<String>, mut new: Vec<String>) -> (Vec<String>, Vec<String>) {
    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    for text in &new {
        *counts.entry(text.clone()).or_default() += 1;
    }
    let mut matched: BTreeMap<String, usize> = BTreeMap::new();
    let mut gone = Vec::new();
    for text in old {
        match counts.get_mut(&text) {
            Some(count) if *count > 0 => {
                *count -= 1;
                *matched.entry(text).or_default() += 1;
            }
            _ => gone.push(text),
        }
    }
    new.retain(|text| match matched.get_mut(text) {
        Some(count) if *count > 0 => {
            *count -= 1;
            false
        }
        _ => true,
    });
    (gone, new)
}

fn utf8(bytes: &[u8]) -> Result<&str, String> {
    std::str::from_utf8(bytes).map_err(|_| "not valid UTF-8".to_owned())
}

/// Parses both sides, or reports the file as a whole when one of them cannot be parsed.
fn parse_sides<T: Default>(
    kind: Kind,
    path: &str,
    old: Option<&[u8]>,
    new: Option<&[u8]>,
    parse: impl Fn(&str) -> Result<T, String>,
    out: &mut Vec<Change>,
) -> Option<(T, T)> {
    let side = |bytes: Option<&[u8]>| {
        bytes.map_or_else(|| Ok(T::default()), |bytes| utf8(bytes).and_then(&parse))
    };
    let (name, err) = match (side(old), side(new)) {
        (Ok(old), Ok(new)) => return Some((old, new)),
        (Err(err), _) => ("base", err),
        (_, Err(err)) => ("new", err),
    };
    let class = default_class(action(old.is_some(), new.is_some()));
    let mut change = file_change(kind, class, old.is_some(), new.is_some(), path).because(format!(
        "compared as a whole file, because the {name} version does not parse"
    ));
    change.error = Some(err);
    out.push(change);
    None
}

#[derive(Default)]
struct ParsedFeature {
    items: Items,
    ranges: Ranges,
    header: String,
}

fn diff_feature(path: &str, old: Option<&[u8]>, new: Option<&[u8]>, out: &mut Vec<Change>) {
    let file_name = path.rsplit('/').next().unwrap_or(path);
    let (stem, dialect) = gherkin::dialect_and_stem(Path::new(file_name));
    let parse = |source: &str| {
        gherkin::parse_feature_with_dialect(stem, source, dialect)
            .map(|feature| feature_items(source, &feature))
    };
    let Some((mut before, mut after)) = parse_sides(Kind::Feature, path, old, new, parse, out)
    else {
        return;
    };
    if old.is_none() || new.is_none() {
        let class = default_class(action(old.is_some(), new.is_some()));
        out.push(file_change(
            Kind::Feature,
            class,
            old.is_some(),
            new.is_some(),
            path,
        ));
        diff_items(path, before.items, after.items, out);
        diff_ranges(path, false, &before.ranges, &after.ranges, out);
        return;
    }
    pair_types(&mut before.items, &mut after.items);
    let header_changed = before.header != after.header;
    let listed = diff_items(path, before.items, after.items, out);
    let listed = diff_ranges(path, true, &before.ranges, &after.ranges, out) || listed;
    if header_changed || !listed {
        out.push(
            file_change(Kind::Feature, Class::Other, true, true, path)
                .because("text outside the rules and the scenario values changed"),
        );
    }
}

/// Rules with their description, scenario rows with their values, `@enum` variants, and the
/// fields that `@int` and `@optional` give a type.
fn feature_items(source: &str, feature: &FeatureSpec) -> ParsedFeature {
    let sections = sections(source);
    let mut parsed = ParsedFeature::default();
    let mut add = |kind, name: &str, text: String| {
        parsed
            .items
            .entry((kind, name.to_owned()))
            .or_default()
            .push(text);
    };
    // Rules can share a title, so each takes the next section that has it.
    let mut descriptions: BTreeMap<&str, VecDeque<&String>> = BTreeMap::new();
    for (heading, body) in &sections {
        if let Some(title) = heading.strip_prefix("Rule:") {
            descriptions
                .entry(title.trim())
                .or_default()
                .push_back(body);
        }
    }
    for rule in &feature.rules {
        let description = descriptions
            .get_mut(rule.as_str())
            .and_then(VecDeque::pop_front);
        add("rule", rule, description.cloned().unwrap_or_default());
    }
    for scenario in &feature.scenarios {
        add("scenario", &scenario.title, scenario_values(scenario));
    }
    for (field, tags) in &feature.declared {
        add("type", field, tags.clone());
    }
    if feature.machine.is_some() {
        add("type", SEQUENCE, "@stateful".to_owned());
    }
    for (_, body) in &sections {
        for tag in body.split("@enum(").skip(1) {
            let Some((field, variants)) =
                tag.split_once(')').and_then(|(tag, _)| tag.split_once(':'))
            else {
                continue;
            };
            let variants: Vec<&str> = variants.split(',').map(str::trim).collect();
            add("enum", field.trim(), variants.join(", "));
        }
    }
    parsed.ranges.clone_from(&feature.ranges);
    parsed.header = sections
        .iter()
        .filter(|(heading, _)| heading.is_empty() || heading.starts_with("Feature:"))
        .flat_map(|(heading, body)| [heading, "\n", body, "\n"])
        .collect();
    parsed
}

/// The heading line of each section, without Markdown marks, and the text up to the next one.
/// The text before the first heading has an empty heading.
fn sections(source: &str) -> Vec<(String, String)> {
    let mut sections = vec![(String::new(), String::new())];
    for line in source.trim_start_matches('\u{feff}').lines() {
        let line = line.trim();
        let heading = line.trim_start_matches('#').trim();
        if gherkin::section_heading(heading) {
            sections.push((heading.to_owned(), String::new()));
        } else if let Some((_, body)) = sections.last_mut()
            && !line.is_empty()
        {
            if !body.is_empty() {
                body.push(' ');
            }
            body.push_str(line);
        }
    }
    sections
}

fn diff_lean(path: &str, old: Option<&[u8]>, new: Option<&[u8]>, out: &mut Vec<Change>) {
    let parse = |source: &str| {
        let text = LeanText::read(source)?;
        let mut items = Items::new();
        for (name, statement) in lean_audit::theorem_statements(source, &text)? {
            items.entry(("theorem", name)).or_default().push(statement);
        }
        Ok((items, text.all()))
    };
    let Some(((old_items, old_code), (new_items, new_code))) =
        parse_sides(Kind::Lean, path, old, new, parse, out)
    else {
        return;
    };
    diff_items(path, old_items, new_items, out);
    let change = action(old.is_some(), new.is_some());
    if change != Action::Changed {
        out.push(Change::file(default_class(change), change, "lean", path));
    } else if old_code != new_code {
        out.push(Change::file(Class::Other, change, "lean", path).because(
            "definitions, proofs or statements changed. A theorem that uses a changed definition can mean something else with the same text",
        ));
    }
}

fn diff_corpus(path: &str, old: Option<&[u8]>, new: Option<&[u8]>, out: &mut Vec<Change>) {
    let lines = |bytes: Option<&[u8]>| -> Vec<String> {
        String::from_utf8_lossy(bytes.unwrap_or_default())
            .lines()
            .map(|line| line.trim().to_owned())
            .filter(|line| !line.is_empty())
            .collect()
    };
    let mut counts: BTreeMap<String, isize> = BTreeMap::new();
    for line in lines(new) {
        *counts.entry(line).or_default() += 1;
    }
    for line in lines(old) {
        *counts.entry(line).or_default() -= 1;
    }
    let total = |sign: isize| -> isize { counts.values().map(|n| (n * sign).max(0)).sum() };
    let first = |sign: isize| {
        counts
            .iter()
            .find(|(_, n)| **n * sign > 0)
            .map(|(line, _)| line.as_str())
    };
    let (removed, added) = (total(-1), total(1));
    if removed > 0 {
        out.push(
            Change::file(Class::Weakening, Action::Removed, "corpus", path)
                .texts(first(-1), None)
                .because(format!("{removed} lines removed, the first is shown")),
        );
    }
    if added > 0 {
        out.push(
            Change::file(Class::Addition, Action::Added, "corpus", path)
                .texts(None, first(1))
                .because(format!("{added} lines added, the first is shown")),
        );
    }
    if removed == 0 && added == 0 {
        let (old, new) = (old.is_some(), new.is_some());
        let class = if new { Class::Other } else { Class::Weakening };
        out.push(file_change(Kind::Corpus, class, old, new, path));
    }
}

/// Suites by name and every other key by its dotted path, each as JSON text.
#[derive(Default)]
struct ParsedConfig {
    suites: Option<BTreeMap<String, String>>,
    settings: BTreeMap<String, String>,
}

fn parse_config(source: &str) -> Result<ParsedConfig, String> {
    let table: toml::Table = source
        .parse()
        .map_err(|err: toml::de::Error| err.message().to_owned())?;
    let mut parsed = ParsedConfig::default();
    for (key, value) in &table {
        match value {
            toml::Value::Table(suites) if key == "suites" => {
                let mut texts = BTreeMap::new();
                for (name, suite) in suites {
                    texts.insert(name.clone(), toml_text(suite)?);
                }
                parsed.suites = Some(texts);
            }
            value => flatten(key, value, &mut parsed.settings)?,
        }
    }
    Ok(parsed)
}

fn toml_text(value: &toml::Value) -> Result<String, String> {
    serde_json::to_string(value).map_err(|err| err.to_string())
}

fn flatten(
    key: &str,
    value: &toml::Value,
    out: &mut BTreeMap<String, String>,
) -> Result<(), String> {
    if let toml::Value::Table(table) = value {
        for (name, value) in table {
            flatten(&format!("{key}.{name}"), value, out)?;
        }
    } else {
        out.insert(key.to_owned(), toml_text(value)?);
    }
    Ok(())
}

fn diff_config(path: &str, old: Option<&[u8]>, new: Option<&[u8]>, out: &mut Vec<Change>) {
    let Some((before, after)) = parse_sides(Kind::Config, path, old, new, parse_config, out) else {
        return;
    };
    if before.suites.is_none() && after.suites.is_some() {
        out.push(
            Change::file(Class::Weakening, Action::Added, "setting", path)
                .named("suites")
                .because("a [suites] table turns automatic suite detection off"),
        );
    }
    let suites = |suites: Option<BTreeMap<String, String>>| -> Items {
        suites
            .unwrap_or_default()
            .into_iter()
            .map(|(name, text)| (("suite", name), vec![text]))
            .collect()
    };
    diff_items(path, suites(before.suites), suites(after.suites), out);
    let keys: BTreeSet<&String> = before
        .settings
        .keys()
        .chain(after.settings.keys())
        .collect();
    for key in keys {
        let old = before.settings.get(key).map(String::as_str);
        let new = after.settings.get(key).map(String::as_str);
        if old == new {
            continue;
        }
        let change = action(old.is_some(), new.is_some());
        let mut item = Change::file(setting_class(key, old, new), change, "setting", path)
            .named(key)
            .texts(old, new);
        match key.as_str() {
            "require_suites"
            | "hook.unsure"
            | "max_parallel_suites"
            | "openspec.capabilities"
            | "strength.enabled"
            | "strength.min_percent"
            | "version" => {}
            "openspec.changes" | "openspec.root" => {
                item = item.because("the requirements and scenarios this affects are listed");
            }
            _ => item = item.because("whether this loosens verification is not known"),
        }
        out.push(item);
    }
}

/// A setting this command does not know counts as loosened.
fn setting_class(key: &str, old: Option<&str>, new: Option<&str>) -> Class {
    let (default, strict) = match key {
        "require_suites" => ("false", "true"),
        "hook.unsure" => ("\"ask\"", "\"ask\""),
        "openspec.capabilities" => return capabilities_class(old, new),
        // How many suites run at once changes the speed of a run, not what it checks. Which
        // requirements are verified now is compared by `diff_openspec`.
        "max_parallel_suites" | "openspec.changes" | "openspec.root" | "version" => {
            return Class::Other;
        }
        "strength.min_percent" => return threshold_class(old, new),
        "strength.enabled" => ("true", "true"),
        _ => return Class::Weakening,
    };
    let (old, new) = (old.unwrap_or(default), new.unwrap_or(default));
    if old == new {
        Class::Other
    } else if new == strict {
        Class::Addition
    } else {
        Class::Weakening
    }
}

/// A lower share of noticed faults asks for less.
fn threshold_class(old: Option<&str>, new: Option<&str>) -> Class {
    let percent = |text: Option<&str>| text.map_or(Some(0), |text| text.parse::<u8>().ok());
    match (percent(old), percent(new)) {
        (Some(old), Some(new)) if new > old => Class::Addition,
        (Some(old), Some(new)) if new == old => Class::Other,
        _ => Class::Weakening,
    }
}

/// A capability that is no longer listed is no longer verified.
fn capabilities_class(old: Option<&str>, new: Option<&str>) -> Class {
    let list = |text: Option<&str>| {
        text.map_or_else(
            || Some(Capabilities::Listed(Vec::new())),
            |text| serde_json::from_str(text).ok(),
        )
    };
    match (list(old), list(new)) {
        (Some(Capabilities::Listed(_)), Some(Capabilities::All(_))) => Class::Addition,
        (Some(Capabilities::Listed(old)), Some(Capabilities::Listed(new))) => {
            if !old.iter().all(|id| new.contains(id)) {
                Class::Weakening
            } else if new.len() > old.len() {
                Class::Addition
            } else {
                Class::Other
            }
        }
        _ => Class::Weakening,
    }
}

// ---------------------------------------------------------------------------------------------
// Rendering

pub(crate) fn path_text(path: &[u8]) -> String {
    std::str::from_utf8(path).map_or_else(|_| path.escape_ascii().to_string(), str::to_owned)
}

/// Makes control, invisible and direction-changing characters visible, so spec text can neither
/// drive a terminal nor hide a difference.
pub(crate) fn sanitize(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for ch in text.chars() {
        let hidden = matches!(
            u32::from(ch),
            0x00ad
                | 0x061c
                | 0x115f..=0x1160
                | 0x180e
                | 0x200b..=0x200f
                | 0x2028..=0x202e
                | 0x2060..=0x206f
                | 0x3164
                | 0xfe00..=0xfe0f
                | 0xfeff
                | 0xffa0
                | 0xe0000..=0xe0fff
        );
        if ch.is_control() {
            out.extend(ch.escape_default());
        } else if hidden {
            out.extend(ch.escape_unicode());
        } else {
            out.push(ch);
        }
    }
    out
}

fn clip(text: &str, max: usize) -> String {
    clip_from(&sanitize(text), 0, max)
}

fn clip_from(text: &str, start: usize, max: usize) -> String {
    let mut chars = text.chars().skip(start);
    let mut out = String::from(if start > 0 { "…" } else { "" });
    out.extend(chars.by_ref().take(max));
    if chars.next().is_some() {
        out.push('…');
    }
    out
}

/// Both texts, clipped to a window that starts shortly before their first difference.
fn clip_pair(before: Option<&str>, after: Option<&str>) -> (Option<String>, Option<String>) {
    let (before, after) = (before.map(sanitize), after.map(sanitize));
    let start = match (&before, &after) {
        (Some(before), Some(after)) => {
            let same = before
                .chars()
                .zip(after.chars())
                .take_while(|(a, b)| a == b)
                .count();
            if same > MAX_TEXT_CHARS / 2 {
                same - MAX_TEXT_CHARS / 4
            } else {
                0
            }
        }
        _ => 0,
    };
    let window = |text: Option<String>| text.map(|text| clip_from(&text, start, MAX_TEXT_CHARS));
    (window(before), window(after))
}

fn headline(summary: &Summary) -> String {
    let plural = |n: usize| if n == 1 { "" } else { "s" };
    let behind = match summary.behind {
        0 => String::new(),
        n => format!("lacks {n} change{} of the base", plural(n)),
    };
    let Summary {
        weakening,
        other,
        addition,
        ..
    } = *summary;
    if weakening + other + addition == 0 {
        return if behind.is_empty() {
            "no changes".into()
        } else {
            behind
        };
    }
    let separator = if behind.is_empty() { "" } else { ", " };
    format!(
        "{weakening} possible weakening{}, {other} other change{}, {addition} addition{}{separator}{behind}",
        plural(weakening),
        plural(other),
        plural(addition)
    )
}

fn compared(report: &DiffReport, quote: impl Fn(&str) -> String) -> String {
    let bases: Vec<String> = report
        .merge_bases
        .iter()
        .map(|commit| quote(&commit[..12.min(commit.len())]))
        .collect();
    let base = report.base.name.as_deref().unwrap_or(&report.base.commit);
    let head = report.head.name.as_deref().map_or_else(
        || "the working tree".to_owned(),
        |name| quote(&clip(name, MAX_NAME_CHARS)),
    );
    format!(
        "Compared {head} with {}, the merge base with {}.",
        bases.join(" and "),
        quote(&clip(base, MAX_NAME_CHARS))
    )
}

/// The changes by section, in order of importance.
fn sections_of(report: &DiffReport) -> [(&'static str, Vec<&Change>); 4] {
    let of = |class| {
        report
            .changes
            .iter()
            .filter(|change| change.class == class)
            .collect()
    };
    [
        ("Possible weakenings", of(Class::Weakening)),
        (
            "Changes of the base that this version lacks",
            report.behind.iter().collect(),
        ),
        ("Other changes", of(Class::Other)),
        ("Additions", of(Class::Addition)),
    ]
}

/// One change as a list item. `quote` wraps each piece of text that comes from the repository.
fn render_change(change: &Change, quote: impl Fn(&str) -> String) -> String {
    let mut out = format!("- {} {}", change.action.label(), change.kind);
    if let Some(name) = &change.name {
        let _ = write!(out, " {}", quote(&clip(name, MAX_NAME_CHARS)));
    }
    let place = if change.name.is_some() { " in" } else { "" };
    let _ = writeln!(
        out,
        "{place} {}",
        quote(&clip(&change.path, MAX_NAME_CHARS))
    );
    let (before, after) = clip_pair(change.before.as_deref(), change.after.as_deref());
    for (label, text) in [("before", before), ("after", after)] {
        if let Some(text) = text {
            let _ = writeln!(out, "  - {label}: {}", quote(&text));
        }
    }
    if let Some(detail) = &change.detail {
        let _ = writeln!(out, "  - note: {detail}");
    }
    if let Some(error) = &change.error {
        let _ = writeln!(out, "  - error: {}", quote(&clip(error, MAX_TEXT_CHARS)));
    }
    out
}

fn render_human(report: &DiffReport) -> String {
    let plain = |text: &str| text.to_owned();
    let mut out = format!(
        "Spec diff: {}\n{}\n",
        headline(&report.summary),
        compared(report, plain)
    );
    for note in &report.notes {
        let _ = writeln!(out, "Note: {}", note.render(plain));
    }
    for (title, changes) in sections_of(report) {
        if !changes.is_empty() {
            let _ = writeln!(out, "\n{title}");
        }
        for change in changes {
            out.push_str(&render_change(change, plain));
        }
    }
    let _ = writeln!(
        out,
        "\n{DISCLAIMER}\nTheorem statements are compared as text."
    );
    out
}

/// A Markdown code span. Its content is literal, so HTML, links, mentions and emphasis in it stay
/// text. `clip` already made line breaks visible, so the content cannot leave its line.
fn code_span(text: &str) -> String {
    let mut longest = 0;
    let mut run = 0;
    for ch in text.chars() {
        run = if ch == '`' { run + 1 } else { 0 };
        longest = longest.max(run);
    }
    let fence = "`".repeat(longest + 1);
    let pad = if text.is_empty() || text.starts_with(['`', ' ']) || text.ends_with(['`', ' ']) {
        " "
    } else {
        ""
    };
    format!("{fence}{pad}{text}{pad}{fence}")
}

fn render_github(report: &DiffReport) -> String {
    let mut out = format!(
        "### Spec diff: {}\n\n{}\n{DISCLAIMER} Theorem statements are compared as text.\n",
        headline(&report.summary),
        compared(report, code_span)
    );
    for note in &report.notes {
        let _ = write!(out, "\n**Note:** {}\n", note.render(code_span));
    }
    // Sections are in order of importance, so the cap drops additions first.
    let mut hidden = 0;
    for (index, (title, changes)) in sections_of(report).into_iter().enumerate() {
        if changes.is_empty() {
            continue;
        }
        let mut body = String::new();
        for change in &changes {
            let item = render_change(change, code_span);
            if hidden > 0 || out.len() + body.len() + item.len() > MAX_GITHUB_BYTES {
                hidden += 1;
            } else {
                body.push_str(&item);
            }
        }
        if body.is_empty() {
            continue;
        }
        if index == 0 {
            let _ = write!(out, "\n**{title}**\n\n{body}");
        } else {
            let _ = write!(
                out,
                "\n<details><summary>{title} ({})</summary>\n\n{body}\n</details>\n",
                changes.len()
            );
        }
    }
    if hidden > 0 {
        let _ = write!(
            out,
            "\n**{hidden} more not shown.** Run `bluffproof diff` for the full list.\n"
        );
    }
    out
}
