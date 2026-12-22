//! `bluffproof diff`: which specs, theorem statements and verification settings changed since the
//! merge base. It compares text for a human reviewer and does not judge meaning. A comparison
//! that cannot be made is an error, never an empty report.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::{OsStr, OsString};
use std::fmt::Write as _;
use std::fs;
use std::io::{self, ErrorKind, Write as _};
use std::os::unix::ffi::{OsStrExt as _, OsStringExt as _};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::str::FromStr;

use serde::Serialize;

use crate::config::{Capabilities, Config, OpenSpecConfig};
use crate::diagnostics::Code;
use crate::gherkin::openspec::{self, Capability, Tree};
use crate::gherkin::{self, FeatureSpec};
use crate::lean_audit;

const SCHEMA_VERSION: u32 = 1;
const DISCLAIMER: &str = "This compares text and flags changes for a human to review. It does not judge what a change means.";
/// Leaves room for the verification report in a 65,536-character GitHub comment.
const MAX_GITHUB_BYTES: usize = 20_000;
const MAX_NAME_CHARS: usize = 160;
const MAX_TEXT_CHARS: usize = 300;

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
    notes: Vec<String>,
    disclaimer: &'static str,
}

/// Exits 0, 1 for a weakening under `--fail-on-weakening`, and 2 when the comparison or its
/// output failed.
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
    let mut stdout = io::stdout().lock();
    if let Err(err) = stdout
        .write_all(text.as_bytes())
        .and_then(|()| stdout.flush())
    {
        eprintln!("error: cannot write the diff: {err}");
        return 2;
    }
    code
}

pub(crate) fn json_text(value: &impl Serialize) -> String {
    serde_json::to_string_pretty(value).map_or_else(
        |err| format!("{{\"error\": \"{err}\"}}\n"),
        |text| text + "\n",
    )
}

fn compare(cwd: &Path, root: &Path, options: &DiffOptions) -> Result<DiffReport, String> {
    let git = Git::open(root)?;
    let base = git.commit("--base", &options.base)?;
    let head_name = options.head.as_deref();
    let head = git.commit("--head", head_name.unwrap_or("HEAD"))?;
    let merge_bases = git.merge_bases(&options.base, &base, &head)?;

    let mut scope = Scope::new(root)?;
    if let Some(config) = &options.config {
        scope.add_config(&git, cwd, config)?;
    }
    let sides = |scope: &Scope| -> Result<(Snapshot, Vec<Snapshot>), String> {
        let after = if options.head.is_some() {
            git.tree(&head, &scope.paths)?
        } else {
            git.working_tree(scope)?
        };
        let before = merge_bases
            .iter()
            .map(|merge_base| git.tree(merge_base, &scope.paths))
            .collect::<Result<_, _>>()?;
        Ok((after, before))
    };
    let (mut after, mut befores) = sides(&scope)?;
    // Either side's config may keep OpenSpec in another directory.
    let roots: Vec<PathBuf> = befores
        .iter()
        .chain([&after])
        .filter_map(|snapshot| openspec_config(&scope, snapshot).ok().flatten())
        .map(|config| config.root().to_path_buf())
        .collect();
    if scope.add_openspec_roots(roots) {
        (after, befores) = sides(&scope)?;
    }

    let mut notes = Vec::new();
    let mut changes = BTreeSet::new();
    for (merge_base, before) in merge_bases.iter().zip(&befores) {
        if before.is_empty() && after.is_empty() {
            return Err(format!(
                "found no Bluffproof files in {} or in commit {merge_base}. Run the command inside the project",
                sanitize(&root.display().to_string())
            ));
        }
        if let Some(config) = &scope.extra_config
            && !before.contains_key(config)
            && !after.contains_key(config)
        {
            return Err(format!(
                "--config {} is in neither side of the comparison",
                sanitize(&path_text(config))
            ));
        }
        if before.is_empty() {
            notes.push(format!(
                "Commit {merge_base} has no Bluffproof files at this path, so everything counts as added. If the project moved, compare its old directory by hand."
            ));
        }
        changes.extend(diff_snapshots(&scope, before, &after));
    }
    if merge_bases.len() > 1 {
        notes.push(
            "The history has several merge bases. Changes against each of them are listed.".into(),
        );
    }

    let changes: Vec<Change> = changes.into_iter().collect();
    let count = |class| {
        changes
            .iter()
            .filter(|change| change.class == class)
            .count()
    };
    Ok(DiffReport {
        schema_version: SCHEMA_VERSION,
        status: if changes.is_empty() {
            "unchanged"
        } else {
            "changed"
        },
        summary: Summary {
            weakening: count(Class::Weakening),
            other: count(Class::Other),
            addition: count(Class::Addition),
        },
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
        changes,
        notes,
        disclaimer: DISCLAIMER,
    })
}

// ---------------------------------------------------------------------------------------------
// Git

/// A file of one side. Line endings are normalized, because a checkout may convert them.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Entry {
    File(Vec<u8>),
    /// A symlink's target or a submodule's commit.
    Pointer(Vec<u8>),
}

impl Entry {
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

pub(crate) struct Git {
    pub(crate) top: PathBuf,
}

struct Scope {
    /// The project directory from the top of the repository, empty or ending in `/`.
    prefix: Vec<u8>,
    paths: Vec<Vec<u8>>,
    configs: BTreeSet<Vec<u8>>,
    /// The `OpenSpec` directories of both sides, from the project directory.
    openspec: BTreeSet<PathBuf>,
    /// The file `--config` names, unless it is the default one.
    extra_config: Option<Vec<u8>>,
}

impl Scope {
    fn new(root: &Path) -> Result<Self, String> {
        let prefix = git_in(root, &["rev-parse", "--show-prefix"])?;
        let prefix = one_line(&prefix.stdout).to_vec();
        let within = |name: &str| [&prefix, name.as_bytes()].concat();
        let config = within(".bluffproof.toml");
        Ok(Self {
            paths: vec![
                within("specs"),
                within("formal"),
                within("openspec"),
                config.clone(),
            ],
            configs: BTreeSet::from([config]),
            openspec: BTreeSet::from([PathBuf::from("openspec")]),
            extra_config: None,
            prefix,
        })
    }

    /// Whether any of `roots` was not compared yet.
    fn add_openspec_roots(&mut self, roots: Vec<PathBuf>) -> bool {
        let mut added = false;
        for root in roots {
            let path = [&self.prefix, root.as_os_str().as_bytes()].concat();
            if self.openspec.insert(root) {
                self.paths.push(path);
                added = true;
            }
        }
        added
    }

    fn add_config(&mut self, git: &Git, cwd: &Path, config: &Path) -> Result<(), String> {
        let shown = sanitize(&config.display().to_string());
        let joined = cwd.join(config);
        let name = joined
            .file_name()
            .ok_or_else(|| format!("--config {shown} does not name a file"))?;
        let dir = joined.parent().unwrap_or(cwd);
        let dir = fs::canonicalize(dir)
            .map_err(|err| format!("cannot resolve the directory of --config {shown}: {err}"))?;
        let path = dir.join(name);
        let path = path.strip_prefix(&git.top).map_err(|_| {
            format!("--config {shown} is outside the Git repository, so it has no base version")
        })?;
        let path = path.as_os_str().as_bytes().to_vec();
        if self.configs.insert(path.clone()) {
            self.paths.push(path.clone());
            self.extra_config = Some(path);
        }
        Ok(())
    }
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

fn git_output(dir: &Path, args: &[&str]) -> Result<Output, String> {
    git_command(dir)
        .args(args)
        .output()
        .map_err(|err| format!("cannot run git: {err}"))
}

fn git_in(dir: &Path, args: &[&str]) -> Result<Output, String> {
    let output = git_output(dir, args)?;
    if output.status.success() {
        return Ok(output);
    }
    Err(git_failure(args[0], &output))
}

pub(crate) fn git_failure(name: &str, output: &Output) -> String {
    format!(
        "git {name} failed ({}): {}",
        output.status,
        sanitize(String::from_utf8_lossy(&output.stderr).trim())
    )
}

fn one_line(bytes: &[u8]) -> &[u8] {
    bytes.strip_suffix(b"\n").unwrap_or(bytes)
}

pub(crate) fn records(bytes: &[u8]) -> impl Iterator<Item = &[u8]> {
    bytes
        .split(|&byte| byte == 0)
        .filter(|record| !record.is_empty())
}

pub(crate) fn is_oid(text: &str) -> bool {
    matches!(text.len(), 40 | 64) && text.bytes().all(|byte| byte.is_ascii_hexdigit())
}

impl Git {
    fn open(root: &Path) -> Result<Self, String> {
        let output = git_in(root, &["rev-parse", "--show-toplevel"])
            .map_err(|err| format!("bluffproof diff needs a Git working tree. {err}"))?;
        let top = one_line(&output.stdout);
        if top.is_empty() {
            return Err("bluffproof diff needs a Git working tree".into());
        }
        Ok(Self {
            top: PathBuf::from(OsString::from_vec(top.to_vec())),
        })
    }

    fn is_shallow(&self) -> Result<bool, String> {
        let output = git_in(&self.top, &["rev-parse", "--is-shallow-repository"])?;
        Ok(one_line(&output.stdout) != b"false")
    }

    pub(crate) fn commit(&self, flag: &str, name: &str) -> Result<String, String> {
        if name.is_empty() || name.starts_with('-') || name.chars().any(char::is_control) {
            return Err(format!(
                "{flag} must name a branch, tag or commit, not {:?}",
                sanitize(name)
            ));
        }
        let spec = format!("{name}^{{commit}}");
        let output = git_output(&self.top, &["rev-parse", "--verify", "--quiet", &spec])?;
        let commit = String::from_utf8_lossy(one_line(&output.stdout)).into_owned();
        if output.status.success() && is_oid(&commit) {
            return Ok(commit);
        }
        Err(format!(
            "cannot find the commit of {flag} {:?}. Fetch it with:\n  {}",
            sanitize(name),
            fetch_command(name, self.is_shallow()?)
        ))
    }

    /// The best common ancestors. A shallow clone hides history, so there only an answer that
    /// more history cannot change is accepted: one commit being an ancestor of the other.
    pub(crate) fn merge_bases(
        &self,
        name: &str,
        base: &str,
        head: &str,
    ) -> Result<Vec<String>, String> {
        // The commit object keeps its parents even where a shallow clone cuts them off. The merge
        // commit GitHub checks out for a pull request is such a commit.
        if base == head || self.parents(head)?.iter().any(|parent| parent == base) {
            return Ok(vec![base.to_owned()]);
        }
        let shallow = self.is_shallow()?;
        let args = ["merge-base", "--all", base, head];
        let output = git_output(&self.top, &args)?;
        if !output.status.success() && output.status.code() != Some(1) {
            return Err(git_failure(args[0], &output));
        }
        let mut found: Vec<String> = String::from_utf8_lossy(&output.stdout)
            .lines()
            .map(str::to_owned)
            .collect();
        found.sort();
        let certain = matches!(&found[..], [only] if only == base || only == head);
        if shallow && !certain {
            return Err(format!(
                "this shallow clone does not hold the history between {:?} and the compared commit. Fetch it with:\n  {}\nWith actions/checkout, set `fetch-depth: 0`.",
                sanitize(name),
                fetch_command(name, true)
            ));
        }
        if found.is_empty() || !found.iter().all(|commit| is_oid(commit)) {
            return Err(format!(
                "{:?} and the compared commit have no merge base. If history is missing, fetch it with:\n  {}",
                sanitize(name),
                fetch_command(name, false)
            ));
        }
        Ok(found)
    }

    pub(crate) fn parents(&self, commit: &str) -> Result<Vec<String>, String> {
        let output = git_in(&self.top, &["cat-file", "commit", commit])?;
        Ok(String::from_utf8_lossy(&output.stdout)
            .lines()
            .take_while(|line| !line.is_empty())
            .filter_map(|line| line.strip_prefix("parent "))
            .map(str::to_owned)
            .collect())
    }

    fn list(&self, args: &[&str], paths: &[Vec<u8>]) -> Result<Vec<u8>, String> {
        let output = git_command(&self.top)
            .args(args)
            .arg("--")
            .args(paths.iter().map(|path| OsStr::from_bytes(path)))
            .output()
            .map_err(|err| format!("cannot run git: {err}"))?;
        if output.status.success() {
            return Ok(output.stdout);
        }
        Err(git_failure(args[0], &output))
    }

    fn tree(&self, commit: &str, paths: &[Vec<u8>]) -> Result<Snapshot, String> {
        let listing = self.list(&["ls-tree", "-r", "-z", "--full-tree", commit], paths)?;
        let mut snapshot = Snapshot::new();
        let mut blobs = Vec::new();
        for record in records(&listing) {
            let (mode, oid, path) = parse_record(record, 2)?;
            if mode == "160000" {
                snapshot.insert(path, Entry::Pointer(oid.into_bytes()));
            } else {
                blobs.push((path, mode == "120000", oid));
            }
        }
        let contents = self.blobs(
            &blobs
                .iter()
                .map(|(_, _, oid)| oid.as_str())
                .collect::<Vec<_>>(),
        )?;
        for ((path, link, _), bytes) in blobs.into_iter().zip(contents) {
            let entry = if link {
                Entry::Pointer(bytes)
            } else {
                Entry::file(&bytes)
            };
            snapshot.insert(path, entry);
        }
        Ok(snapshot)
    }

    fn blobs(&self, oids: &[&str]) -> Result<Vec<Vec<u8>>, String> {
        let objects = read_objects(git_command(&self.top), oids)?;
        oids.iter()
            .zip(objects)
            .map(|(oid, (kind, bytes))| {
                if kind == "blob" {
                    Ok(bytes)
                } else {
                    Err(format!("object {oid} is a {kind}, not a file"))
                }
            })
            .collect()
    }

    /// Tracked files as they are on disk, and untracked files Git does not ignore.
    fn working_tree(&self, scope: &Scope) -> Result<Snapshot, String> {
        let mut snapshot = Snapshot::new();
        let tracked = self.list(&["ls-files", "-s", "-z"], &scope.paths)?;
        let mut paths = BTreeSet::new();
        for record in records(&tracked) {
            let (mode, oid, path) = parse_record(record, 1)?;
            if mode == "160000" {
                snapshot.insert(path, Entry::Pointer(oid.into_bytes()));
            } else {
                paths.insert(path);
            }
        }
        let untracked = self.list(
            &["ls-files", "-o", "--exclude-standard", "-z"],
            &scope.paths,
        )?;
        let build = [&scope.prefix[..], b"formal/.lake/"].concat();
        paths.extend(
            records(&untracked)
                .filter(|path| !path.starts_with(&build))
                .map(<[u8]>::to_vec),
        );
        for path in paths {
            if let Some(entry) = self.read(&path)? {
                snapshot.insert(path, entry);
            }
        }
        Ok(snapshot)
    }

    fn read(&self, path: &[u8]) -> Result<Option<Entry>, String> {
        let relative = Path::new(OsStr::from_bytes(path));
        let full = self.top.join(relative);
        let failed = |err: io::Error| {
            format!(
                "cannot read {}: {err}",
                sanitize(&full.display().to_string())
            )
        };
        // Git sees a file below a symlinked directory as deleted.
        for dir in relative.ancestors().skip(1) {
            match fs::symlink_metadata(self.top.join(dir)) {
                Ok(meta) if meta.is_dir() => {}
                Ok(_) => return Ok(None),
                Err(err) if err.kind() == ErrorKind::NotFound => return Ok(None),
                Err(err) => return Err(failed(err)),
            }
        }
        let meta = match fs::symlink_metadata(&full) {
            Ok(meta) => meta,
            Err(err) if err.kind() == ErrorKind::NotFound => return Ok(None),
            Err(err) => return Err(failed(err)),
        };
        if meta.is_symlink() {
            let target = fs::read_link(&full).map_err(failed)?;
            return Ok(Some(Entry::Pointer(target.into_os_string().into_vec())));
        }
        if !meta.is_file() {
            return Ok(None);
        }
        fs::read(&full)
            .map(|bytes| Some(Entry::file(&bytes)))
            .map_err(failed)
    }
}

/// `<mode> <type or oid> <oid or stage>\t<path>`, as `ls-tree` and `ls-files -s` print it.
fn parse_record(record: &[u8], oid_field: usize) -> Result<(String, String, Vec<u8>), String> {
    let malformed = || {
        format!(
            "unexpected git output: {}",
            sanitize(&String::from_utf8_lossy(record))
        )
    };
    let tab = record
        .iter()
        .position(|&byte| byte == b'\t')
        .ok_or_else(malformed)?;
    let head = std::str::from_utf8(&record[..tab]).map_err(|_| malformed())?;
    let fields: Vec<&str> = head.split(' ').collect();
    match (fields.first(), fields.get(oid_field)) {
        (Some(mode), Some(oid)) if is_oid(oid) => Ok((
            (*mode).to_owned(),
            (*oid).to_owned(),
            record[tab + 1..].to_vec(),
        )),
        _ => Err(malformed()),
    }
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
    let request: String = oids.iter().flat_map(|oid| [*oid, "\n"]).collect();
    // Git answers while it reads, so the request is written beside the reader.
    let writer = std::thread::spawn(move || stdin.write_all(request.as_bytes()));
    let output = child
        .wait_with_output()
        .map_err(|err| format!("cannot read git cat-file: {err}"))?;
    let written = writer.join().is_ok_and(|result| result.is_ok());
    if !output.status.success() || !written {
        return Err(git_failure("cat-file", &output));
    }
    let mut rest = &output.stdout[..];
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

fn fetch_command(name: &str, shallow: bool) -> String {
    let unshallow = if shallow { " --unshallow" } else { "" };
    let name = name.strip_prefix("origin/").unwrap_or(name);
    // Only a plain name is safe to paste into a shell.
    let plain = name
        .bytes()
        .all(|byte| byte.is_ascii_alphanumeric() || b"/._-".contains(&byte))
        && !name.starts_with("HEAD");
    if plain {
        format!("git fetch{unshallow} origin {name}")
    } else {
        format!("git fetch{unshallow} origin")
    }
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
        let relative = path.strip_prefix(&scope.prefix[..]).unwrap_or(path);
        let relative = String::from_utf8_lossy(relative);
        let name = relative.rsplit('/').next().unwrap_or_default();
        let ends = |suffix: &str| name.to_ascii_lowercase().ends_with(suffix);
        for root in &scope.openspec {
            if let Ok(rest) = Path::new(&*relative).strip_prefix(root) {
                return if rest.starts_with("changes") {
                    Self::Plain("openspec")
                } else {
                    Self::OpenSpec
                };
            }
        }
        if let Some(rest) = relative.strip_prefix("specs/") {
            return if gherkin::feature_stem(Path::new(name)).is_some() {
                Self::Feature
            } else if rest.starts_with("corpus/") && ends(".jsonl") {
                Self::Corpus
            } else if ends(".md") && !name.eq_ignore_ascii_case("README.md") {
                Self::Spec
            } else {
                Self::Plain("file")
            };
        }
        if let Some(rest) = relative.strip_prefix("formal/") {
            return match rest {
                "lean-toolchain" => Self::Build("toolchain"),
                "lakefile.toml" | "lakefile.lean" => Self::Build("lakefile"),
                "lake-manifest.json" => Self::Build("manifest"),
                _ if ends(".lean") => Self::Lean,
                _ => Self::Plain("file"),
            };
        }
        Self::Plain("file")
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
        let shown = path_text(path);
        let kind = Kind::of(scope, path);
        if old.is_some()
            && new.is_some()
            && let Some(text_only) = compared.get(path)
        {
            if *text_only {
                out.push(
                    Change::file(Class::Other, Action::Changed, "openspec", &shown)
                        .because("text outside the requirements and the scenario values changed"),
                );
            }
            continue;
        }
        let (old, new) = match (old, new) {
            (Some(Entry::Pointer(_)), _) | (_, Some(Entry::Pointer(_))) => {
                out.push(
                    file_change(kind, Class::Weakening, old.is_some(), new.is_some(), &shown)
                        .because("a symlink or submodule, compared by its target only"),
                );
                continue;
            }
            (old, new) => (file_bytes(old), file_bytes(new)),
        };
        match kind {
            Kind::Feature => diff_feature(&shown, old, new, &mut out),
            Kind::Lean => diff_lean(&shown, old, new, &mut out),
            Kind::Config => diff_config(&shown, old, new, &mut out),
            Kind::Corpus => diff_corpus(&shown, old, new, &mut out),
            Kind::Spec | Kind::OpenSpec | Kind::Build(_) | Kind::Plain(_) => {
                out.push(diff_file(scope, kind, before, &shown, old, new));
            }
        }
    }
    out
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
                let items =
                    |side: Option<&Capability>| side.map(openspec_items).unwrap_or_default();
                let (mut before, mut after) = (items(old), items(new));
                if old.is_some() && new.is_some() {
                    pair_types(&mut before, &mut after);
                }
                let listed = diff_items(&path_text(&main), before, after, out);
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

/// Requirements with their text, scenarios with their values, `@enum` variants, and the fields
/// that `@int` and `@optional` give a type.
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
    scope: &Scope,
    kind: Kind,
    before: &Snapshot,
    path: &str,
    old: Option<&[u8]>,
    new: Option<&[u8]>,
) -> Change {
    let mut class = default_class(action(old.is_some(), new.is_some()));
    if matches!(kind, Kind::Plain(_)) && class == Class::Weakening {
        class = Class::Other;
    }
    let change = file_change(kind, class, old.is_some(), new.is_some(), path);
    match kind {
        Kind::Build("lakefile") if old.is_none() => {
            // Lake reads lakefile.lean before lakefile.toml, so a second file replaces the first.
            let replaces = ["formal/lakefile.toml", "formal/lakefile.lean"]
                .iter()
                .any(|name| before.contains_key(&[&scope.prefix, name.as_bytes()].concat()));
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

fn diff_items(path: &str, mut before: Items, mut after: Items, out: &mut Vec<Change>) -> bool {
    let start = out.len();
    let keys: BTreeSet<_> = before.keys().chain(after.keys()).cloned().collect();
    for key in keys {
        let old = before.remove(&key).unwrap_or_default();
        let mut new = after.remove(&key).unwrap_or_default();
        let mut gone = Vec::new();
        for text in old {
            if let Some(index) = new.iter().position(|other| *other == text) {
                new.remove(index);
            } else {
                gone.push(text);
            }
        }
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
        return;
    }
    pair_types(&mut before.items, &mut after.items);
    let header_changed = before.header != after.header;
    let listed = diff_items(path, before.items, after.items, out);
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
    for (index, rule) in feature.rules.iter().enumerate() {
        let nth = feature.rules[..index]
            .iter()
            .filter(|other| *other == rule)
            .count();
        let description = sections
            .iter()
            .filter(|(heading, _)| {
                heading
                    .strip_prefix("Rule:")
                    .is_some_and(|title| title.trim() == rule)
            })
            .nth(nth)
            .map(|(_, body)| body.clone())
            .unwrap_or_default();
        add("rule", rule, description);
    }
    for scenario in &feature.scenarios {
        add("scenario", &scenario.title, scenario_values(scenario));
    }
    for (field, tags) in &feature.declared {
        add("type", field, tags.clone());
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
        let mut items = Items::new();
        for (name, statement) in lean_audit::theorem_statements(source)? {
            items
                .entry(("theorem", name))
                .or_default()
                .push(collapse(&statement));
        }
        let code = lean_audit::strip_lean_comments(source)?;
        Ok((
            items,
            collapse(&lean_audit::restore_escaped_idents(source, &code)),
        ))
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

/// Collapses whitespace outside string literals and `«...»` names.
fn collapse(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut close = None;
    let mut escaped = false;
    let mut space = false;
    for ch in text.trim().chars() {
        if close.is_none() && ch.is_whitespace() {
            space = true;
            continue;
        }
        if std::mem::take(&mut space) {
            out.push(' ');
        }
        match close {
            Some(end) if ch == end && !escaped => close = None,
            None if ch == '«' => close = Some('»'),
            // `'"'` is a character, not the start of a string.
            None if ch == '"' && !out.ends_with('\'') => close = Some('"'),
            _ => {}
        }
        escaped = close == Some('"') && ch == '\\' && !escaped;
        out.push(ch);
    }
    out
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
            "require_suites" | "hook.unsure" | "max_parallel_suites" | "openspec.capabilities" => {}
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
        "max_parallel_suites" | "openspec.changes" | "openspec.root" => return Class::Other,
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
    let Summary {
        weakening,
        other,
        addition,
    } = *summary;
    if weakening + other + addition == 0 {
        return "no changes".into();
    }
    format!(
        "{weakening} possible weakening{}, {other} other change{}, {addition} addition{}",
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

const CLASSES: [(Class, &str); 3] = [
    (Class::Weakening, "Possible weakenings"),
    (Class::Other, "Other changes"),
    (Class::Addition, "Additions"),
];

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
        let _ = writeln!(out, "Note: {note}");
    }
    for (class, title) in CLASSES {
        let mut changes = report
            .changes
            .iter()
            .filter(|change| change.class == class)
            .peekable();
        if changes.peek().is_some() {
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
        let _ = write!(out, "\n**Note:** {note}\n");
    }
    // Classes are in order of importance, so the cap drops additions first.
    let mut hidden = 0;
    for (class, title) in CLASSES {
        let changes: Vec<&Change> = report
            .changes
            .iter()
            .filter(|change| change.class == class)
            .collect();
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
        if class == Class::Weakening {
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
