//! `bluffproof check-approved`: whether every protected file on disk is byte for byte the file of
//! a commit a human approved. The commit decides what is protected. Whatever cannot be compared
//! is an error, never a pass.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::io::{self, Write as _};
use std::path::Path;
use std::str::FromStr;

use serde::Serialize;

use crate::config::PathPattern;
use crate::diagnostics::{Code, Outcome, SCHEMA_VERSION, Stage};
use crate::repository::{
    Layout, Node, NodeKind, RepoPath, Repository, Start, TreeEntry, TreeFiles, TreeKind, Visit,
    file_name, join, owner, package_of_marker, packages, parent, resolve, shown, within,
};
use crate::spec_diff::{is_oid, json_text, sanitize};

const NOTES: [&str; 3] = [
    "Who made, signed or approved the commit is not checked. That is the caller's job.",
    "Only protected files are compared. The implementation may differ.",
    "The result is worth as much as the bluffproof and git programs that made it. Take both from a place the coding agent cannot write to.",
];

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum Format {
    #[default]
    Human,
    Json,
}

impl FromStr for Format {
    type Err = String;

    fn from_str(value: &str) -> Result<Self, String> {
        match value {
            "human" => Ok(Self::Human),
            "json" => Ok(Self::Json),
            other => Err(format!("unknown format '{other}' (expected human or json)")),
        }
    }
}

#[derive(Debug, Default)]
pub(crate) struct ApprovedOptions {
    pub(crate) commit: String,
    pub(crate) all: bool,
    pub(crate) format: Format,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "camelCase")]
enum ChangeKind {
    Added,
    Deleted,
    Changed,
    Mode,
    Symlink,
    NotRegular,
    Submodule,
}

impl ChangeKind {
    fn label(self) -> &'static str {
        match self {
            Self::Added => "added",
            Self::Deleted => "deleted",
            Self::Changed => "changed",
            Self::Mode => "mode",
            Self::Symlink => "symlink",
            Self::NotRegular => "not a file",
            Self::Submodule => "submodule",
        }
    }
}

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
struct Change {
    path: String,
    action: ChangeKind,
    #[serde(skip_serializing_if = "Option::is_none")]
    detail: Option<&'static str>,
}

impl Change {
    fn new(path: &[u8], action: ChangeKind) -> Self {
        Self {
            path: shown(path),
            action,
            detail: None,
        }
    }

    fn because(mut self, detail: &'static str) -> Self {
        self.detail = Some(detail);
        self
    }
}

/// Something in the checked directories that was not compared.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
struct Exclusion {
    path: String,
    kind: &'static str,
    reason: &'static str,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct PackageReport {
    path: String,
    decision: &'static str,
    protected_files: usize,
    changes: Vec<Change>,
    exclusions: Vec<Exclusion>,
    notes: Vec<String>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct ApprovedReport {
    schema_version: u32,
    command: &'static str,
    decision: &'static str,
    passed: bool,
    #[serde(flatten)]
    outcome: Outcome,
    commit: String,
    repository: String,
    packages: Vec<PackageReport>,
    notes: [&'static str; 3],
}

pub(crate) fn run_check_approved(cwd: &Path, options: &ApprovedOptions) -> i32 {
    let (text, code) = match check(cwd, options) {
        Ok(report) => {
            let text = match options.format {
                Format::Human => render(&report),
                Format::Json => json_text(&report),
            };
            (
                text,
                if report.passed {
                    0
                } else {
                    Code::Unapproved.exit_code()
                },
            )
        }
        Err(message) => {
            eprintln!("error: {message}");
            if options.format == Format::Human {
                return 2;
            }
            let details = serde_json::json!({"passed": false, "packages": []});
            let failure = Outcome::error("check-approved", Stage::CheckApproved, &message, details);
            (json_text(&failure), 2)
        }
    };
    print_report(&text, code)
}

/// Writes a report to stdout. A report nobody received is an error.
pub(crate) fn print_report(text: &str, code: i32) -> i32 {
    let mut stdout = io::stdout().lock();
    if let Err(err) = stdout
        .write_all(text.as_bytes())
        .and_then(|()| stdout.flush())
    {
        eprintln!("error: cannot write the report: {err}");
        return 2;
    }
    code
}

/// The path of a package as reports show it.
pub(crate) fn package_text(package: &[u8]) -> String {
    if package.is_empty() {
        ".".into()
    } else {
        shown(package)
    }
}

fn check(cwd: &Path, options: &ApprovedOptions) -> Result<ApprovedReport, String> {
    let commit = options.commit.to_ascii_lowercase();
    if !is_oid(&commit) {
        return Err(format!(
            "--commit needs a full commit hash of 40 or 64 hexadecimal digits, not {:?}. A branch, tag or short hash can be moved to another commit",
            sanitize(&options.commit)
        ));
    }
    let (repository, prefix) = Repository::find(cwd)?;
    let tree = repository.tree_files(&commit)?;
    let approved = packages(tree.keys());
    if approved.is_empty() {
        return Err(format!(
            "commit {commit} holds no Bluffproof package, so there is nothing to compare"
        ));
    }
    let selected: Vec<&RepoPath> = if options.all {
        approved.iter().collect()
    } else {
        // The commit says where packages are. A search on disk could be led to another one.
        vec![owner(&approved, &prefix).ok_or_else(|| {
            format!(
                "commit {commit} holds no Bluffproof package at or above {}. Its packages: {}. Change the directory or pass --all",
                package_text(&prefix),
                approved
                    .iter()
                    .map(|package| package_text(package))
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        })?]
    };
    let mut reports = Vec::new();
    for package in selected {
        let scope = Scope::new(&repository, &tree, &approved, package)
            .map_err(|err| format!("in commit {commit}: {err}"))?;
        reports.push(scope.compare()?);
    }
    if options.all && !approved.contains(&RepoPath::new()) {
        reports.extend(new_packages(&repository, &tree, &approved)?);
    }
    let differing: usize = reports.iter().map(|report| report.changes.len()).sum();
    let passed = differing == 0;
    let outcome = if passed {
        Outcome::default()
    } else {
        let message = format!("{differing} protected files differ from commit {commit}");
        Outcome::failed(Stage::CheckApproved, Code::Unapproved, &message)
    };
    Ok(ApprovedReport {
        schema_version: SCHEMA_VERSION,
        command: "check-approved",
        decision: decision(passed),
        passed,
        outcome,
        commit,
        repository: sanitize(&repository.top.display().to_string()),
        packages: reports,
        notes: NOTES,
    })
}

fn decision(passed: bool) -> &'static str {
    if passed { "identical" } else { "different" }
}

const NEW_PACKAGE: &str = "makes a package the approved commit does not have";

/// Packages on disk outside every approved package.
fn new_packages(
    repository: &Repository,
    tree: &TreeFiles,
    approved: &BTreeSet<RepoPath>,
) -> Result<Vec<PackageReport>, String> {
    let mut found: BTreeMap<RepoPath, Vec<Change>> = BTreeMap::new();
    repository.walk(b"", &mut |path, _| {
        if path == b".git" || approved.contains(path) {
            return Visit::Skip;
        }
        if let Some(package) = package_of_marker(path).filter(|_| !tree.contains_key(path)) {
            found
                .entry(package.to_vec())
                .or_default()
                .push(Change::new(path, ChangeKind::Added).because(NEW_PACKAGE));
        }
        Visit::Enter
    })?;
    Ok(found
        .into_iter()
        .map(|(package, changes)| PackageReport {
            path: package_text(&package),
            decision: decision(false),
            protected_files: 0,
            changes,
            exclusions: Vec::new(),
            notes: Vec::new(),
        })
        .collect())
}

// ---------------------------------------------------------------------------------------------
// What is protected

/// The files one approved package protects.
struct Scope<'a> {
    repository: &'a Repository,
    tree: &'a TreeFiles,
    packages: &'a BTreeSet<RepoPath>,
    package: &'a RepoPath,
    layout: Layout,
    /// Files, and directories with everything in them.
    roots: Vec<RepoPath>,
    /// The files among `roots` that the suites name.
    suite_files: BTreeSet<RepoPath>,
    patterns: Vec<PathPattern>,
    notes: Vec<String>,
}

/// One look at the disk.
#[derive(Default, PartialEq, Eq)]
struct Scan {
    found: BTreeMap<RepoPath, Node>,
    links: BTreeMap<RepoPath, bool>,
    new_markers: BTreeSet<RepoPath>,
    exclusions: BTreeSet<Exclusion>,
}

/// The names `compile` and `init` give to parity tests. Letter case is ignored, because on some
/// file systems it makes no difference.
fn is_oracle_test(path: &[u8]) -> bool {
    let name = file_name(path).to_ascii_lowercase();
    name.ends_with(b"_oracle.rs")
        || name.ends_with(b".oracle.test.ts")
        || (name.starts_with(b"test_") && name.ends_with(b"_oracle.py"))
}

fn within_any_case(path: &[u8], dir: &[u8]) -> bool {
    within(&path.to_ascii_lowercase(), &dir.to_ascii_lowercase())
}

impl<'a> Scope<'a> {
    fn new(
        repository: &'a Repository,
        tree: &'a TreeFiles,
        packages: &'a BTreeSet<RepoPath>,
        package: &'a RepoPath,
    ) -> Result<Self, String> {
        let layout = Layout::load(package, &|path| match tree.get(path) {
            Some(entry) if matches!(entry.kind, TreeKind::File { .. }) => {
                repository.blob(&entry.oid).map(Some)
            }
            Some(_) => Err(format!("{} is not a regular file", shown(path))),
            None => Ok(None),
        })?;
        for build in &layout.builds {
            let hides_source = tree
                .keys()
                .any(|path| within(path, build) && path.ends_with(b".lean"));
            if hides_source || layout.lake.contains(build) {
                return Err(format!(
                    "the Lake build directory {} holds source files, so its content cannot be left out",
                    shown(build)
                ));
            }
        }
        let mut roots = vec![join(package, b".bluffproof.toml"), layout.specs.clone()];
        roots.extend(layout.lake.iter().cloned());
        if let (Some(root), Some(openspec)) = (&layout.openspec, &layout.config.openspec) {
            roots.push(join(root, b"specs"));
            for change in &openspec.changes {
                let change = join(&join(root, b"changes"), change.as_bytes());
                roots.push(join(&change, b"proposal.md"));
                roots.push(join(&change, b"specs"));
            }
        }
        let mut suites = SuiteTests::default();
        for (name, suite) in layout.config.suites.iter().flatten() {
            suites.add(tree, package, name, suite);
        }
        roots.extend(suites.files.iter().chain(&suites.dirs).cloned());
        let patterns = layout.config.protect_patterns()?;
        for pattern in &patterns {
            if !tree.keys().any(|path| pattern.matches(path)) {
                return Err(format!(
                    "[protect] pattern \"{pattern}\" of {} matches no file",
                    package_text(package)
                ));
            }
        }
        let mut notes = suites.notes;
        let has_test = !suites.files.is_empty()
            || !suites.dirs.is_empty()
            || tree
                .keys()
                .any(|path| is_oracle_test(path) && owner(packages, path) == Some(package));
        if !has_test {
            notes.push(
                "No parity test is protected. If the package has one, name it under [protect] paths in .bluffproof.toml.".into(),
            );
        }
        Ok(Self {
            repository,
            tree,
            packages,
            package,
            layout,
            roots,
            suite_files: suites.files,
            patterns,
            notes,
        })
    }

    fn protects(&self, path: &[u8]) -> bool {
        self.roots.iter().any(|root| within_any_case(path, root))
            || self.patterns.iter().any(|pattern| pattern.matches(path))
            || (is_oracle_test(path) && owner(self.packages, path) == Some(self.package))
    }

    /// The protected places as directories or files to walk from.
    fn places(&self) -> impl Iterator<Item = RepoPath> + '_ {
        let literal = |pattern: &PathPattern| pattern.literal_prefix().into_bytes();
        self.roots
            .iter()
            .cloned()
            .chain(self.patterns.iter().map(literal))
    }

    /// The places that no other place contains, with the package itself.
    fn starts(&self) -> Vec<RepoPath> {
        let all: BTreeSet<RepoPath> = self.places().chain([self.package.clone()]).collect();
        all.iter()
            .filter(|path| {
                !all.iter()
                    .any(|other| other != *path && within(path, other))
            })
            .cloned()
            .collect()
    }

    fn scan(&self) -> Result<Scan, String> {
        let mut scan = Scan::default();
        let places: Vec<RepoPath> = self.places().collect();
        for start in self.starts() {
            let result = self.repository.walk(&start, &mut |path, node| {
                let mut exclude = |kind, reason| {
                    scan.exclusions.insert(Exclusion {
                        path: shown(path),
                        kind,
                        reason,
                    });
                    Visit::Skip
                };
                if path == b".git" {
                    return exclude("git", "Git's own files");
                }
                if node.kind == NodeKind::Dir {
                    if self.layout.builds.iter().any(|build| build == path) {
                        return exclude(
                            "buildOutput",
                            "existing Lake build output, not compared and not to be trusted. `bluffproof verify --fresh` does not read it",
                        );
                    }
                    if path != self.package.as_slice() && self.packages.contains(path) {
                        let needed = places.iter().any(|place| {
                            within(place, path) || within(path, place)
                        });
                        let visit = exclude(
                            "package",
                            "a package of its own. Check it there or with --all",
                        );
                        if !needed {
                            return visit;
                        }
                    }
                    return Visit::Enter;
                }
                if let NodeKind::Link { to_dir } = node.kind {
                    scan.links.insert(path.to_vec(), to_dir);
                }
                if self.protects(path) {
                    scan.found.insert(path.to_vec(), *node);
                } else if package_of_marker(path).is_some() && !self.tree.contains_key(path) {
                    scan.new_markers.insert(path.to_vec());
                }
                Visit::Enter
            })?;
            if let Start::Blocked(path) = result
                && let Some(node) = self.repository.node(&path)?
            {
                if let NodeKind::Link { to_dir } = node.kind {
                    scan.links.insert(path.clone(), to_dir);
                }
                scan.found.insert(path, node);
            }
        }
        // A build directory is not walked, but a file the commit holds there is still compared.
        for path in self.tree.keys() {
            if self.layout.is_build_output(path)
                && let Some(node) = self.repository.node(path)?
            {
                scan.found.insert(path.clone(), node);
            }
        }
        // `verify` takes Lean from the closest of these.
        let mut dir = Some(&self.package[..]);
        while let Some(at) = dir {
            let elan = join(at, b".elan");
            if self.repository.node(&elan)?.is_some() {
                scan.exclusions.insert(Exclusion {
                    path: shown(&elan),
                    kind: "toolchain",
                    reason: "a Lean toolchain in the project, not compared and not to be trusted. `bluffproof verify --fresh` does not use it",
                });
            }
            dir = (!at.is_empty()).then(|| parent(at));
        }
        Ok(scan)
    }

    // -----------------------------------------------------------------------------------------
    // Comparison

    fn compare(self) -> Result<PackageReport, String> {
        let expected: BTreeMap<&RepoPath, &TreeEntry> = self
            .tree
            .iter()
            .filter(|(path, _)| self.protects(path))
            .collect();
        let oids: Vec<&str> = expected.values().filter_map(|entry| blob(entry)).collect();
        let mut contents: BTreeMap<&str, Vec<u8>> = BTreeMap::new();
        let unique: Vec<&str> = oids
            .into_iter()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        for (oid, content) in unique.iter().zip(self.repository.objects("blob", &unique)?) {
            contents.insert(oid, content);
        }

        let mut scan = self.scan()?;
        let mut changes = BTreeSet::new();
        for (&path, entry) in &expected {
            let node = scan.found.get(path);
            if let Some(change) = self.compare_file(path, entry, node, &scan, &contents)? {
                changes.insert(change);
            }
        }
        for (path, node) in &scan.found {
            if !expected.contains_key(path) {
                changes.insert(match node.kind {
                    NodeKind::Link { .. } => Change::new(path, ChangeKind::Symlink),
                    NodeKind::Special => Change::new(path, ChangeKind::NotRegular),
                    _ => Change::new(path, ChangeKind::Added),
                });
            }
        }
        for path in &scan.new_markers {
            changes.insert(Change::new(path, ChangeKind::Added).because(NEW_PACKAGE));
        }
        let mut links = BTreeSet::new();
        for (path, to_dir) in &scan.links {
            let reported = expected.keys().any(|file| within(file, path));
            if *to_dir && !reported && !scan.found.contains_key(path) {
                match self.unfollowed(path, &expected)? {
                    Ok(change) => changes.insert(change),
                    Err(exclusion) => links.insert(exclusion),
                };
            }
        }
        // Everything above holds only if nothing moved in the meantime.
        if self.scan()? != scan {
            return Err(format!(
                "protected files of {} changed during the check. Stop everything that writes to the project and run the command again",
                package_text(self.package)
            ));
        }
        scan.exclusions.extend(links);
        Ok(PackageReport {
            path: package_text(self.package),
            decision: decision(changes.is_empty()),
            protected_files: expected.len(),
            changes: changes.into_iter().collect(),
            exclusions: scan.exclusions.into_iter().collect(),
            notes: self.notes,
        })
    }

    fn compare_file(
        &self,
        path: &RepoPath,
        entry: &TreeEntry,
        node: Option<&Node>,
        scan: &Scan,
        contents: &BTreeMap<&str, Vec<u8>>,
    ) -> Result<Option<Change>, String> {
        let executable = match entry.kind {
            TreeKind::File { executable } => executable,
            TreeKind::Link => {
                return Ok(Some(Change::new(path, ChangeKind::Symlink).because(
                    "the approved commit holds a symlink. Approve a commit with a regular file",
                )));
            }
            TreeKind::Submodule => {
                return Ok(Some(Change::new(path, ChangeKind::Submodule).because(
                    "files of a submodule cannot be compared. Approve a commit that holds the files themselves",
                )));
            }
        };
        let Some(node) = node else {
            // A link in place of a directory is reported once, not for every file below it.
            if scan.found.keys().any(|at| within(path, at)) {
                return Ok(None);
            }
            if let Some(link) = scan.links.keys().find(|link| within(path, link)) {
                return Ok(Some(Change::new(link, ChangeKind::Symlink).because(
                    "stands in the place of a directory with protected files",
                )));
            }
            return Ok(Some(Change::new(path, ChangeKind::Deleted)));
        };
        Ok(match node.kind {
            NodeKind::Link { .. } => Some(Change::new(path, ChangeKind::Symlink)),
            NodeKind::Dir | NodeKind::Special => Some(Change::new(path, ChangeKind::NotRegular)),
            NodeKind::File { executable: now } => {
                let approved = &contents[entry.oid.as_str()];
                // The size first, so that a huge replacement is not read.
                if i128::try_from(approved.len()) != Ok(node.size)
                    || self.repository.read(path, node)? != *approved
                {
                    Some(Change::new(path, ChangeKind::Changed))
                } else if now != executable {
                    Some(Change::new(path, ChangeKind::Mode).because(if now {
                        "is executable, and the approved file is not"
                    } else {
                        "is not executable, and the approved file is"
                    }))
                } else {
                    None
                }
            }
        })
    }

    /// A link to a directory outside the protected places: a change when it brings files next to
    /// a parity test, where a test runner would find them. Otherwise it is only named.
    fn unfollowed(
        &self,
        path: &RepoPath,
        expected: &BTreeMap<&RepoPath, &TreeEntry>,
    ) -> Result<Result<Change, Exclusion>, String> {
        let approved = match self.tree.get(path) {
            Some(entry) if entry.kind == TreeKind::Link => {
                self.repository.blob(&entry.oid)? == self.repository.read_link(path)?
            }
            _ => false,
        };
        let beside_a_test = expected.keys().any(|file| {
            parent(file) == parent(path)
                && (is_oracle_test(file) || self.suite_files.contains(*file))
        });
        if beside_a_test && !approved {
            return Ok(Ok(Change::new(path, ChangeKind::Symlink).because(
                "leads to a directory next to a protected test, and is not in the approved commit",
            )));
        }
        let modules = b"node_modules";
        let mut at = path.as_slice();
        let mut shown_path = path.as_slice();
        while !at.is_empty() {
            if file_name(at) == modules {
                shown_path = at;
            }
            at = parent(at);
        }
        Ok(Err(Exclusion {
            path: shown(shown_path),
            kind: "link",
            reason: "leads to a directory, or holds links that do. Files behind them are not searched for parity tests",
        }))
    }
}

fn blob(entry: &TreeEntry) -> Option<&str> {
    matches!(entry.kind, TreeKind::File { .. }).then_some(entry.oid.as_str())
}

/// The test files the commands of the configured suites name.
#[derive(Default)]
struct SuiteTests {
    files: BTreeSet<RepoPath>,
    dirs: BTreeSet<RepoPath>,
    notes: Vec<String>,
}

impl SuiteTests {
    fn add(
        &mut self,
        tree: &TreeFiles,
        package: &[u8],
        name: &str,
        suite: &crate::config::SuiteConfig,
    ) {
        let is_dir = |path: &RepoPath| {
            path.is_empty() || {
                let below = join(path, b"");
                tree.range(below.clone()..)
                    .next()
                    .is_some_and(|(first, _)| first.starts_with(&below))
            }
        };
        let cwd = suite.cwd.as_deref().unwrap_or(Path::new("."));
        let Some(cwd) = resolve(package, cwd) else {
            self.notes.push(format!(
                "Suite {name:?} runs outside the repository, so its tests are not protected."
            ));
            return;
        };
        // `--flag=value` and `path::test` name a path as well.
        let words: Vec<&str> = suite
            .command
            .iter()
            .chain(suite.env.iter().flatten().map(|(_, value)| value))
            .flat_map(|word| {
                [
                    Some(word.as_str()),
                    word.split_once('=').map(|(_, value)| value),
                ]
            })
            .flatten()
            .map(|word| word.split("::").next().unwrap_or(word))
            .filter(|word| !word.is_empty())
            .collect();
        // Options such as `--directory` make the other words relative to another directory.
        let mut bases = vec![cwd.clone()];
        for word in &words {
            if let Some(dir) = resolve(&cwd, Path::new(word))
                && is_dir(&dir)
                && !bases.contains(&dir)
            {
                bases.push(dir);
            }
        }
        for word in &words {
            for base in &bases {
                let module = format!("{}.py", word.replace('.', "/"));
                for path in [Path::new(word), Path::new(&module)] {
                    if let Some(path) = resolve(base, path).filter(|path| tree.contains_key(path)) {
                        self.files.insert(path);
                    }
                }
            }
        }
        for dir in &bases[1..] {
            let relative = dir.strip_prefix(&cwd[..]).unwrap_or(dir);
            let holds_tests = relative
                .split(|&byte| byte == b'/')
                .any(|part| matches!(part, b"test" | b"tests" | b"__tests__"));
            if holds_tests {
                self.dirs.insert(dir.clone());
            } else {
                self.notes.push(format!(
                    "Suite {name:?} names the directory {}, which is not protected as a whole. Name its parity tests under [protect] paths.",
                    package_text(dir)
                ));
            }
        }
        for target in cargo_tests(&suite.command) {
            let file = format!("tests/{target}.rs").into_bytes();
            let dir = format!("tests/{target}/").into_bytes();
            let matches: Vec<RepoPath> = tree
                .keys()
                .filter(|path| {
                    within(path, &cwd)
                        && (path.ends_with(&file)
                            || path.windows(dir.len()).any(|part| part == dir))
                })
                .cloned()
                .collect();
            if matches.is_empty() {
                self.notes.push(format!(
                    "The Cargo test {target:?} of suite {name:?} was not found in a `tests` directory. Name its file under [protect] paths."
                ));
            }
            self.files.extend(matches);
        }
    }
}

/// The names given to `--test`.
fn cargo_tests(command: &[String]) -> Vec<&str> {
    let mut found = Vec::new();
    for (at, word) in command.iter().enumerate() {
        if word == "--test" {
            // `node --test` takes no value.
            let value = command.get(at + 1).map(String::as_str);
            found.extend(value.filter(|value| {
                command.iter().any(|word| word.ends_with("cargo")) && !value.starts_with('-')
            }));
        } else if let Some(value) = word.strip_prefix("--test=") {
            found.push(value);
        }
    }
    found
}

fn render(report: &ApprovedReport) -> String {
    let files: usize = report.packages.iter().map(|p| p.protected_files).sum();
    let changes: usize = report.packages.iter().map(|p| p.changes.len()).sum();
    let mut out = if report.passed {
        format!(
            "Identical: {files} protected files match commit {}.\n",
            report.commit
        )
    } else {
        format!(
            "Different: {changes} of the protected files or their directories do not match commit {}.\n",
            report.commit
        )
    };
    for package in &report.packages {
        let _ = writeln!(
            out,
            "\nPackage {}: {}, {} protected files",
            package.path, package.decision, package.protected_files
        );
        for change in &package.changes {
            let _ = write!(out, "  {:<10} {}", change.action.label(), change.path);
            if let Some(detail) = change.detail {
                let _ = write!(out, " ({detail})");
            }
            out.push('\n');
        }
        if !package.exclusions.is_empty() {
            out.push_str("  Not compared:\n");
            for exclusion in &package.exclusions {
                let _ = writeln!(out, "    {}: {}", exclusion.path, exclusion.reason);
            }
        }
        for note in &package.notes {
            let _ = writeln!(out, "  Note: {}", sanitize(note));
        }
    }
    out.push('\n');
    for note in report.notes {
        let _ = writeln!(out, "{note}");
    }
    out
}
