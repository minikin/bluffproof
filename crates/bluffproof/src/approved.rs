//! `bluffproof check-approved`: whether every protected file on disk is byte for byte the file of
//! a commit a human approved. The commit decides what is protected. Whatever cannot be compared
//! is an error, never a pass.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fmt::Write as _;
use std::os::unix::ffi::OsStrExt as _;
use std::path::Path;
use std::str::FromStr;

use serde::Serialize;

use crate::build_config::{config_dir, is_build_config, is_config_subdir, is_filled_by_tools};
use crate::config::PathPattern;
use crate::diagnostics::{Code, Outcome, SCHEMA_VERSION, Stage};
use crate::repository::{
    Layout, Node, NodeKind, RepoPath, Repository, Start, TreeEntry, TreeFiles, TreeKind, Visit,
    file_name, join, owner, package_of_marker, packages, parent, resolve, shown, within,
    within_any_case,
};
use crate::spec_diff::{is_oid, json_text, sanitize};

const NOTES: [&str; 3] = [
    "Who made, signed or approved the commit is not checked. That is the caller's job.",
    "Only protected files are compared. The implementation may differ, and so may files that a build or test configuration reads. [protect] paths adds files.",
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

/// Why a file is protected.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "camelCase")]
enum Class {
    /// Specs, proofs, settings and parity tests: what the code is checked against.
    Rules,
    /// Decides what is compiled and which tests run. A new dependency changes it honestly.
    BuildConfig,
}

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
struct Change {
    class: Class,
    path: String,
    action: ChangeKind,
    #[serde(skip_serializing_if = "Option::is_none")]
    detail: Option<&'static str>,
}

impl Change {
    fn new(path: &[u8], action: ChangeKind) -> Self {
        Self {
            class: Class::Rules,
            path: shown(path),
            action,
            detail: None,
        }
    }

    fn of(mut self, class: Class) -> Self {
        self.class = class;
        self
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
    changed_classes: BTreeSet<Class>,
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
    /// The classes of every difference. With `buildConfig` alone, the rules are the approved ones.
    changed_classes: BTreeSet<Class>,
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
    print!("{text}");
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
        let only_build = reports
            .iter()
            .flat_map(|report| &report.changes)
            .all(|change| change.class == Class::BuildConfig);
        let message = format!(
            "{differing} protected files differ from commit {commit}{}",
            if only_build { ONLY_BUILD_CONFIG } else { "" }
        );
        Outcome::failed(Stage::CheckApproved, Code::Unapproved, &message)
    };
    Ok(ApprovedReport {
        schema_version: SCHEMA_VERSION,
        command: "check-approved",
        decision: decision(passed),
        passed,
        outcome,
        changed_classes: reports
            .iter()
            .flat_map(|report| &report.changed_classes)
            .copied()
            .collect(),
        commit,
        repository: sanitize(&repository.top.display().to_string()),
        packages: reports,
        notes: NOTES,
    })
}

fn decision(passed: bool) -> &'static str {
    if passed { "identical" } else { "different" }
}

const ONLY_BUILD_CONFIG: &str = ". All of them are build or test configuration. The specs, proofs, settings and parity tests are the approved ones";

const TOOLCHAIN: &str = "a Lean toolchain in the project, not compared and not to be trusted. It can report any proof as checked. `bluffproof verify --fresh` does not use it";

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
            changed_classes: BTreeSet::from([Class::Rules]),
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
    /// Directories whose build configuration applies to the package or to one of its suites.
    config_dirs: BTreeSet<RepoPath>,
    /// The files that build configuration in the form of a link leads to.
    config_files: BTreeSet<RepoPath>,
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

/// The names `compile` and `init` give to parity tests. A Go test is every Go file of its
/// directory, because they form one package. Letter case is ignored, because on some
/// file systems it makes no difference.
fn is_oracle_test(path: &[u8]) -> bool {
    let name = file_name(path).to_ascii_lowercase();
    name.ends_with(b"_oracle.rs")
        || name.ends_with(b".oracle.test.ts")
        || (name.starts_with(b"test_") && name.ends_with(b"_oracle.py"))
        || (name.ends_with(b".go")
            && file_name(parent(path))
                .to_ascii_lowercase()
                .ends_with(b"_oracle"))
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
        check_build_dirs(tree, &layout)?;
        let mut roots = protected_roots(package, &layout);
        let mut suites = SuiteTests::default();
        for (name, suite) in layout.config.suites.iter().flatten() {
            suites.add(tree, package, name, suite);
        }
        roots.extend(suites.files.iter().chain(&suites.dirs).cloned());
        let patterns = layout.config.protect_patterns()?;
        check_patterns_match(tree, package, &patterns)?;
        let config_dirs = test_config_dirs(tree, packages, package, &suites, &patterns);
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
        let mut scope = Self {
            repository,
            tree,
            packages,
            package,
            layout,
            roots,
            suite_files: suites.files,
            config_dirs,
            config_files: BTreeSet::new(),
            patterns,
            notes,
        };
        scope.add_linked_config()?;
        Ok(scope)
    }

    /// Protects the file an approved build configuration links to, as in a repository whose
    /// packages share one `tsconfig.json`.
    fn add_linked_config(&mut self) -> Result<(), String> {
        let mut links: Vec<RepoPath> = self
            .tree
            .iter()
            .filter(|(path, entry)| {
                entry.kind == TreeKind::Link && self.class(path) == Some(Class::BuildConfig)
            })
            .map(|(path, _)| path.clone())
            .collect();
        while let Some(link) = links.pop() {
            let Some(target) = self.link_target(&link)? else {
                continue;
            };
            if self.tree[&target].kind == TreeKind::Link && !self.config_files.contains(&target) {
                links.push(target.clone());
            }
            self.config_files.insert(target);
        }
        Ok(())
    }

    /// The entry of the approved commit that its link at `path` leads to directly.
    fn link_target(&self, path: &RepoPath) -> Result<Option<RepoPath>, String> {
        let text = self.repository.blob(&self.tree[path].oid)?;
        let target = resolve(parent(path), Path::new(OsStr::from_bytes(&text)));
        Ok(target.filter(|target| self.tree.contains_key(target)))
    }

    fn class(&self, path: &[u8]) -> Option<Class> {
        let rules = self.roots.iter().any(|root| within_any_case(path, root))
            || self.patterns.iter().any(|pattern| pattern.matches(path))
            || (is_oracle_test(path) && owner(self.packages, path) == Some(self.package));
        if rules {
            return Some(Class::Rules);
        }
        let applies = || {
            is_build_config(path)
                && (self.config_dirs.contains(config_dir(path))
                    || (owner(self.packages, path) == Some(self.package)
                        && !self.is_filled(path)
                        && self.submodule_of(path).is_none()))
        };
        (self.config_files.contains(path) || applies()).then_some(Class::BuildConfig)
    }

    fn protects(&self, path: &[u8]) -> bool {
        self.class(path).is_some()
    }

    /// Whether `path` is in a directory of installed packages or build output, of which the
    /// approved commit holds nothing.
    fn is_filled(&self, path: &[u8]) -> bool {
        let mut dir = parent(path);
        while !dir.is_empty() {
            if is_filled_by_tools(file_name(dir)) && !holds(self.tree, dir) {
                return true;
            }
            dir = parent(dir);
        }
        false
    }

    /// The submodule of the approved commit that holds `path`.
    fn submodule_of<'p>(&self, path: &'p [u8]) -> Option<&'p [u8]> {
        let mut dir = parent(path);
        while !dir.is_empty() {
            let entry = self.tree.get(dir);
            if entry.is_some_and(|entry| entry.kind == TreeKind::Submodule) {
                return Some(dir);
            }
            dir = parent(dir);
        }
        None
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
                self.visit(&places, &mut scan, path, node)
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
        self.scan_config(&mut scan)?;
        // A build directory is not walked, but a file the commit holds there is still compared.
        for path in self.tree.keys() {
            if self.layout.is_build_output(path)
                && let Some(node) = self.repository.node(path)?
            {
                scan.found.insert(path.clone(), node);
            }
        }
        self.scan_toolchains(&mut scan)?;
        Ok(scan)
    }

    /// Records one entry of a protected place, and says whether to look into it.
    fn visit(&self, places: &[RepoPath], scan: &mut Scan, path: &[u8], node: &Node) -> Visit {
        if path == b".git" {
            return exclude(scan, path, "git", "Git's own files");
        }
        if node.kind == NodeKind::Dir {
            return self.visit_dir(places, scan, path);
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
    }

    fn visit_dir(&self, places: &[RepoPath], scan: &mut Scan, path: &[u8]) -> Visit {
        if self.layout.builds.iter().any(|build| build == path) {
            return exclude(
                scan,
                path,
                "buildOutput",
                "existing Lake build output, not compared and not to be trusted. `bluffproof verify --fresh` does not read it",
            );
        }
        if self
            .tree
            .get(path)
            .is_some_and(|entry| entry.kind == TreeKind::Submodule)
        {
            exclude(
                scan,
                path,
                "submodule",
                "a submodule. Build and test configuration in it is not compared",
            );
        }
        if path != self.package.as_slice() && self.packages.contains(path) {
            let needed = places
                .iter()
                .any(|place| within(place, path) || within(path, place));
            let skip = exclude(
                scan,
                path,
                "package",
                "a package of its own. Check it there or with --all",
            );
            if !needed {
                return skip;
            }
        }
        Visit::Enter
    }

    /// `verify` takes Lean from the closest of these.
    fn scan_toolchains(&self, scan: &mut Scan) -> Result<(), String> {
        let mut dir = Some(&self.package[..]);
        while let Some(at) = dir {
            let elan = join(at, b".elan");
            if self.repository.node(&elan)?.is_some() {
                exclude(scan, &elan, "toolchain", TOOLCHAIN);
            }
            dir = (!at.is_empty()).then(|| parent(at));
        }
        Ok(())
    }

    /// Finds the build configuration in the directories above the package and outside of it, which
    /// are only looked into, and what a link among it leads to.
    fn scan_config(&self, scan: &mut Scan) -> Result<(), String> {
        for dir in &self.config_dirs {
            self.repository.walk(dir, &mut |path, node| {
                if path == dir.as_slice() {
                    return Visit::Enter;
                }
                if node.kind == NodeKind::Dir {
                    let configures =
                        parent(path) == dir.as_slice() && is_config_subdir(file_name(path));
                    return if configures {
                        Visit::Enter
                    } else {
                        Visit::Skip
                    };
                }
                if self.class(path) == Some(Class::BuildConfig) {
                    scan.found.insert(path.to_vec(), *node);
                }
                Visit::Skip
            })?;
        }
        for path in &self.config_files {
            if let Some(node) = self.repository.node(path)? {
                scan.found.insert(path.clone(), node);
            }
        }
        Ok(())
    }

    // -----------------------------------------------------------------------------------------
    // Comparison

    /// A link in place of a directory counts for whatever was in it.
    fn class_of(&self, path: &[u8]) -> Class {
        self.class(path).unwrap_or(Class::Rules)
    }

    /// Adds what the links to directories that the scan did not follow hide to `changes`, and
    /// returns those that are only excluded.
    fn unfollowed_links(
        &self,
        expected: &BTreeMap<&RepoPath, &TreeEntry>,
        scan: &Scan,
        changes: &mut BTreeSet<Change>,
    ) -> Result<BTreeSet<Exclusion>, String> {
        let mut links = BTreeSet::new();
        for (path, to_dir) in &scan.links {
            let reported = expected.keys().any(|file| within(file, path));
            if *to_dir && !reported && !scan.found.contains_key(path) {
                match self.unfollowed(path, expected)? {
                    Ok(change) => changes.insert(change),
                    Err(exclusion) => links.insert(exclusion),
                };
            }
        }
        Ok(links)
    }

    fn compare(self) -> Result<PackageReport, String> {
        let expected: BTreeMap<&RepoPath, &TreeEntry> = self
            .tree
            .iter()
            .filter(|(path, _)| self.protects(path))
            .collect();
        let contents = self.approved_contents(&expected)?;

        let mut scan = self.scan()?;
        let mut changes = self.changed_files(&expected, &scan, &contents)?;
        changes.extend(self.added_files(&expected, &scan));
        let links = self.unfollowed_links(&expected, &scan, &mut changes)?;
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
            changed_classes: changes.iter().map(|change| change.class).collect(),
            protected_files: expected.len(),
            changes: changes.into_iter().collect(),
            exclusions: scan.exclusions.into_iter().collect(),
            notes: self.notes,
        })
    }

    /// The bytes of every expected blob, by object name.
    fn approved_contents<'e>(
        &self,
        expected: &BTreeMap<&RepoPath, &'e TreeEntry>,
    ) -> Result<BTreeMap<&'e str, Vec<u8>>, String> {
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
        Ok(contents)
    }

    /// How the files of the approved commit differ on disk.
    fn changed_files(
        &self,
        expected: &BTreeMap<&RepoPath, &TreeEntry>,
        scan: &Scan,
        contents: &BTreeMap<&str, Vec<u8>>,
    ) -> Result<BTreeSet<Change>, String> {
        let mut changes = BTreeSet::new();
        for (&path, entry) in expected {
            let node = scan.found.get(path);
            if let Some(change) = self.compare_file(path, entry, node, scan, contents)? {
                changes.insert(change.of(self.class_of(path)));
            }
        }
        Ok(changes)
    }

    /// The files and package markers that the approved commit does not have.
    fn added_files(&self, expected: &BTreeMap<&RepoPath, &TreeEntry>, scan: &Scan) -> Vec<Change> {
        let mut changes = Vec::new();
        for (path, node) in &scan.found {
            if !expected.contains_key(path) {
                changes.push(
                    match node.kind {
                        NodeKind::Link { .. } => Change::new(path, ChangeKind::Symlink),
                        NodeKind::Special => Change::new(path, ChangeKind::NotRegular),
                        _ => Change::new(path, ChangeKind::Added),
                    }
                    .of(self.class_of(path)),
                );
            }
        }
        for path in &scan.new_markers {
            changes.push(Change::new(path, ChangeKind::Added).because(NEW_PACKAGE));
        }
        changes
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
            // The file such a link leads to is compared as well.
            TreeKind::Link
                if self.class(path) == Some(Class::BuildConfig)
                    && self.link_target(path)?.is_some() =>
            {
                return self.compare_link(path, entry, node);
            }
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
            return Ok(missing_file(path, scan));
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
                } else {
                    mode_change(path, executable, now)
                }
            }
        })
    }

    fn compare_link(
        &self,
        path: &RepoPath,
        entry: &TreeEntry,
        node: Option<&Node>,
    ) -> Result<Option<Change>, String> {
        let same = match node.map(|node| node.kind) {
            Some(NodeKind::Link { .. }) => {
                self.repository.read_link(path)? == self.repository.blob(&entry.oid)?
            }
            _ => false,
        };
        Ok((!same).then(|| Change::new(path, ChangeKind::Changed)))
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

/// Adds `dir` and every directory above it, the top of the repository included.
fn add_with_parents(dirs: &mut BTreeSet<RepoPath>, dir: &[u8]) {
    let mut at = dir;
    while dirs.insert(at.to_vec()) && !at.is_empty() {
        at = parent(at);
    }
}

/// Whether the commit has a file below `dir`.
fn holds(tree: &TreeFiles, dir: &[u8]) -> bool {
    let below = join(dir, b"");
    tree.range(below.clone()..)
        .next()
        .is_some_and(|(first, _)| first.starts_with(&below))
}

fn blob(entry: &TreeEntry) -> Option<&str> {
    matches!(entry.kind, TreeKind::File { .. }).then_some(entry.oid.as_str())
}

/// Notes that `path` is left out of the comparison.
fn exclude(scan: &mut Scan, path: &[u8], kind: &'static str, reason: &'static str) -> Visit {
    scan.exclusions.insert(Exclusion {
        path: shown(path),
        kind,
        reason,
    });
    Visit::Skip
}

/// What it means that the file at `path` is not on disk.
fn missing_file(path: &RepoPath, scan: &Scan) -> Option<Change> {
    // A link in place of a directory is reported once, not for every file below it.
    if scan.found.keys().any(|at| within(path, at)) {
        return None;
    }
    if let Some(link) = scan.links.keys().find(|link| within(path, link)) {
        return Some(
            Change::new(link, ChangeKind::Symlink)
                .because("stands in the place of a directory with protected files"),
        );
    }
    Some(Change::new(path, ChangeKind::Deleted))
}

fn mode_change(path: &RepoPath, approved: bool, now: bool) -> Option<Change> {
    (now != approved).then(|| {
        Change::new(path, ChangeKind::Mode).because(if now {
            "is executable, and the approved file is not"
        } else {
            "is not executable, and the approved file is"
        })
    })
}

/// A build directory is left out of the check, so it must hold no source.
fn check_build_dirs(tree: &TreeFiles, layout: &Layout) -> Result<(), String> {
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
    Ok(())
}

/// The configuration, the specs, the Lake packages and the `OpenSpec` files that count.
fn protected_roots(package: &RepoPath, layout: &Layout) -> Vec<RepoPath> {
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
    roots
}

fn check_patterns_match(
    tree: &TreeFiles,
    package: &RepoPath,
    patterns: &[PathPattern],
) -> Result<(), String> {
    for pattern in patterns {
        if !tree.keys().any(|path| pattern.matches(path)) {
            return Err(format!(
                "[protect] pattern \"{pattern}\" of {} matches no file",
                package_text(package)
            ));
        }
    }
    Ok(())
}

/// The directories whose build configuration reaches a test: those above each protected test,
/// and above where a suite runs.
fn test_config_dirs(
    tree: &TreeFiles,
    packages: &BTreeSet<RepoPath>,
    package: &RepoPath,
    suites: &SuiteTests,
    patterns: &[PathPattern],
) -> BTreeSet<RepoPath> {
    let is_test = |path: &RepoPath| {
        suites.files.contains(path)
            || suites.dirs.iter().any(|dir| within(path, dir))
            || patterns.iter().any(|pattern| pattern.matches(path))
            || (is_oracle_test(path) && owner(packages, path) == Some(package))
    };
    let mut config_dirs = BTreeSet::new();
    for path in tree.keys().filter(|path| is_test(path)) {
        add_with_parents(&mut config_dirs, parent(path));
    }
    for dir in suites.cwds.iter().chain([package]) {
        add_with_parents(&mut config_dirs, dir);
    }
    config_dirs
}

/// The test files the commands of the configured suites name.
#[derive(Default)]
struct SuiteTests {
    files: BTreeSet<RepoPath>,
    dirs: BTreeSet<RepoPath>,
    cwds: BTreeSet<RepoPath>,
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
        let is_dir = |path: &RepoPath| path.is_empty() || holds(tree, path);
        let cwd = suite.cwd.as_deref().unwrap_or(Path::new("."));
        let Some(cwd) = resolve(package, cwd) else {
            self.notes.push(format!(
                "Suite {name:?} runs outside the repository, so its tests are not protected."
            ));
            return;
        };
        self.cwds.insert(cwd.clone());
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
        self.add_test_dirs(&cwd, &bases[1..], name);
        self.add_cargo_tests(tree, &cwd, name, &suite.command);
    }

    /// Protects the named directories that hold tests, and notes the others.
    fn add_test_dirs(&mut self, cwd: &[u8], dirs: &[RepoPath], name: &str) {
        for dir in dirs {
            let relative = dir.strip_prefix(cwd).unwrap_or(dir);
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
    }

    /// Protects the files of the Cargo test targets that `command` names.
    fn add_cargo_tests(&mut self, tree: &TreeFiles, cwd: &[u8], name: &str, command: &[String]) {
        for target in cargo_tests(command) {
            let file = format!("tests/{target}.rs").into_bytes();
            let dir = format!("tests/{target}/").into_bytes();
            let matches: Vec<RepoPath> = tree
                .keys()
                .filter(|path| {
                    within(path, cwd)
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
    if !report.changed_classes.is_empty() && !report.changed_classes.contains(&Class::Rules) {
        out.push_str("Only build or test configuration differs. The specs, proofs, settings and parity tests are the approved ones.\n");
    }
    for package in &report.packages {
        let _ = writeln!(
            out,
            "\nPackage {}: {}, {} protected files",
            package.path, package.decision, package.protected_files
        );
        for change in &package.changes {
            let _ = write!(out, "  {:<10} {}", change.action.label(), change.path);
            if change.class == Class::BuildConfig {
                out.push_str(" (build or test configuration)");
            }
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_human_report_names_every_kind_of_change_and_what_was_left_out() {
        let kinds = [
            (ChangeKind::Added, "added"),
            (ChangeKind::Deleted, "deleted"),
            (ChangeKind::Changed, "changed"),
            (ChangeKind::Mode, "mode"),
            (ChangeKind::Symlink, "symlink"),
            (ChangeKind::NotRegular, "not a file"),
            (ChangeKind::Submodule, "submodule"),
        ];
        let mut changes: Vec<_> = kinds
            .iter()
            .map(|(kind, label)| Change::new(label.as_bytes(), *kind).of(Class::BuildConfig))
            .collect();
        changes[0] = Change::new(b"added", ChangeKind::Added)
            .of(Class::BuildConfig)
            .because("why");
        let text = render(&ApprovedReport {
            schema_version: 1,
            command: "check-approved",
            decision: decision(false),
            passed: false,
            outcome: Outcome::default(),
            changed_classes: BTreeSet::from([Class::BuildConfig]),
            commit: "abc".into(),
            repository: "repo".into(),
            packages: vec![PackageReport {
                path: ".".into(),
                decision: decision(false),
                protected_files: 9,
                changed_classes: BTreeSet::new(),
                changes,
                exclusions: vec![Exclusion {
                    path: "sub".into(),
                    kind: "package",
                    reason: "elsewhere",
                }],
                notes: vec!["a note".into()],
            }],
            notes: ["one", "two", "three"],
        });
        assert!(
            text.contains("Only build or test configuration differs."),
            "{text}"
        );
        for (_, label) in kinds {
            assert!(
                text.contains(&format!(
                    "  {label:<10} {label} (build or test configuration)"
                )),
                "{label}: {text}"
            );
        }
        for line in [
            "(why)",
            "  Not compared:\n    sub: elsewhere\n",
            "  Note: a note\n",
            "\none\ntwo\nthree\n",
        ] {
            assert!(text.contains(line), "{line}: {text}");
        }
    }
}
