//! `bluffproof plan`: which packages a change makes `verify` necessary for, from files alone.
//! No Lean, Lake or suite runs. Every doubt is settled for more checking, because a wrong
//! `not_needed` is a check that silently did not happen.

mod references;

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fmt::Write as _;
use std::os::unix::ffi::OsStrExt as _;
use std::path::Path;
use std::thread;

use serde::Serialize;

use crate::approved::{Format, package_text};
use crate::build_config::{config_dir, is_build_config};
use crate::config::PathPattern;
use crate::diagnostics::{Outcome, SCHEMA_VERSION, Stage, names_module};
use crate::digest::object_id;
use crate::gherkin;
use crate::lake_policy;
use crate::proof_cache::{CacheOptions, Store};
use crate::proof_key::package_key;
use crate::repository::{
    Layout, NodeKind, RepoPath, Repository, TreeEntry, TreeFiles, TreeKind, Visit, algorithm,
    file_name, is_saved_inputs, join, packages, parent, shown, within,
};
use crate::spec_diff::{git_failure, json_text, records, sanitize};
use references::References;

const MAX_LISTED: usize = 50;
const MAX_SUBMODULE_DEPTH: usize = 5;
const NOTES: [&str; 3] = [
    "not_needed means that nothing a check depends on changed since the base commit. It is worth as much as the last `bluffproof verify` of that commit.",
    "Only files are compared. A new version of bluffproof, Lean, a compiler or another tool needs a full check.",
    "Files that .gitignore leaves out are not considered, except in formal/, specs/ and the OpenSpec directory.",
];

const BASE_MOVED: &str = "HEAD does not contain the base commit, so the base's own later changes count as changes too. To see only the changes of a branch, give the commit it started from, if that one was verified.";

/// Files outside every package that people read and seldom a build or test does, by exact name.
/// Inside a package they count like any other file, because code can read them at run time and
/// nothing here would notice that. Other Markdown is not on the list, because programs embed
/// prompts and templates in it. Rust code that embeds one is noticed before this list applies.
const PROSE: [&str; 9] = [
    "README.md",
    "CHANGELOG.md",
    "CONTRIBUTING.md",
    "CODE_OF_CONDUCT.md",
    "SECURITY.md",
    "LICENSE",
    // Instructions for coding agents.
    "AGENTS.md",
    "CLAUDE.md",
    "GEMINI.md",
];

#[derive(Debug, Default)]
pub(crate) struct PlanOptions {
    pub(crate) base: String,
    pub(crate) format: Format,
    pub(crate) cache: CacheOptions,
}

/// What a change makes necessary, from least to most.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
enum Decision {
    #[default]
    NotNeeded,
    NeedsComparison,
    NeedsProof,
}

impl Decision {
    fn label(self) -> &'static str {
        match self {
            Self::NotNeeded => "not_needed",
            Self::NeedsComparison => "needs_comparison",
            Self::NeedsProof => "needs_proof",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) enum Action {
    Added,
    Changed,
    Deleted,
}

#[derive(Serialize)]
struct Cause {
    path: String,
    action: Action,
    needs: Decision,
    reason: &'static str,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct PackagePlan {
    path: String,
    decision: Decision,
    reason: String,
    proof_needed: bool,
    comparison_needed: bool,
    /// The Lean modules of the specs the change concerns.
    specs: Vec<String>,
    /// The key a cache can keep this package's proofs under.
    proof_key: Option<String>,
    /// Whether a proof cache holds these proofs. It does not change `proof_needed`.
    proof_cached: bool,
    change_count: usize,
    changes: Vec<Cause>,
    warnings: Vec<String>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct PlanReport {
    schema_version: u32,
    command: &'static str,
    decision: Decision,
    #[serde(flatten)]
    outcome: Outcome,
    reason: String,
    proof_needed: bool,
    comparison_needed: bool,
    base: String,
    base_commit: String,
    affected_packages: Vec<String>,
    packages: Vec<PackagePlan>,
    /// Changed files that no package needs a check for.
    irrelevant_changes: Vec<String>,
    irrelevant_change_count: usize,
    notes: Vec<&'static str>,
}

pub(crate) fn run_plan(cwd: &Path, options: &PlanOptions) -> i32 {
    match plan(cwd, options) {
        Ok(report) => {
            let text = match options.format {
                Format::Human => render(&report),
                Format::Json => json_text(&report),
            };
            print!("{text}");
            0
        }
        Err(message) => plan_error(&message, options.format),
    }
}

/// Reports that no decision could be made. The flags say that everything is needed, for a reader
/// that looks at nothing else.
pub(crate) fn plan_error(message: &str, format: Format) -> i32 {
    eprintln!("error: {message}");
    if format == Format::Human {
        return 2;
    }
    let details = serde_json::json!({
        "reason": message,
        "proofNeeded": true,
        "comparisonNeeded": true,
        "affectedPackages": [],
        "packages": [],
    });
    let failure = Outcome::error("plan", Stage::Plan, message, details);
    print!("{}", json_text(&failure));
    2
}

fn plan(cwd: &Path, options: &PlanOptions) -> Result<PlanReport, String> {
    let (repository, _) = Repository::find(cwd)?;
    let base = repository.commit("--base", &options.base)?;
    let mut changes = Changes::default();
    let tree = changes.since(&repository, &base, b"", 0)?;
    let subjects = load_subjects(&repository, &tree, &mut changes)?;
    changes.drop_build_output(&tree, &subjects);

    let mut references = References::new(&repository, &changes.present, &changes.links);
    let mut used = BTreeSet::new();
    let mut packages = Vec::new();
    for subject in &subjects {
        let mut package = subject.plan(&repository, &changes, &mut references, &mut used)?;
        subject.look_up_proofs(&repository, &options.cache, &mut package);
        packages.push(package);
    }
    let decision = packages
        .iter()
        .map(|package| package.decision)
        .max()
        .unwrap_or(Decision::NeedsProof);
    let affected: Vec<String> = packages
        .iter()
        .filter(|package| package.decision != Decision::NotNeeded)
        .map(|package| package.path.clone())
        .collect();
    let irrelevant: Vec<String> = changes
        .changed
        .keys()
        .filter(|path| !used.contains(*path))
        .map(|path| shown(path))
        .collect();
    let reason = overall_reason(decision, &packages, &changes, irrelevant.len());
    let mut notes = NOTES.to_vec();
    if !changes.changed.is_empty() && lacks_base(&repository, &options.base, &base) {
        notes.push(BASE_MOVED);
    }
    Ok(PlanReport {
        schema_version: SCHEMA_VERSION,
        command: "plan",
        decision,
        outcome: Outcome::default(),
        reason,
        proof_needed: decision == Decision::NeedsProof,
        comparison_needed: decision != Decision::NotNeeded,
        base: sanitize(&options.base),
        base_commit: base,
        affected_packages: affected,
        packages,
        irrelevant_change_count: irrelevant.len(),
        irrelevant_changes: irrelevant.into_iter().take(MAX_LISTED).collect(),
        notes,
    })
}

/// The packages at the base or in the working tree. There has to be at least one.
fn load_subjects(
    repository: &Repository,
    tree: &TreeFiles,
    changes: &mut Changes,
) -> Result<Vec<Subject>, String> {
    let mut found = packages(changes.present.iter());
    found.extend(packages(tree.keys()));
    let mut subjects = Vec::new();
    for package in &found {
        if let Some(subject) = Subject::load(repository, tree, changes, package)? {
            subjects.push(subject);
        }
    }
    if subjects.is_empty() {
        return Err(
            "found no Bluffproof package, neither at the base nor in the working tree".into(),
        );
    }
    Ok(subjects)
}

/// Why the whole comparison came to `decision`.
fn overall_reason(
    decision: Decision,
    packages: &[PackagePlan],
    changes: &Changes,
    irrelevant: usize,
) -> String {
    match decision {
        Decision::NotNeeded if changes.changed.is_empty() => {
            "nothing changed since the base".to_owned()
        }
        Decision::NotNeeded => {
            format!("no package depends on the {irrelevant} changed files")
        }
        _ => packages
            .iter()
            .find(|package| package.decision == decision)
            .map(|package| format!("package {}: {}", package.path, package.reason))
            .unwrap_or_default(),
    }
}

/// Whether `HEAD` is known not to contain the base commit. This only explains the result.
fn lacks_base(repository: &Repository, name: &str, base: &str) -> bool {
    repository
        .commit("HEAD", "HEAD")
        .and_then(|head| repository.merge_bases(name, base, &head))
        .is_ok_and(|found| found != [base])
}

// ---------------------------------------------------------------------------------------------
// Changes

/// The files that differ from the base, and the files there are.
#[derive(Default)]
struct Changes {
    changed: BTreeMap<RepoPath, Action>,
    /// The files on disk that are in the base, in the index or not ignored.
    present: BTreeSet<RepoPath>,
    /// Links, whose targets are not followed.
    links: BTreeSet<RepoPath>,
}

impl Changes {
    /// Compares the bytes of every file of `commit` with the disk and adds the files `commit`
    /// does not have. The index could claim that a changed file is unchanged, so it only names
    /// more files to look at.
    fn since(
        &mut self,
        repository: &Repository,
        commit: &str,
        prefix: &[u8],
        depth: usize,
    ) -> Result<TreeFiles, String> {
        let tree = repository.tree_files(commit)?;
        let entries: Vec<(&RepoPath, &TreeEntry)> = tree.iter().collect();
        let compared = compare_entries(repository, &entries)?;
        for ((path, entry), action) in entries.iter().zip(compared) {
            let full = join(prefix, path);
            if entry.kind == TreeKind::Submodule {
                self.submodule(repository, entry, path, &full, depth)?;
                continue;
            }
            self.record(full, entry.kind, action);
        }
        self.add_new_files(repository, &tree, prefix)?;
        if prefix.is_empty() {
            return Ok(tree);
        }
        Ok(tree
            .into_iter()
            .map(|(path, entry)| (join(prefix, &path), entry))
            .collect())
    }

    /// Notes what became of the entry at `full`, which the base has.
    fn record(&mut self, full: RepoPath, kind: TreeKind, action: Option<Action>) {
        if kind == TreeKind::Link {
            self.links.insert(full.clone());
        }
        if action != Some(Action::Deleted) {
            self.present.insert(full.clone());
        }
        if let Some(action) = action {
            self.changed.insert(full, action);
        }
    }

    /// Adds the files of the disk and the index that the base `tree` does not have.
    fn add_new_files(
        &mut self,
        repository: &Repository,
        tree: &TreeFiles,
        prefix: &[u8],
    ) -> Result<(), String> {
        for path in listed(repository)? {
            // Git names a repository inside this one as a directory and does not look into it.
            let path = path
                .strip_suffix(b"/")
                .map_or(&path[..], |dir| dir)
                .to_vec();
            if tree.contains_key(&path) {
                continue;
            }
            if let Some(node) = repository.node(&path)? {
                let full = join(prefix, &path);
                if matches!(node.kind, NodeKind::Link { .. }) {
                    self.links.insert(full.clone());
                }
                self.present.insert(full.clone());
                self.changed.insert(full, Action::Added);
            }
        }
        Ok(())
    }

    /// Compares a submodule with the commit the base names. One that cannot be compared counts
    /// as changed.
    fn submodule(
        &mut self,
        repository: &Repository,
        entry: &TreeEntry,
        path: &[u8],
        full: &RepoPath,
        depth: usize,
    ) -> Result<(), String> {
        let is_dir = repository
            .node(path)?
            .is_some_and(|node| node.kind == NodeKind::Dir);
        let checked_out = is_dir && repository.node(&join(path, b".git"))?.is_some();
        let top = repository.top.join(OsStr::from_bytes(path));
        if !checked_out
            || depth >= MAX_SUBMODULE_DEPTH
            || self
                .since(&Repository { top }, &entry.oid, full, depth + 1)
                .is_err()
        {
            self.changed.insert(full.clone(), Action::Changed);
        }
        Ok(())
    }

    /// Lake writes its output under `formal/`, where Git may not be told to ignore it.
    fn drop_build_output(&mut self, tree: &TreeFiles, subjects: &[Subject]) {
        self.changed.retain(|path, _| {
            tree.contains_key(path)
                || !subjects.iter().any(|subject| {
                    subject
                        .now
                        .as_ref()
                        .is_some_and(|now| now.is_build_output(path))
                })
        });
    }
}

/// What happened to each of `entries`, compared on several threads.
fn compare_entries(
    repository: &Repository,
    entries: &[(&RepoPath, &TreeEntry)],
) -> Result<Vec<Option<Action>>, String> {
    let workers = thread::available_parallelism().map_or(1, |count| count.get().min(8));
    let chunk = entries.len().div_ceil(workers).max(1);
    let compared = thread::scope(|scope| {
        let running: Vec<_> = entries
            .chunks(chunk)
            .map(|part| {
                scope.spawn(|| {
                    part.iter()
                        .map(|(path, entry)| compare_entry(repository, path, entry))
                        .collect::<Result<Vec<_>, String>>()
                })
            })
            .collect();
        running
            .into_iter()
            .map(|worker| {
                worker
                    .join()
                    .map_err(|_| "a comparison failed".to_owned())?
            })
            .collect::<Result<Vec<_>, String>>()
    })?;
    Ok(compared.into_iter().flatten().collect())
}

pub(crate) fn compare_entry(
    repository: &Repository,
    path: &RepoPath,
    entry: &TreeEntry,
) -> Result<Option<Action>, String> {
    if entry.kind == TreeKind::Submodule {
        return Ok(None);
    }
    let Some(node) = repository.node(path)? else {
        return Ok(Some(Action::Deleted));
    };
    let content = match (entry.kind, node.kind) {
        (TreeKind::File { executable: then }, NodeKind::File { executable: now })
            if then == now =>
        {
            repository.read(path, &node)?
        }
        (TreeKind::Link, NodeKind::Link { .. }) => repository.read_link(path)?,
        _ => return Ok(Some(Action::Changed)),
    };
    let same = object_id(algorithm(&entry.oid)?, "blob", &content) == entry.oid;
    Ok((!same).then_some(Action::Changed))
}

/// The files in the index, and those that no `.gitignore` leaves out. `.git/info/exclude` and the
/// user's own ignore file are not read, because a commit does not show them. Every `.gitignore`
/// is listed, also one that ignores itself, so a new one that hides files is seen as new.
fn listed(repository: &Repository) -> Result<Vec<RepoPath>, String> {
    let output = repository
        .git()
        .args([
            "-c",
            "core.ignoreCase=false",
            "ls-files",
            "-z",
            "--cached",
            "--others",
            "--exclude=!.gitignore",
            "--exclude-per-directory=.gitignore",
        ])
        .output()
        .map_err(|err| format!("cannot run git: {err}"))?;
    if !output.status.success() {
        return Err(git_failure("ls-files", &output));
    }
    Ok(records(&output.stdout).map(<[u8]>::to_vec).collect())
}

// ---------------------------------------------------------------------------------------------
// Packages

/// The layout of `package` at the base. `unsure` gets the reason when it cannot be read.
fn base_layout(
    repository: &Repository,
    tree: &TreeFiles,
    package: &RepoPath,
    unsure: &mut Option<String>,
) -> Result<Option<Layout>, String> {
    if !packages(tree.keys().filter(|path| within(path, package))).contains(package) {
        return Ok(None);
    }
    let read = |path: &[u8]| match tree.get(path) {
        Some(entry) if matches!(entry.kind, TreeKind::File { .. }) => {
            repository.blob(&entry.oid).map(Some)
        }
        _ => Ok(None),
    };
    match Layout::load(package, &read) {
        Ok(layout) => Ok(Some(layout)),
        Err(err) => {
            *unsure = Some(format!("the base version cannot be read: {err}"));
            Ok(Some(Layout::basic(package, &|_| Ok(None))?))
        }
    }
}

/// The layout of `package` on disk. `unsure` gets the reason when only its basics can be read.
fn disk_layout(
    repository: &Repository,
    changes: &Changes,
    package: &RepoPath,
    unsure: &mut Option<String>,
) -> Result<Option<Layout>, String> {
    let read = |path: &[u8]| repository.read_file(path);
    let present = packages(changes.present.iter().filter(|path| within(path, package)));
    if !present.contains(package) {
        return Ok(None);
    }
    let basic = Layout::basic(package, &read)?;
    Ok(Some(Layout::load(package, &read).unwrap_or_else(|err| {
        *unsure = Some(err);
        basic
    })))
}

/// Whether the configuration asks `verify` for more than the agent hook.
fn configures_verification(layout: &Layout) -> bool {
    layout.config.openspec.is_some()
        || layout.config.suites.is_some()
        || layout.config.require_suites.is_some()
        || layout.config.max_parallel_suites.is_some()
}

/// The `inputs` of all `layouts`, or `None` when one of them lists none.
fn listed_inputs<'a>(
    layouts: impl Iterator<Item = &'a Layout>,
) -> Result<Option<Vec<PathPattern>>, String> {
    let mut inputs = Some(Vec::new());
    for layout in layouts {
        let listed = layout.config.input_patterns()?;
        if listed.is_empty() {
            inputs = None;
        } else if let Some(inputs) = &mut inputs {
            inputs.extend(listed);
        }
    }
    Ok(inputs)
}

/// A pattern that matches nothing is a mistake that would leave changes unnoticed.
fn check_inputs_match(
    now: &Layout,
    tree: &TreeFiles,
    changes: &Changes,
    package: &RepoPath,
) -> Result<(), String> {
    for pattern in now.config.input_patterns()? {
        let known = |path: &RepoPath| pattern.matches(path);
        if !changes.present.iter().any(known) && !tree.keys().any(known) {
            return Err(format!(
                "`inputs` pattern \"{pattern}\" of package {} matches no file. Patterns start at the top of the repository",
                package_text(package)
            ));
        }
    }
    Ok(())
}

struct Subject {
    package: RepoPath,
    /// The layout at the base, unless the package is new.
    before: Option<Layout>,
    /// The layout on disk, unless the package was removed.
    now: Option<Layout>,
    /// Why the proof inputs are not known, which makes the proof necessary whatever changed.
    unsure: Option<String>,
    /// `None` when some version lists no `inputs`: then every file may be one.
    inputs: Option<Vec<PathPattern>>,
}

impl Subject {
    /// `None` when the directory only configures the agent hook and has nothing to verify.
    fn load(
        repository: &Repository,
        tree: &TreeFiles,
        changes: &mut Changes,
        package: &RepoPath,
    ) -> Result<Option<Self>, String> {
        let mut unsure = None;
        let before = base_layout(repository, tree, package, &mut unsure)?;
        let now = disk_layout(repository, changes, package, &mut unsure)?;

        let has_formal = |path: &RepoPath| within(path, &join(package, b"formal"));
        if !before.iter().chain(&now).any(configures_verification)
            && !changes.present.iter().any(has_formal)
            && !tree.keys().any(has_formal)
        {
            return Ok(None);
        }

        let inputs = listed_inputs(before.iter().chain(&now))?;
        if let Some(now) = &now {
            check_inputs_match(now, tree, changes, package)?;
        }
        let mut subject = Self {
            package: package.clone(),
            before,
            now,
            unsure,
            inputs,
        };
        subject.add_ignored_inputs(repository, tree, changes)?;
        Ok(Some(subject))
    }

    fn layouts(&self) -> impl Iterator<Item = &Layout> {
        self.before.iter().chain(&self.now)
    }

    fn proof_roots(&self) -> BTreeSet<&RepoPath> {
        self.layouts()
            .flat_map(|layout| {
                layout
                    .lake
                    .iter()
                    .chain([&layout.specs])
                    .chain(&layout.openspec)
            })
            .collect()
    }

    /// `verify` reads what is in the proof directories whether Git ignores it or not. A link
    /// there leads to content that is not compared.
    fn add_ignored_inputs(
        &mut self,
        repository: &Repository,
        tree: &TreeFiles,
        changes: &mut Changes,
    ) -> Result<(), String> {
        let Some(now) = &self.now else {
            return Ok(());
        };
        let config = join(&self.package, b".bluffproof.toml");
        let mut link = None;
        for root in self.proof_roots().into_iter().chain([&config]) {
            repository.walk(root, &mut |path, node| {
                if now.is_build_output(path) {
                    return Visit::Skip;
                }
                if node.kind == NodeKind::Dir {
                    return Visit::Enter;
                }
                if matches!(node.kind, NodeKind::Link { .. }) {
                    link = Some(path.to_vec());
                }
                if !tree.contains_key(path) {
                    changes.changed.insert(path.to_vec(), Action::Added);
                }
                changes.present.insert(path.to_vec());
                Visit::Enter
            })?;
        }
        // A link that replaced one of the directories, or led to it before.
        let above = self.proof_roots().into_iter().find_map(|root| {
            let mut links = changes.links.iter();
            links.find(|link| within(root, link) || within(link, root))
        });
        if let Some(link) = link.or_else(|| above.cloned()) {
            self.unsure = Some(format!(
                "{} is a link, and what it leads to is not compared",
                shown(&link)
            ));
        }
        Ok(())
    }

    /// What a change to `path` makes necessary for this package, and why.
    fn needs(&self, path: &RepoPath, references: &BTreeSet<RepoPath>) -> (Decision, &'static str) {
        use Decision::NeedsProof;
        if self.proof_roots().iter().any(|root| within(path, root)) {
            return self.proof_root_need(path);
        }
        if *path == join(&self.package, b".bluffproof.toml") {
            return self.config_need();
        }
        if self.is_toolchain(path) {
            return (NeedsProof, "the Lean toolchain");
        }
        if let Some(need) = self.listed_input_need(path) {
            return need;
        }
        self.other_need(path, references)
    }

    /// A change in the directories that `verify` reads its proofs from.
    fn proof_root_need(&self, path: &RepoPath) -> (Decision, &'static str) {
        let corpus = self
            .layouts()
            .any(|layout| is_saved_inputs(&layout.specs, path));
        if corpus {
            (
                Decision::NeedsComparison,
                "a saved input for the parity tests",
            )
        } else {
            (Decision::NeedsProof, "a spec, Lean or Lake file")
        }
    }

    /// A change to the package's `.bluffproof.toml`.
    fn config_need(&self) -> (Decision, &'static str) {
        let openspec =
            |layout: &Layout| serde_json::to_string(&layout.config.openspec).unwrap_or_default();
        let versions: BTreeSet<String> = self.layouts().map(openspec).collect();
        if versions.len() == 1 && self.before.is_some() {
            (Decision::NeedsComparison, "the suites or other settings")
        } else {
            (Decision::NeedsProof, "the [openspec] settings")
        }
    }

    /// elan reads the closest `lean-toolchain` at or above formal/.
    fn is_toolchain(&self, path: &RepoPath) -> bool {
        file_name(path) == b"lean-toolchain" && within(&self.package, parent(path))
            || path
                .split(|&byte| byte == b'/')
                .any(|part| part == b".elan")
    }

    /// A change outside the package to a file that `inputs` names.
    fn listed_input_need(&self, path: &RepoPath) -> Option<(Decision, &'static str)> {
        let listed = self
            .inputs
            .iter()
            .flatten()
            .any(|pattern| pattern.matches(path));
        if within(path, &self.package) || !listed {
            return None;
        }
        let lean = path.ends_with(b".lean")
            || path
                .split(|&byte| byte == b'/')
                .any(|part| matches!(part, b"formal" | b"specs"));
        Some(if lean {
            (
                Decision::NeedsProof,
                "a listed input that may hold specs or proofs",
            )
        } else {
            (Decision::NeedsComparison, "a listed input")
        })
    }

    /// A change that cannot touch the proofs.
    fn other_need(
        &self,
        path: &RepoPath,
        references: &BTreeSet<RepoPath>,
    ) -> (Decision, &'static str) {
        use Decision::{NeedsComparison, NotNeeded};
        let name = file_name(path);
        if name == b".gitignore" {
            return (NeedsComparison, "decides which files are compared");
        }
        if within(path, &self.package) {
            return (NeedsComparison, "the implementation or its tests");
        }
        if references.iter().any(|reference| within(path, reference)) {
            return (NeedsComparison, "the package's code refers to it");
        }
        if PROSE.iter().any(|prose| name == prose.as_bytes()) {
            return (NotNeeded, "prose outside the package");
        }
        if self.is_build_file_above(path) {
            return (
                NeedsComparison,
                "configures builds or tests above the package",
            );
        }
        if self.inputs.is_none() {
            return (
                NeedsComparison,
                "outside the package, which lists no `inputs`",
            );
        }
        (NotNeeded, "outside the package and its `inputs`")
    }

    fn is_build_file_above(&self, path: &[u8]) -> bool {
        is_build_config(path) && within(&self.package, config_dir(path))
    }

    fn plan(
        &self,
        repository: &Repository,
        changes: &Changes,
        references: &mut References<'_>,
        used: &mut BTreeSet<RepoPath>,
    ) -> Result<PackagePlan, String> {
        let (referred, unjudged) = references.of(&self.package)?;
        let mut decision = Decision::NotNeeded;
        let mut causes = Vec::new();
        let mut paths = Vec::new();
        for (path, action) in &changes.changed {
            let (needs, reason) = self.needs(path, &referred);
            if needs == Decision::NotNeeded {
                continue;
            }
            decision = decision.max(needs);
            used.insert(path.clone());
            paths.push((path, needs));
            causes.push(Cause {
                path: shown(path),
                action: *action,
                needs,
                reason,
            });
        }
        // The most important ones first, because the list is cut off.
        causes.sort_by_key(|cause| std::cmp::Reverse(cause.needs));
        let warnings = self.uncovered(changes, &referred);
        let mut unsure = self.unsure.clone().or(unjudged);
        let mut reason = causes.first().map_or_else(
            || "nothing it depends on changed".to_owned(),
            |cause| {
                let more = match causes.len() - 1 {
                    0 => String::new(),
                    more => format!(", and {more} more changed files"),
                };
                format!("{} ({}){more}", cause.path, cause.reason)
            },
        );
        if self.now.is_some() {
            let root = repository.top.join(OsStr::from_bytes(&self.package));
            // Git ignores the file, so no change shows it.
            if let Err(err) = lake_policy::check_no_overrides(&root.join("formal")) {
                unsure.get_or_insert(err);
            }
        }
        let proof_key = match package_key(repository, &self.package) {
            Ok(key) => Some(key),
            Err(err) => {
                if self.now.is_some() {
                    unsure.get_or_insert(format!("its proofs have no key: {err}"));
                }
                None
            }
        };
        let specs = if let Some(unsure) = &unsure {
            decision = Decision::NeedsProof;
            reason.clone_from(unsure);
            self.modules(changes).into_iter().collect()
        } else {
            self.specs(repository, changes, &paths)?
        };
        let change_count = causes.len();
        causes.truncate(MAX_LISTED);
        Ok(PackagePlan {
            path: package_text(&self.package),
            decision,
            reason,
            proof_needed: decision == Decision::NeedsProof,
            comparison_needed: decision != Decision::NotNeeded,
            specs,
            proof_key,
            proof_cached: false,
            change_count,
            changes: causes,
            warnings,
        })
    }

    /// Lean is not started to ask for its version, so `verify` can still find that the cached
    /// proofs came from another one.
    fn look_up_proofs(
        &self,
        repository: &Repository,
        options: &CacheOptions,
        plan: &mut PackagePlan,
    ) {
        let Some(key) = plan.proof_key.as_deref().filter(|_| plan.comparison_needed) else {
            return;
        };
        let root = repository.top.join(OsStr::from_bytes(&self.package));
        match Store::choose(options, false, &root) {
            Ok(Some(store)) => {
                plan.proof_cached = lake_policy::load(&root)
                    .and_then(|_| lake_policy::packages(&root))
                    .is_ok_and(|packages| store.has(key, &packages));
            }
            Ok(None) => {}
            Err(reason) => plan.warnings.push(format!("no proof cache: {reason}")),
        }
    }

    /// Code outside the package that the package refers to and `inputs` leaves out. A change to
    /// it counts all the same. The warning is for what the search could have missed next to it.
    fn uncovered(&self, changes: &Changes, referred: &BTreeSet<RepoPath>) -> Vec<String> {
        let Some(inputs) = &self.inputs else {
            return Vec::new();
        };
        let uncovered: Vec<String> = referred
            .iter()
            .filter(|reference| !within(reference, &self.package))
            .filter(|reference| {
                changes.present.iter().any(|path| {
                    within(path, reference)
                        && !within(path, &self.package)
                        && !inputs.iter().any(|pattern| pattern.matches(path))
                        && !PROSE.iter().any(|name| file_name(path) == name.as_bytes())
                })
            })
            .map(|reference| shown(reference))
            .collect();
        if uncovered.is_empty() {
            return Vec::new();
        }
        vec![format!(
            "the package's Cargo manifests or Rust files refer to code that `inputs` does not cover: {}. Add it to `inputs`",
            uncovered.join(", ")
        )]
    }

    // -----------------------------------------------------------------------------------------
    // Specs

    /// The Lean modules of the package's specs, as `verify --spec` matches them.
    fn modules(&self, changes: &Changes) -> BTreeSet<String> {
        changes
            .present
            .iter()
            .filter_map(|path| self.module_of_lean(path))
            .collect()
    }

    fn module_of_lean(&self, path: &[u8]) -> Option<String> {
        let formal = join(&self.package, b"formal/");
        let text = std::str::from_utf8(path.strip_prefix(&formal[..])?).ok()?;
        let at = if text.starts_with("Specs/") {
            0
        } else {
            text.find("/Specs/")? + 1
        };
        let module = text[at..].strip_suffix(".lean")?.replace('/', ".");
        let module = module.strip_suffix("Check").unwrap_or(&module);
        (module != "Specs.OracleWire").then(|| module.to_owned())
    }

    /// The module a changed file belongs to, or `None` when it may concern every spec.
    fn module_of(&self, path: &RepoPath) -> Option<String> {
        if let Some(module) = self.module_of_lean(path) {
            return Some(module);
        }
        let slug = |name: &str| {
            gherkin::module_name(name)
                .ok()
                .map(|module| format!("Specs.{module}"))
        };
        for layout in self.layouts() {
            if parent(path) == layout.specs || parent(path) == join(&layout.specs, b"corpus") {
                let name = std::str::from_utf8(file_name(path)).ok()?;
                let stem = [".feature.md", ".feature", ".jsonl", ".md"]
                    .into_iter()
                    .find_map(|suffix| name.strip_suffix(suffix))?;
                return slug(stem);
            }
            if let Some(root) = &layout.openspec
                && within(path, root)
            {
                let relative = std::str::from_utf8(path.strip_prefix(&root[..])?).ok()?;
                let capability = relative.split_once("/specs/")?.1.strip_suffix("/spec.md")?;
                return slug(&capability.replace('/', "-"));
            }
        }
        None
    }

    fn specs(
        &self,
        repository: &Repository,
        changes: &Changes,
        paths: &[(&RepoPath, Decision)],
    ) -> Result<Vec<String>, String> {
        let all = self.modules(changes);
        let mut found = BTreeSet::new();
        for (path, _) in paths {
            match self.module_of(path) {
                Some(module) => {
                    found.insert(module);
                }
                None => return Ok(all.into_iter().collect()),
            }
        }
        if found.is_empty() {
            return Ok(Vec::new());
        }
        // A spec that names a changed one, or a module below it, may import it.
        let mut sources = BTreeMap::new();
        for path in &changes.present {
            if let Some(module) = self.module_of_lean(path)
                && let Some(source) = repository.read_file(path)?
            {
                sources
                    .entry(module)
                    .or_insert_with(String::new)
                    .push_str(&String::from_utf8_lossy(&source));
            }
        }
        loop {
            let before = found.len();
            for (module, source) in &sources {
                let names_changed = found.iter().any(|name| {
                    names_module(source, name) || names_module(source, &format!("{name}Check"))
                });
                if names_changed {
                    found.insert(module.clone());
                }
            }
            if found.len() == before {
                return Ok(found.into_iter().collect());
            }
        }
    }
}

fn render(report: &PlanReport) -> String {
    let mut out = format!(
        "{}: {}\nCompared the working tree with {} ({}).\n",
        report.decision.label(),
        report.reason,
        report.base,
        report.base_commit
    );
    for package in &report.packages {
        let _ = writeln!(
            out,
            "\nPackage {}: {}\n  {}",
            package.path,
            package.decision.label(),
            package.reason
        );
        if !package.specs.is_empty() {
            let _ = writeln!(out, "  Specs: {}", sanitize(&package.specs.join(", ")));
        }
        if package.proof_cached {
            out.push_str(
                "  The proofs are in the proof cache, so verify need not check them again.\n",
            );
        }
        for warning in &package.warnings {
            let _ = writeln!(out, "  Warning: {}", sanitize(warning));
        }
    }
    out.push('\n');
    for note in &report.notes {
        let _ = writeln!(out, "{note}");
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_human_report_names_each_package_and_what_it_needs() {
        let package = |decision, specs: &[&str], proof_cached| PackagePlan {
            path: "pkg".into(),
            decision,
            reason: "why".into(),
            proof_needed: false,
            comparison_needed: false,
            specs: specs.iter().map(|name| (*name).to_owned()).collect(),
            proof_key: None,
            proof_cached,
            change_count: 0,
            changes: Vec::new(),
            warnings: vec!["careful".into()],
        };
        let text = render(&PlanReport {
            schema_version: 1,
            command: "plan",
            decision: Decision::NeedsProof,
            outcome: Outcome::default(),
            reason: "because".into(),
            proof_needed: true,
            comparison_needed: true,
            base: "main".into(),
            base_commit: "abc".into(),
            affected_packages: Vec::new(),
            packages: vec![
                package(Decision::NotNeeded, &[], false),
                package(Decision::NeedsComparison, &["A", "B"], true),
            ],
            irrelevant_changes: Vec::new(),
            irrelevant_change_count: 0,
            notes: vec!["a note"],
        });
        assert_eq!(
            text,
            "needs_proof: because\nCompared the working tree with main (abc).\n\nPackage pkg: not_needed\n  why\n  Warning: careful\n\nPackage pkg: needs_comparison\n  why\n  Specs: A, B\n  The proofs are in the proof cache, so verify need not check them again.\n  Warning: careful\n\na note\n"
        );
    }
}
