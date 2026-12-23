//! Compiles `OpenSpec` capabilities listed under `[openspec]` in `.bluffproof.toml`.

mod parse;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};

use super::{FeatureSpec, module_name};
use crate::agents::ignored_path;
use crate::config::{Capabilities, Config, OpenSpecConfig};
use crate::report::OpenSpecReport;

const SPEC_FILE: &str = "spec.md";

/// The capabilities one run compiles, with what it leaves out.
#[derive(Default)]
pub(crate) struct Project {
    pub(crate) capabilities: Vec<Capability>,
    pub(crate) coverage: Coverage,
}

pub(crate) struct Capability {
    pub(crate) id: String,
    pub(crate) feature: FeatureSpec,
    pub(crate) text: Text,
}

/// What a capability says beyond its typed values, for `bluffproof diff`.
#[derive(Debug, Default)]
pub(crate) struct Text {
    /// Each requirement's name and the text above its first scenario.
    pub(crate) requirements: Vec<(String, String)>,
    /// Each `@enum` field and its variants.
    pub(crate) enums: Vec<(String, String)>,
    /// Everything outside the Requirements section.
    pub(crate) context: String,
    /// All tags and requirements, scenarios included: everything verification rests on.
    pub(crate) verified: String,
}

/// What the project keeps in `OpenSpec` beyond the capabilities it compiles.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Coverage {
    pub(crate) capabilities: Vec<String>,
    pub(crate) unverified: Vec<String>,
    /// Changes applied on top of the main specs.
    pub(crate) changes: Vec<String>,
    /// Active changes with deltas that `[openspec]` does not list.
    pub(crate) pending: Vec<String>,
    /// Listed changes that are archived already.
    pub(crate) archived: Vec<String>,
    /// Parts of the listed changes that have no effect, with their file and line.
    pub(crate) warnings: Vec<String>,
}

impl Coverage {
    fn exists(&self) -> bool {
        !(self.capabilities.is_empty() && self.unverified.is_empty() && self.pending.is_empty())
    }

    /// The report entry for a run that checked the capabilities `checked` accepts.
    pub(crate) fn report(&self, checked: impl Fn(&str) -> bool) -> Option<OpenSpecReport> {
        self.exists().then(|| {
            let (capabilities, filtered): (Vec<_>, Vec<_>) = self
                .capabilities
                .iter()
                .cloned()
                .partition(|id| checked(id));
            let unverified: BTreeSet<_> = self.unverified.iter().cloned().chain(filtered).collect();
            OpenSpecReport {
                capabilities,
                unverified_capabilities: unverified.into_iter().collect(),
                changes: self.changes.clone(),
                pending_changes: self.pending.clone(),
            }
        })
    }

    /// What `compile` tells the user it left out.
    pub(crate) fn notes(&self) -> Vec<String> {
        let mut notes = self.warnings.clone();
        if !self.unverified.is_empty() {
            notes.push(format!(
                "OpenSpec capabilities not compiled or verified: {}. List them under [openspec] capabilities in .bluffproof.toml.",
                self.unverified.join(", ")
            ));
        }
        if !self.capabilities.is_empty() && !self.pending.is_empty() {
            notes.push(format!(
                "OpenSpec changes not applied: {}. List them under [openspec] changes to verify them before they are archived.",
                self.pending.join(", ")
            ));
        }
        if !self.archived.is_empty() {
            notes.push(format!(
                "OpenSpec changes already archived: {}. Remove them from [openspec] changes.",
                self.archived.join(", ")
            ));
        }
        notes
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Node {
    File,
    Dir,
    /// A symlink or another special file. `to_dir` is a symlink that leads to a directory.
    Other {
        to_dir: bool,
    },
}

/// Files by their path from the project root. `None` is a symlink.
pub(crate) type Files = BTreeMap<String, Option<Vec<u8>>>;

/// Where specs are read from: the project directory, or one side of a comparison.
fn list_disk(root: &Path, dir: &Path) -> Result<Option<BTreeMap<String, Node>>, String> {
    let failed = |err: std::io::Error| format!("reading {}: {err}", dir.display());
    let entries = match fs::read_dir(root.join(dir)) {
        Ok(entries) => entries,
        Err(err) if err.kind() == ErrorKind::NotFound => return Ok(None),
        Err(err) => return Err(failed(err)),
    };
    let mut found = BTreeMap::new();
    for entry in entries {
        let entry = entry.map_err(failed)?;
        let name = entry
            .file_name()
            .into_string()
            .map_err(|name| format!("{} is not a UTF-8 path", dir.join(name).display()))?;
        let kind = entry.file_type().map_err(failed)?;
        found.insert(name, node(kind, &entry.path()));
    }
    Ok(Some(found))
}

/// The entries below `dir` in a tree held in memory, which has no empty directory.
fn list_memory(files: &Files, dir: &Path) -> Option<BTreeMap<String, Node>> {
    let mut found = BTreeMap::new();
    let prefix = format!("{}/", dir.display());
    for (path, content) in files.range(prefix.clone()..) {
        let Some(rest) = path.strip_prefix(&prefix) else {
            break;
        };
        let (name, node) = match (rest.split_once('/'), content) {
            (Some((name, _)), _) => (name, Node::Dir),
            (None, Some(_)) => (rest, Node::File),
            // Where the link leads is not recorded, so it is refused like a directory.
            (None, None) => (rest, Node::Other { to_dir: true }),
        };
        found.insert(name.to_owned(), node);
    }
    (!found.is_empty()).then_some(found)
}

#[derive(Clone, Copy)]
pub(crate) enum Tree<'a> {
    Disk(&'a Path),
    Memory(&'a Files),
}

impl Tree<'_> {
    /// The entries of `dir`, or `None` when it does not exist.
    fn list(self, dir: &Path) -> Result<Option<Vec<(String, Node)>>, String> {
        let found = match self {
            Self::Disk(root) => list_disk(root, dir)?,
            Self::Memory(files) => list_memory(files, dir),
        };
        Ok(found.map(|found| found.into_iter().collect()))
    }

    fn node(self, path: &Path) -> Result<Option<Node>, String> {
        match self {
            Self::Disk(root) => match fs::symlink_metadata(root.join(path)) {
                Ok(meta) => Ok(Some(node(meta.file_type(), &root.join(path)))),
                Err(err) if err.kind() == ErrorKind::NotFound => Ok(None),
                Err(err) => Err(format!("reading {}: {err}", path.display())),
            },
            Self::Memory(files) => Ok(match files.get(&path.display().to_string()) {
                Some(Some(_)) => Some(Node::File),
                Some(None) => Some(Node::Other { to_dir: true }),
                None => self.list(path)?.map(|_| Node::Dir),
            }),
        }
    }

    fn read(self, path: &Path) -> Result<String, String> {
        let failed = |err: &dyn std::fmt::Display| format!("reading {}: {err}", path.display());
        let bytes = match self {
            Self::Disk(root) => fs::read(root.join(path)).map_err(|err| failed(&err))?,
            Self::Memory(files) => files
                .get(&path.display().to_string())
                .cloned()
                .flatten()
                .ok_or_else(|| failed(&"not a regular file"))?,
        };
        String::from_utf8(bytes).map_err(|_| failed(&"not valid UTF-8"))
    }
}

fn node(kind: fs::FileType, path: &Path) -> Node {
    if kind.is_dir() {
        Node::Dir
    } else if kind.is_file() {
        Node::File
    } else {
        Node::Other {
            to_dir: path.is_dir(),
        }
    }
}

/// The spec files under a `specs` directory, keyed by capability path.
type SpecFiles = BTreeMap<String, PathBuf>;

/// Finds every capability under `specs` as `OpenSpec` does: dot entries are
/// skipped, and a directory symlink is not followed.
fn discover(tree: Tree<'_>, specs: &Path) -> Result<SpecFiles, String> {
    let mut found = SpecFiles::new();
    let mut pending = vec![(specs.to_path_buf(), Vec::<String>::new())];
    while let Some((dir, segments)) = pending.pop() {
        for (name, node) in tree.list(&dir)?.unwrap_or_default() {
            if name.starts_with('.') {
                continue;
            }
            let path = dir.join(&name);
            if node == Node::Dir {
                let mut segments = segments.clone();
                segments.push(name);
                pending.push((path, segments));
            } else if name == SPEC_FILE && !segments.is_empty() {
                found.insert(segments.join("/"), path);
            }
        }
    }
    Ok(found)
}

/// Rejects a Markdown file that `OpenSpec` skips although it reads as a spec: `Spec.md`,
/// `specs/spec.md`, or a delta such as `specs/orders.md` in a change.
fn check_unread(tree: Tree<'_>, specs: &Path, delta: bool) -> Result<(), String> {
    let mut pending = vec![(specs.to_path_buf(), true)];
    while let Some((dir, top)) = pending.pop() {
        for (name, node) in tree.list(&dir)?.unwrap_or_default() {
            if name.starts_with('.') {
                continue;
            }
            let path = dir.join(&name);
            if node == (Node::Other { to_dir: true }) {
                return Err(format!(
                    "refusing symlinked directory {}; OpenSpec does not follow it",
                    path.display()
                ));
            }
            if node == Node::Dir {
                pending.push((path, false));
                continue;
            }
            let spec = name.eq_ignore_ascii_case(SPEC_FILE);
            let markdown = Path::new(&name)
                .extension()
                .is_some_and(|ext| ext.eq_ignore_ascii_case("md"));
            let unread = if spec {
                top || name != SPEC_FILE
            } else {
                delta
                    && markdown
                    && tree
                        .read(&path)?
                        .to_lowercase()
                        .lines()
                        .any(|line| line.starts_with("##") && line.contains("requirement"))
            };
            if unread {
                return Err(format!(
                    "OpenSpec does not read {}; move it to {}/<capability>/{SPEC_FILE}",
                    path.display(),
                    specs.display()
                ));
            }
        }
    }
    Ok(())
}

struct Change {
    name: String,
    deltas: SpecFiles,
}

/// The `[openspec]` table resolved against the files on disk.
struct Selection {
    main: SpecFiles,
    specs: PathBuf,
    changes: Vec<Change>,
    ids: Vec<String>,
    all: bool,
    coverage: Coverage,
}

/// Active changes that carry spec deltas.
fn active_changes(tree: Tree<'_>, changes: &Path) -> Result<Vec<Change>, String> {
    let mut found = Vec::new();
    for (name, node) in tree.list(changes)?.unwrap_or_default() {
        if name == "archive" || name.starts_with('.') || node == Node::File {
            continue;
        }
        let deltas = discover(tree, &changes.join(&name).join("specs"))?;
        if !deltas.is_empty() {
            found.push(Change { name, deltas });
        }
    }
    Ok(found)
}

/// Whether `changes/archive` holds `name` under the date prefix `openspec archive` gives it.
fn is_archived(tree: Tree<'_>, changes: &Path, name: &str) -> Result<bool, String> {
    let entries = tree.list(&changes.join("archive"))?.unwrap_or_default();
    Ok(entries.iter().any(|(entry, _)| {
        entry.split_at_checked(11).is_some_and(|(date, archived)| {
            archived == name
                && date.char_indices().all(|(at, ch)| match at {
                    4 | 7 | 10 => ch == '-',
                    _ => ch.is_ascii_digit(),
                })
        })
    }))
}

fn select(tree: Tree<'_>, config: &OpenSpecConfig) -> Result<Selection, String> {
    let base = config.root();
    let specs = base.join("specs");
    let changes_dir = base.join("changes");
    check_plain_dir(tree, &specs)?;
    check_plain_dir(tree, &changes_dir)?;
    check_unread(tree, &specs, false)?;
    let main = discover(tree, &specs)?;
    let mut active = active_changes(tree, &changes_dir)?;
    let mut changes = Vec::new();
    let mut coverage = Coverage::default();
    for name in &config.changes {
        if let Some(at) = active.iter().position(|change| change.name == *name) {
            let deltas = changes_dir.join(name).join("specs");
            check_plain_dir(tree, &deltas)?;
            check_unread(tree, &deltas, true)?;
            changes.push(active.remove(at));
            coverage.changes.push(name.clone());
        } else {
            check_inactive(tree, &changes_dir, name)?;
            // The main specs hold it now, so what is verified is what they say.
            coverage.archived.push(name.clone());
        }
    }
    coverage.pending = active.iter().map(|change| change.name.clone()).collect();
    let known: BTreeSet<String> = main
        .keys()
        .chain(changes.iter().flat_map(|change| change.deltas.keys()))
        .cloned()
        .collect();
    let (ids, all) = match &config.capabilities {
        Capabilities::All(_) => (known.iter().cloned().collect(), true),
        Capabilities::Listed(ids) => (ids.clone(), false),
    };
    if let Some(id) = ids.iter().find(|id| !known.contains(*id)) {
        return Err(unknown_capability(&specs, &active, id));
    }
    coverage.unverified = known.into_iter().filter(|id| !ids.contains(id)).collect();
    Ok(Selection {
        main,
        specs,
        changes,
        ids,
        all,
        coverage,
    })
}

/// A listed change without deltas is an error, unless it is archived already.
fn check_inactive(tree: Tree<'_>, changes_dir: &Path, name: &str) -> Result<(), String> {
    if tree.node(&changes_dir.join(name))?.is_some() {
        check_unread(tree, &changes_dir.join(name).join("specs"), true)?;
        return Err(format!(
            "[openspec] lists change {name:?}, but {} has no spec deltas. Write them, or remove the change from .bluffproof.toml.",
            changes_dir.join(name).join("specs").display()
        ));
    }
    if is_archived(tree, changes_dir, name)? {
        return Ok(());
    }
    Err(format!(
        "[openspec] lists change {name:?}, but {} does not exist. Remove it from .bluffproof.toml.",
        changes_dir.join(name).display()
    ))
}

/// Why the listed capability `id` cannot be compiled.
fn unknown_capability(specs: &Path, active: &[Change], id: &str) -> String {
    let path = specs.join(id).join(SPEC_FILE);
    let hint = active
        .iter()
        .find(|change| change.deltas.contains_key(id))
        .map_or_else(
            || "Check the path, or remove it from .bluffproof.toml.".to_owned(),
            |change| {
                format!(
                    "Change {:?} adds it; list that change under [openspec] changes.",
                    change.name
                )
            },
        );
    format!(
        "[openspec] lists capability {id:?}, but {} does not exist. {hint}",
        path.display()
    )
}

fn check_plain_dir(tree: Tree<'_>, relative: &Path) -> Result<(), String> {
    let mut path = PathBuf::new();
    for part in relative.components() {
        path.push(part);
        match tree.node(&path)? {
            Some(Node::Dir) => {}
            Some(_) => {
                return Err(format!(
                    "{} must be a directory and not a symlink",
                    path.display()
                ));
            }
            None => return Ok(()),
        }
    }
    Ok(())
}

fn read_spec(tree: Tree<'_>, path: &Path) -> Result<String, String> {
    if ignored_path(path) {
        return Err(format!(
            "{} is in a directory the verification stamp does not cover; rename that directory",
            path.display()
        ));
    }
    if tree.node(path)? != Some(Node::File) {
        return Err(format!(
            "{} must be a regular file and not a symlink",
            path.display()
        ));
    }
    let source = tree.read(path)?;
    if source.contains('\0') {
        return Err(format!(
            "reading {}: spec contains NUL bytes",
            path.display()
        ));
    }
    Ok(source)
}

/// The slug a capability path compiles to, `identity/user-auth` as `identity-user-auth`.
fn slug(id: &str) -> Result<(String, String), String> {
    let slug = id.replace('/', "-");
    module_name(&slug).map_or_else(
        |_| {
            Err(format!(
                "OpenSpec capability {id:?} cannot name a Lean module; use lowercase letters, digits, `-` and `_`, with a letter first and at most 80 characters"
            ))
        },
        |module| Ok((slug.clone(), module)),
    )
}

/// The slug and module of every capability, checked for collisions.
fn names(ids: &[String]) -> Result<Vec<(String, String)>, String> {
    let mut modules = BTreeMap::new();
    ids.iter()
        .map(|id| {
            let (slug, module) = slug(id)?;
            if let Some(first) = modules.insert(module.to_ascii_lowercase(), id) {
                return Err(format!(
                    "OpenSpec capabilities {first:?} and {id:?} both compile to Lean module {module}; rename one"
                ));
            }
            Ok((slug, module))
        })
        .collect()
}

fn config(root: &Path, config_path: Option<&Path>) -> Result<Option<OpenSpecConfig>, String> {
    Ok(Config::load(root, config_path)?.and_then(|(_, config)| config.openspec))
}

/// Reads every capability `[openspec]` lists, with the listed changes applied. A project without
/// that table compiles none, and its capabilities are reported as unverified.
pub(crate) fn load(root: &Path, config_path: Option<&Path>) -> Result<Project, String> {
    load_from(Tree::Disk(root), config(root, config_path)?.as_ref())
}

/// `load` for any tree and an already parsed `[openspec]` table.
pub(crate) fn load_from(
    tree: Tree<'_>,
    config: Option<&OpenSpecConfig>,
) -> Result<Project, String> {
    let Some(config) = config else {
        return Ok(Project {
            capabilities: Vec::new(),
            coverage: Coverage {
                unverified: discover(tree, Path::new("openspec/specs")).map_or_else(
                    |_| vec!["openspec/specs".into()],
                    |specs| specs.into_keys().collect(),
                ),
                ..Coverage::default()
            },
        });
    };
    let mut selection = select(tree, config)?;
    names(&selection.ids)?;
    let mut capabilities = Vec::new();
    let mut warnings = Vec::new();
    for id in &selection.ids {
        if let Some(capability) = read_capability(tree, &selection, id, &mut warnings)? {
            capabilities.push(capability);
        } else {
            selection.coverage.unverified.push(id.clone());
        }
    }
    selection.coverage.unverified.sort();
    selection.coverage.warnings = warnings;
    selection.coverage.capabilities = capabilities
        .iter()
        .map(|capability| capability.id.clone())
        .collect();
    Ok(Project {
        capabilities,
        coverage: selection.coverage,
    })
}

/// `None` is a capability a change retires, under `capabilities = "all"`.
fn read_capability(
    tree: Tree<'_>,
    selection: &Selection,
    id: &str,
    warnings: &mut Vec<String>,
) -> Result<Option<Capability>, String> {
    let (slug, _) = slug(id)?;
    let mut sources = parse::Sources::default();
    let mut spec = selection
        .main
        .get(id)
        .map(|path| parse::parse_main(&mut sources, path.clone(), &read_spec(tree, path)?))
        .transpose()?;
    for change in &selection.changes {
        if let Some(path) = change.deltas.get(id) {
            let source = read_spec(tree, path)?;
            spec = Some(parse::overlay(&mut sources, spec, path.clone(), &source)?);
        }
    }
    warnings.append(&mut sources.1);
    let path = selection.specs.join(id).join(SPEC_FILE);
    match spec {
        Some(spec) if !spec.is_empty() => Ok(Some(Capability {
            id: id.to_owned(),
            feature: parse::to_feature(&sources, id, &slug, &spec)?,
            text: spec.text(),
        })),
        Some(_) if selection.all && !selection.changes.is_empty() => Ok(None),
        _ => Err(format!(
            "{}: line 1: the capability has no `### Requirement: <name>` left to verify. Add one, or remove {id:?} from [openspec] capabilities.",
            path.display()
        )),
    }
}

/// The slug and module of each compiled capability, without reading its spec.
pub(crate) fn identities(root: &Path) -> Result<Vec<(String, String)>, String> {
    config(root, None)?.map_or_else(
        || Ok(Vec::new()),
        |config| names(&select(Tree::Disk(root), &config)?.ids),
    )
}

/// Whether the project's config opts into `OpenSpec`. `Err` is a config that mentions it and
/// cannot be read.
pub(crate) fn configured(root: &Path) -> Result<Option<OpenSpecConfig>, ()> {
    config(root, None).or_else(|_| {
        let text = fs::read(root.join(".bluffproof.toml")).unwrap_or_default();
        if String::from_utf8_lossy(&text).contains("openspec") {
            Err(())
        } else {
            Ok(None)
        }
    })
}

/// Whether `relative`, a lower-case path, is a spec that verification reads: the main spec of a
/// compiled capability, or its delta in a listed change.
pub(crate) fn is_verified_spec(root: &Path, relative: &Path) -> bool {
    if relative.file_name() != Some(SPEC_FILE.as_ref()) {
        return false;
    }
    let config = match configured(root) {
        Ok(Some(config)) => config,
        Ok(None) => return false,
        Err(()) => {
            return relative
                .components()
                .any(|part| part.as_os_str() == "specs");
        }
    };
    let folded = |text: &str| text.to_lowercase();
    let Some((change, id)) = spec_location(&config, relative) else {
        return false;
    };
    change.is_none_or(|change| config.changes.iter().any(|listed| folded(listed) == change))
        && match &config.capabilities {
            Capabilities::All(_) => true,
            Capabilities::Listed(ids) => ids.iter().any(|listed| folded(listed) == id),
        }
}

/// The change, unless it is a main spec, and the capability of a `spec.md`, all lower-case.
fn spec_location(config: &OpenSpecConfig, relative: &Path) -> Option<(Option<String>, String)> {
    let relative = relative.to_str()?.replace('\\', "/").to_lowercase();
    let base = config.root().to_str()?.to_lowercase();
    let rest = relative
        .strip_prefix(&base)?
        .strip_prefix('/')?
        .strip_suffix("/spec.md")?;
    if let Some(id) = rest.strip_prefix("specs/") {
        return Some((None, id.to_owned()));
    }
    let (change, id) = rest.strip_prefix("changes/")?.split_once("/specs/")?;
    Some((Some(change.to_owned()), id.to_owned()))
}

/// The lower-case capability a spec file belongs to.
pub(crate) fn capability_of(root: &Path, relative: &Path) -> Option<String> {
    let config = configured(root).ok().flatten()?;
    spec_location(&config, relative).map(|(_, id)| id)
}

/// The specs verification reads and what each of their capabilities requires, for the guard that
/// notices changes to them.
#[derive(Default)]
pub(crate) struct Verified {
    /// Each spec file, from the project root.
    pub(crate) files: Vec<PathBuf>,
    /// `Text::verified` by lower-case capability. One that cannot be read is left out.
    pub(crate) requirements: BTreeMap<String, String>,
}

pub(crate) fn verified(root: &Path) -> Verified {
    let mut found = Verified::default();
    let Ok(Some(config)) = configured(root) else {
        return found;
    };
    let tree = Tree::Disk(root);
    let changes = config.root().join("changes");
    let dirs = std::iter::once(config.root().join("specs")).chain(
        config
            .changes
            .iter()
            .map(|change| changes.join(change).join("specs")),
    );
    for dir in dirs {
        for (id, path) in discover(tree, &dir).unwrap_or_default() {
            let listed = match &config.capabilities {
                Capabilities::All(_) => true,
                Capabilities::Listed(ids) => ids.contains(&id),
            };
            if listed {
                found.files.push(path);
            }
        }
    }
    if let Ok(selection) = select(tree, &config) {
        for id in &selection.ids {
            if let Ok(Some(capability)) = read_capability(tree, &selection, id, &mut Vec::new()) {
                found
                    .requirements
                    .insert(id.to_lowercase(), capability.text.verified);
            }
        }
    }
    found
}

/// Whether `relative` lies in a directory whose specs verification reads.
pub(crate) fn is_verified_tree(root: &Path, relative: &Path) -> bool {
    let Ok(Some(config)) = configured(root) else {
        return false;
    };
    let base = config.root();
    relative.starts_with(base.join("specs"))
        || config
            .changes
            .iter()
            .any(|change| relative.starts_with(base.join("changes").join(change)))
}

/// Whether `openspec archive <change>` would change a requirement this project verifies. A listed
/// change is part of what is verified already, so archiving it changes nothing.
pub(crate) fn archive_changes_verified(root: &Path, change: Option<&str>) -> bool {
    let config = match configured(root) {
        Ok(Some(config)) => config,
        Ok(None) => return false,
        Err(()) => return true,
    };
    let Some(change) = change else {
        return true;
    };
    if config.changes.iter().any(|listed| listed == change) {
        return false;
    }
    let Capabilities::Listed(ids) = &config.capabilities else {
        return true;
    };
    discover(
        Tree::Disk(root),
        &config.root().join("changes").join(change).join("specs"),
    )
    .map_or(true, |deltas| ids.iter().any(|id| deltas.contains_key(id)))
}

#[cfg(test)]
mod tests {
    use std::fs;

    use super::load;

    const SPEC: &str = "## Purpose\n\nX\n\n## Requirements\n\n### Requirement: R\n\nSHALL\n\n#### Scenario: S\n\n- **GIVEN** a is 1\n- **WHEN** run\n- **THEN** b is 1\n";

    fn project(id: &str, config: &str) -> tempfile::TempDir {
        let root = tempfile::tempdir().expect("project");
        let dir = root.path().join("openspec/specs").join(id);
        fs::create_dir_all(&dir).expect("specs");
        fs::write(dir.join("spec.md"), SPEC).expect("spec");
        fs::write(root.path().join(".bluffproof.toml"), config).expect("config");
        root
    }

    #[test]
    fn a_spec_change_changes_the_verification_fingerprint() {
        let root = project("orders", "[openspec]\ncapabilities = [\"orders\"]\n");
        let before = crate::agents::fingerprint(root.path()).expect("fingerprint");
        fs::write(
            root.path().join("openspec/specs/orders/spec.md"),
            SPEC.replace("b is 1", "b is 2"),
        )
        .expect("edit");
        let after = crate::agents::fingerprint(root.path()).expect("fingerprint");
        assert_ne!(before, after);
    }

    #[test]
    fn specs_the_fingerprint_or_openspec_would_miss_are_refused() {
        let root = project("target", "[openspec]\ncapabilities = \"all\"\n");
        let err = load(root.path(), None).err().expect("ignored directory");
        assert!(err.contains("stamp does not cover"), "{err}");

        let root = project("orders", "[openspec]\ncapabilities = \"all\"\n");
        assert_eq!(
            load(root.path(), None).expect("valid").capabilities.len(),
            1
        );
        let stray = root.path().join("openspec/specs/spec.md");
        fs::write(&stray, SPEC).expect("stray");
        let err = load(root.path(), None).err().expect("stray spec");
        assert!(err.contains("OpenSpec does not read"), "{err}");
        fs::remove_file(&stray).expect("remove");

        #[cfg(unix)]
        {
            let link = root.path().join("openspec/specs/linked");
            std::os::unix::fs::symlink("orders", link).expect("symlink");
            let err = load(root.path(), None).err().expect("symlink");
            assert!(err.contains("refusing symlinked directory"), "{err}");
        }
    }
}
