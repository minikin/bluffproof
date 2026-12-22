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
        let mut notes = Vec::new();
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

/// The spec files under a `specs` directory, keyed by capability path.
type SpecFiles = BTreeMap<String, PathBuf>;

/// Finds every capability under `specs`, relative to `root`, as `OpenSpec` does: dot entries are
/// skipped, and a directory symlink is not followed.
fn discover(root: &Path, specs: &Path) -> Result<SpecFiles, String> {
    let mut found = SpecFiles::new();
    let mut pending = vec![(specs.to_path_buf(), Vec::<String>::new())];
    while let Some((dir, segments)) = pending.pop() {
        let failed = |err: std::io::Error| format!("reading {}: {err}", dir.display());
        let entries = match fs::read_dir(root.join(&dir)) {
            Ok(entries) => entries,
            Err(err) if err.kind() == ErrorKind::NotFound && segments.is_empty() => continue,
            Err(err) => return Err(failed(err)),
        };
        for entry in entries {
            let entry = entry.map_err(failed)?;
            let name = entry
                .file_name()
                .into_string()
                .map_err(|name| format!("{} is not a UTF-8 path", dir.join(name).display()))?;
            if name.starts_with('.') {
                continue;
            }
            let path = dir.join(&name);
            if entry.file_type().map_err(failed)?.is_dir() {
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
fn check_unread(root: &Path, specs: &Path, delta: bool) -> Result<(), String> {
    let mut pending = vec![(specs.to_path_buf(), true)];
    while let Some((dir, top)) = pending.pop() {
        let Ok(entries) = fs::read_dir(root.join(&dir)) else {
            continue;
        };
        for entry in entries.flatten() {
            let name = entry.file_name().to_string_lossy().into_owned();
            let path = dir.join(&name);
            if name.starts_with('.') {
                continue;
            }
            let linked = entry.file_type().is_ok_and(|kind| kind.is_symlink());
            if linked && root.join(&path).is_dir() {
                return Err(format!(
                    "refusing symlinked directory {}; OpenSpec does not follow it",
                    path.display()
                ));
            }
            if !linked && root.join(&path).is_dir() {
                pending.push((path, false));
                continue;
            }
            let spec = name.eq_ignore_ascii_case(SPEC_FILE);
            let holds_delta = || {
                Path::new(&name)
                    .extension()
                    .is_some_and(|ext| ext.eq_ignore_ascii_case("md"))
                    && fs::read_to_string(root.join(&path)).is_ok_and(|source| {
                        source
                            .to_lowercase()
                            .lines()
                            .any(|line| line.starts_with("##") && line.contains("requirement"))
                    })
            };
            if (spec && (top || name != SPEC_FILE)) || (!spec && delta && holds_delta()) {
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
fn active_changes(root: &Path, changes: &Path) -> Result<Vec<Change>, String> {
    let entries = match fs::read_dir(root.join(changes)) {
        Ok(entries) => entries,
        Err(err) if err.kind() == ErrorKind::NotFound => return Ok(Vec::new()),
        Err(err) => return Err(format!("reading {}: {err}", changes.display())),
    };
    let mut found = Vec::new();
    for entry in entries {
        let entry = entry.map_err(|err| format!("reading {}: {err}", changes.display()))?;
        let Ok(name) = entry.file_name().into_string() else {
            return Err(format!(
                "{} holds a path that is not UTF-8",
                changes.display()
            ));
        };
        if name == "archive" || name.starts_with('.') || !entry.path().is_dir() {
            continue;
        }
        let deltas = discover(root, &changes.join(&name).join("specs"))?;
        if !deltas.is_empty() {
            found.push(Change { name, deltas });
        }
    }
    found.sort_by(|a, b| a.name.cmp(&b.name));
    Ok(found)
}

/// Whether `changes/archive` holds `name` under the date prefix `openspec archive` gives it.
fn is_archived(root: &Path, changes: &Path, name: &str) -> bool {
    fs::read_dir(root.join(changes).join("archive"))
        .into_iter()
        .flatten()
        .flatten()
        .any(|entry| {
            let entry = entry.file_name();
            let Some((date, archived)) =
                entry.to_str().and_then(|entry| entry.split_at_checked(11))
            else {
                return false;
            };
            archived == name
                && date.char_indices().all(|(at, ch)| match at {
                    4 | 7 | 10 => ch == '-',
                    _ => ch.is_ascii_digit(),
                })
        })
}

fn select(root: &Path, config: &OpenSpecConfig) -> Result<Selection, String> {
    let base = config.root();
    let specs = base.join("specs");
    let changes_dir = base.join("changes");
    check_plain_dir(root, &specs)?;
    check_plain_dir(root, &changes_dir)?;
    check_unread(root, &specs, false)?;
    let main = discover(root, &specs)?;
    let mut active = active_changes(root, &changes_dir)?;
    let mut changes = Vec::new();
    let mut coverage = Coverage::default();
    for name in &config.changes {
        if let Some(at) = active.iter().position(|change| change.name == *name) {
            let deltas = changes_dir.join(name).join("specs");
            check_plain_dir(root, &deltas)?;
            check_unread(root, &deltas, true)?;
            changes.push(active.remove(at));
            coverage.changes.push(name.clone());
        } else if root.join(&changes_dir).join(name).is_dir() {
            check_unread(root, &changes_dir.join(name).join("specs"), true)?;
            return Err(format!(
                "[openspec] lists change {name:?}, but {} has no spec deltas. Write them, or remove the change from .bluffproof.toml.",
                changes_dir.join(name).join("specs").display()
            ));
        } else if is_archived(root, &changes_dir, name) {
            // The main specs hold it now, so what is verified is what they say.
            coverage.archived.push(name.clone());
        } else {
            return Err(format!(
                "[openspec] lists change {name:?}, but {} does not exist. Remove it from .bluffproof.toml.",
                changes_dir.join(name).display()
            ));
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
    for id in &ids {
        if known.contains(id) {
            continue;
        }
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
        return Err(format!(
            "[openspec] lists capability {id:?}, but {} does not exist. {hint}",
            path.display()
        ));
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

/// Rejects a symlink on the way to `relative`, which could move specs out of the fingerprint.
fn check_plain_dir(root: &Path, relative: &Path) -> Result<(), String> {
    let mut path = PathBuf::new();
    for part in relative.components() {
        path.push(part);
        match fs::symlink_metadata(root.join(&path)) {
            Ok(meta) if meta.is_dir() => {}
            Ok(_) => {
                return Err(format!(
                    "{} must be a directory and not a symlink",
                    path.display()
                ));
            }
            Err(err) if err.kind() == ErrorKind::NotFound => return Ok(()),
            Err(err) => return Err(format!("reading {}: {err}", path.display())),
        }
    }
    Ok(())
}

fn read_spec(root: &Path, path: &Path) -> Result<String, String> {
    if ignored_path(path) {
        return Err(format!(
            "{} is in a directory the verification stamp does not cover; rename that directory",
            path.display()
        ));
    }
    let failed = |err: std::io::Error| format!("reading {}: {err}", path.display());
    let full = root.join(path);
    let meta = fs::symlink_metadata(&full).map_err(failed)?;
    if !meta.is_file() {
        return Err(format!(
            "{} must be a regular file and not a symlink",
            path.display()
        ));
    }
    let source = fs::read_to_string(&full).map_err(failed)?;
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
    let Some(config) = config(root, config_path)? else {
        return Ok(Project {
            capabilities: Vec::new(),
            coverage: Coverage {
                unverified: discover(root, Path::new("openspec/specs")).map_or_else(
                    |_| vec!["openspec/specs".into()],
                    |specs| specs.into_keys().collect(),
                ),
                ..Coverage::default()
            },
        });
    };
    let mut selection = select(root, &config)?;
    names(&selection.ids)?;
    let mut capabilities = Vec::new();
    for id in &selection.ids {
        if let Some(feature) = read_capability(root, &selection, id)? {
            capabilities.push(Capability {
                id: id.clone(),
                feature,
            });
        } else {
            selection.coverage.unverified.push(id.clone());
        }
    }
    selection.coverage.unverified.sort();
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
    root: &Path,
    selection: &Selection,
    id: &str,
) -> Result<Option<FeatureSpec>, String> {
    let (slug, _) = slug(id)?;
    let mut sources = parse::Sources::default();
    let mut spec = selection
        .main
        .get(id)
        .map(|path| parse::parse_main(&mut sources, path.clone(), &read_spec(root, path)?))
        .transpose()?;
    for change in &selection.changes {
        if let Some(path) = change.deltas.get(id) {
            let source = read_spec(root, path)?;
            spec = Some(parse::overlay(&mut sources, spec, path.clone(), &source)?);
        }
    }
    let path = selection.specs.join(id).join(SPEC_FILE);
    match spec {
        Some(spec) if !spec.is_empty() => parse::to_feature(&sources, id, &slug, &spec).map(Some),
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
        |config| names(&select(root, &config)?.ids),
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
    let base = PathBuf::from(folded(&config.root().to_string_lossy()));
    let Some(rest) = relative
        .strip_prefix(&base)
        .ok()
        .and_then(|rest| rest.parent()?.to_str())
        .map(|rest| rest.replace('\\', "/"))
    else {
        return false;
    };
    let id = rest.strip_prefix("specs/").or_else(|| {
        let (change, id) = rest.strip_prefix("changes/")?.split_once("/specs/")?;
        config
            .changes
            .iter()
            .any(|listed| folded(listed) == change)
            .then_some(id)
    });
    id.is_some_and(|id| match &config.capabilities {
        Capabilities::All(_) => true,
        Capabilities::Listed(ids) => ids.iter().any(|listed| folded(listed) == id),
    })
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
        root,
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
