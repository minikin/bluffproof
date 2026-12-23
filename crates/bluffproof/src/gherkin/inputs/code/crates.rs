//! The library crates of a Rust project that lie in it, by the names that code uses for them.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::{Path, PathBuf};
use std::rc::Rc;

use super::files::{MAX_FILES, Sources, inside, normal};

/// The root file of each crate by name.
type Names = BTreeMap<String, PathBuf>;

/// The crates that code can name: the parity tests, and each library by its root file.
#[derive(Default)]
pub(super) struct Crates {
    tests: Names,
    libraries: BTreeMap<PathBuf, Names>,
}

impl Crates {
    /// Reads the manifest of the project and those of its path dependencies, and of theirs.
    pub(super) fn read(sources: &Sources) -> Self {
        let mut manifests = Manifests {
            sources,
            read: BTreeMap::new(),
        };
        let mut found = Self::default();
        let mut queue = VecDeque::from([PathBuf::new()]);
        let mut seen = BTreeSet::new();
        while let Some(dir) = queue.pop_front() {
            if !seen.insert(dir.clone()) {
                continue;
            }
            let Some(manifest) = manifests.get(&dir) else {
                continue;
            };
            let own = library(&dir, &manifest);
            let mut names: Names = own.clone().into_iter().collect();
            for (name, path) in manifests.dependencies(&dir, &manifest) {
                let library = manifests
                    .get(&path)
                    .and_then(|manifest| library(&path, &manifest));
                if let Some((_, root)) = library {
                    names.insert(name.replace('-', "_"), root);
                    queue.push_back(path);
                }
            }
            if dir.as_os_str().is_empty() {
                found.tests.clone_from(&names);
            }
            if let Some((_, root)) = own {
                found.libraries.insert(root, names);
            }
        }
        found
    }

    /// The root file of the crate that is called `name` in the library with the root file `own`,
    /// or in the parity tests.
    pub(super) fn named(&self, own: Option<&Path>, name: &str) -> Option<&Path> {
        let names = own.map_or(Some(&self.tests), |own| self.libraries.get(own))?;
        names.get(name).map(PathBuf::as_path)
    }
}

/// The manifests read so far, by directory.
struct Manifests<'a> {
    sources: &'a Sources,
    read: BTreeMap<PathBuf, Option<Rc<toml::Table>>>,
}

impl Manifests<'_> {
    fn get(&mut self, dir: &Path) -> Option<Rc<toml::Table>> {
        if let Some(known) = self.read.get(dir) {
            return known.clone();
        }
        if self.read.len() >= MAX_FILES {
            return None;
        }
        let text = self.sources.text(&dir.join("Cargo.toml"));
        let found = text.and_then(|text| text.parse().ok()).map(Rc::new);
        self.read.insert(dir.to_path_buf(), found.clone());
        found
    }

    /// The name and the directory of each path dependency in the project. Only the tests of the
    /// project itself use `dev-dependencies`.
    fn dependencies(&mut self, dir: &Path, manifest: &toml::Table) -> Vec<(String, PathBuf)> {
        let kinds: &[&str] = if dir.as_os_str().is_empty() {
            &["dependencies", "dev-dependencies"]
        } else {
            &["dependencies"]
        };
        let targets = manifest.get("target").and_then(toml::Value::as_table);
        let targets = targets
            .into_iter()
            .flat_map(toml::Table::values)
            .filter_map(toml::Value::as_table);
        let mut found = Vec::new();
        for table in std::iter::once(manifest).chain(targets) {
            let tables = kinds.iter().filter_map(|kind| table.get(*kind)?.as_table());
            for (name, value) in tables.flatten() {
                let path = self.dependency(dir, name, value);
                found.extend(path.map(|path| (name.clone(), path)));
            }
        }
        found
    }

    fn dependency(&mut self, dir: &Path, name: &str, value: &toml::Value) -> Option<PathBuf> {
        let path = |value: &toml::Value| value.get("path")?.as_str().map(PathBuf::from);
        if value.get("workspace").and_then(toml::Value::as_bool) != Some(true) {
            return normal(&dir.join(path(value)?));
        }
        // The closest manifest with a workspace holds what its members share.
        for above in dir.ancestors() {
            let manifest = self.get(above);
            if let Some(workspace) = manifest.as_ref().and_then(|found| found.get("workspace")) {
                let shared = workspace.get("dependencies")?.get(name)?;
                return normal(&above.join(path(shared)?));
            }
        }
        None
    }
}

/// The name of the library that `manifest` in `dir` describes, and its root file.
fn library(dir: &Path, manifest: &toml::Table) -> Option<(String, PathBuf)> {
    let text = |table: &str, key: &str| {
        let value = manifest.get(table)?.get(key)?.as_str()?;
        Some(value.to_owned())
    };
    let name = text("lib", "name").or_else(|| text("package", "name"))?;
    let path = text("lib", "path").unwrap_or_else(|| "src/lib.rs".into());
    Some((name.replace('-', "_"), inside(&dir.join(path))?))
}
