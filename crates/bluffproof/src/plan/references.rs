//! Code that a package's Cargo manifests and Rust files refer to. This finds plain path
//! dependencies, `#[path]` and `include!` with a written path. It cannot find everything, so it
//! only ever adds to what counts as an input.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use crate::repository::{RepoPath, Repository, file_name, join, parent, resolve, within};

pub(super) struct References<'a> {
    repository: &'a Repository,
    present: &'a BTreeSet<RepoPath>,
    /// What each file refers to, because packages share dependencies.
    seen: BTreeMap<RepoPath, Vec<RepoPath>>,
}

impl<'a> References<'a> {
    pub(super) fn new(repository: &'a Repository, present: &'a BTreeSet<RepoPath>) -> Self {
        Self {
            repository,
            present,
            seen: BTreeMap::new(),
        }
    }

    /// The files and directories the package refers to, directly or through a dependency.
    pub(super) fn of(&mut self, package: &RepoPath) -> Result<BTreeSet<RepoPath>, String> {
        let mut found = BTreeSet::new();
        let mut searched: Vec<RepoPath> = Vec::new();
        let mut pending = vec![package.clone()];
        while let Some(at) = pending.pop() {
            if searched.iter().any(|dir| within(&at, dir)) {
                continue;
            }
            searched.push(at.clone());
            let files: Vec<&RepoPath> = self
                .present
                .range(at.clone()..)
                .take_while(|path| path.starts_with(&at))
                .filter(|path| within(path, &at))
                .collect();
            for file in files {
                for target in self.in_file(file)? {
                    if self.exists(&target) && !target.is_empty() {
                        pending.push(target.clone());
                        found.insert(target);
                    }
                }
            }
        }
        Ok(found)
    }

    fn exists(&self, path: &RepoPath) -> bool {
        self.present.contains(path) || {
            let below = join(path, b"");
            self.present
                .range(below.clone()..)
                .next()
                .is_some_and(|first| first.starts_with(&below))
        }
    }

    fn in_file(&mut self, path: &RepoPath) -> Result<Vec<RepoPath>, String> {
        let manifest = file_name(path) == b"Cargo.toml";
        if !manifest && !path.ends_with(b".rs") {
            return Ok(Vec::new());
        }
        if let Some(known) = self.seen.get(path) {
            return Ok(known.clone());
        }
        let source = self.repository.read_file(path)?.unwrap_or_default();
        let source = String::from_utf8_lossy(&source);
        let found = if manifest {
            self.in_manifest(path, &source)?
        } else {
            self.in_rust(path, &source)
        };
        self.seen.insert(path.clone(), found.clone());
        Ok(found)
    }

    fn in_manifest(&self, path: &[u8], source: &str) -> Result<Vec<RepoPath>, String> {
        let Ok(manifest) = source.parse::<toml::Table>() else {
            return Ok(Vec::new());
        };
        let dir = parent(path);
        let mut found = Vec::new();
        let mut inherited = Vec::new();
        for (name, dependency) in dependencies(&manifest) {
            if let Some(target) = dependency.get("path").and_then(toml::Value::as_str) {
                found.extend(resolve(dir, Path::new(target)));
            } else if dependency.get("workspace").is_some() {
                inherited.push(name);
            }
        }
        // `workspace = true` takes the path from the closest workspace manifest above.
        let mut at = dir;
        while !inherited.is_empty() {
            if let Some(source) = self.repository.read_file(&join(at, b"Cargo.toml"))?
                && let Ok(manifest) = String::from_utf8_lossy(&source).parse::<toml::Table>()
                && let Some(workspace) = manifest.get("workspace")
            {
                let shared = workspace.get("dependencies");
                let targets = inherited.iter().filter_map(|name| {
                    let target = shared?.get(name)?.get("path")?.as_str()?;
                    resolve(at, Path::new(target))
                });
                found.extend(targets);
                break;
            }
            if at.is_empty() {
                break;
            }
            at = parent(at);
        }
        Ok(found)
    }

    fn in_rust(&self, path: &[u8], source: &str) -> Vec<RepoPath> {
        let dir = parent(path);
        let mut crate_dir = dir;
        while !crate_dir.is_empty() && !self.present.contains(&join(crate_dir, b"Cargo.toml")) {
            crate_dir = parent(crate_dir);
        }
        written_paths(source)
            .into_iter()
            .filter_map(|target| match target.strip_prefix('/') {
                // As in `concat!(env!("CARGO_MANIFEST_DIR"), "/../x")`.
                Some(target) => resolve(crate_dir, Path::new(target)),
                None => resolve(dir, Path::new(target)),
            })
            .collect()
    }
}

/// Every dependency table entry of a manifest, for all targets and patches.
fn dependencies(manifest: &toml::Table) -> Vec<(&String, &toml::Value)> {
    const KINDS: [&str; 5] = [
        "dependencies",
        "dev-dependencies",
        "build-dependencies",
        "dev_dependencies",
        "build_dependencies",
    ];
    let mut found = Vec::new();
    let mut scopes = vec![manifest];
    let targets = manifest.get("target").and_then(toml::Value::as_table);
    scopes.extend(
        targets
            .into_iter()
            .flat_map(|targets| targets.values().filter_map(toml::Value::as_table)),
    );
    for scope in scopes {
        for kind in KINDS {
            found.extend(
                scope
                    .get(kind)
                    .and_then(toml::Value::as_table)
                    .into_iter()
                    .flatten(),
            );
        }
    }
    let patches = manifest.get("patch").and_then(toml::Value::as_table);
    for registry in patches.into_iter().flat_map(|patches| patches.values()) {
        found.extend(registry.as_table().into_iter().flatten());
    }
    found
}

/// The string literals after `include!`, `include_str!`, `include_bytes!` and `path =`.
fn written_paths(source: &str) -> Vec<&str> {
    /// Long enough for any `concat!` of a path.
    const WINDOW: usize = 400;
    let mut found = Vec::new();
    for marker in ["include", "path"] {
        for (at, _) in source.match_indices(marker) {
            let rest = &source[at + marker.len()..];
            let starts = if marker == "path" {
                rest.trim_start().starts_with('=')
            } else {
                ["!", "_str!", "_bytes!"]
                    .iter()
                    .any(|macro_end| rest.starts_with(macro_end))
            };
            if !starts {
                continue;
            }
            let mut end = rest.len().min(WINDOW);
            while !rest.is_char_boundary(end) {
                end -= 1;
            }
            let rest = &rest[..end];
            let rest = &rest[..rest.find([';', ']']).unwrap_or(rest.len())];
            found.extend(rest.split('"').skip(1).step_by(2));
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn written_paths_are_found_in_attributes_and_macros() {
        let source = r#"
            #[path = "../../other/tests/shared.rs"]
            mod shared;
            #[cfg_attr(unix, path = "unix.rs")]
            mod os;
            const A: &str = include_str!("../a.md");
            const B: &[u8] = include_bytes!(concat!(env!("CARGO_MANIFEST_DIR"), "/../b.bin"));
            let path = "not/a/file"; let other = "ignored";
        "#;
        let found = written_paths(source);
        for path in [
            "../../other/tests/shared.rs",
            "unix.rs",
            "../a.md",
            "/../b.bin",
        ] {
            assert!(found.contains(&path), "{path}: {found:?}");
        }
        assert!(!found.contains(&"ignored"));
    }
}
