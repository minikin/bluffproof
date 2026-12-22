//! Names everything a proof result depends on, so that a cache can keep it.

use std::collections::BTreeMap;

use crate::digest::{Algorithm, Digest};
use crate::repository::{
    Layout, NodeKind, Repository, Visit, is_saved_inputs, join, shown, within,
};

const INCLUDE: &[u8] = b"include_str";

/// What the key covers besides the files.
#[derive(Clone, Copy)]
pub(crate) struct ProofVersions<'a> {
    /// Names the Lean that checks the proofs. The pinned toolchain is enough where the installed
    /// one is known to match it. `lean --version` also covers the platform.
    pub(crate) lean: &'a str,
    pub(crate) bluffproof: &'a str,
}

/// The key `verify` and `plan` use for the package on disk. The Lean version in it is the pinned
/// one: a cache entry names the Lean that ran, because only `verify` can start it to ask.
pub(crate) fn package_key(repository: &Repository, package: &[u8]) -> Result<String, String> {
    let toolchain = join(package, b"formal/lean-toolchain");
    let lean = repository.read_file(&toolchain)?.unwrap_or_default();
    let lean = String::from_utf8_lossy(&lean);
    let versions = ProofVersions {
        lean: lean.trim(),
        bluffproof: env!("CARGO_PKG_VERSION"),
    };
    proof_cache_key(repository, package, versions)
}

/// The key of a package's proofs: a hash of the specs, every file in `formal/` and in the Lake
/// packages it requires (Lean sources, lakefiles, manifest and toolchain), the `[openspec]` table
/// with the `OpenSpec` directory, and `versions`. Suites, the saved inputs in
/// `specs/corpus/<slug>.jsonl` and build output are left out, because no Lean stage reads them.
///
/// The key says nothing about the implementation: a cached proof never replaces Oracle Parity.
/// A link or special file is an error, because its content is not known. So is a Lean file that
/// uses `include_str`, which reads a file from anywhere.
pub(crate) fn proof_cache_key(
    repository: &Repository,
    package: &[u8],
    versions: ProofVersions<'_>,
) -> Result<String, String> {
    let layout = Layout::load(package, &|path| repository.read_file(path))?;
    let is_lake_dir = |path: &[u8]| {
        layout
            .lake
            .iter()
            .any(|dir| within(path, &join(dir, b".lake")))
    };
    let mut files = BTreeMap::new();
    let mut refused = None;
    let roots = layout
        .lake
        .iter()
        .chain([&layout.specs])
        .chain(&layout.openspec);
    for root in roots {
        let start = repository.walk(root, &mut |path, node| {
            if is_lake_dir(path) {
                return Visit::Skip;
            }
            if matches!(node.kind, NodeKind::File { .. }) && is_saved_inputs(&layout.specs, path) {
                return Visit::Skip;
            }
            // `buildDir` can name a directory that also holds sources, and Lake reads those.
            if layout.is_build_output(path)
                && matches!(node.kind, NodeKind::File { .. })
                && !path.ends_with(b".lean")
            {
                return Visit::Skip;
            }
            match node.kind {
                NodeKind::File { .. } => {
                    files.insert(path.to_vec(), *node);
                }
                NodeKind::Dir => {}
                NodeKind::Link { .. } | NodeKind::Special => refused = Some(path.to_vec()),
            }
            Visit::Enter
        })?;
        if let crate::repository::Start::Blocked(path) = start {
            refused = Some(path);
        }
    }
    if let Some(path) = refused {
        return Err(format!(
            "{} is not a regular file, so the proofs have no cache key",
            shown(&path)
        ));
    }

    let mut digest = Digest::new(Algorithm::Sha256);
    // Each value carries its length, so no two different lists of values hash alike.
    let mut feed = |value: &[u8]| {
        digest.update(&(value.len() as u64).to_be_bytes());
        digest.update(value);
    };
    feed(b"bluffproof proof key 2");
    feed(versions.bluffproof.as_bytes());
    feed(versions.lean.as_bytes());
    let openspec = serde_json::to_vec(&layout.config.openspec).map_err(|err| err.to_string())?;
    feed(&openspec);
    for (path, node) in &files {
        // From the package, so that moving the package keeps the key.
        let relative = path
            .strip_prefix(package)
            .map_or(&path[..], |rest| rest.strip_prefix(b"/").unwrap_or(rest));
        let content = repository.read(path, node)?;
        if path.ends_with(b".lean")
            && content
                .windows(INCLUDE.len())
                .any(|window| window == INCLUDE)
        {
            return Err(format!(
                "{} uses include_str, and the file it reads may be outside the proof inputs, so the proofs have no cache key",
                shown(path)
            ));
        }
        feed(relative);
        feed(&content);
    }
    Ok(format!("sha256:{}", digest.hex()))
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::Path;

    use super::*;

    const VERSIONS: ProofVersions<'static> = ProofVersions {
        lean: "4.36.0",
        bluffproof: "0.1.0",
    };

    fn write(root: &Path, path: &str, text: &str) {
        let path = root.join(path);
        fs::create_dir_all(path.parent().expect("parent")).expect("create parent");
        fs::write(path, text).expect("write file");
    }

    fn project() -> (tempfile::TempDir, Repository) {
        let dir = tempfile::tempdir().expect("temp dir");
        for (path, text) in [
            (".git/HEAD", ""),
            (
                "p/formal/lakefile.toml",
                "[[require]]\nname = \"d\"\npath = \"../dep\"\n",
            ),
            ("p/formal/lake-manifest.json", "{}"),
            ("p/formal/lean-toolchain", "leanprover/lean4:v4.36.0\n"),
            ("p/formal/Specs/A.lean", "def a := 1\n"),
            ("p/dep/lakefile.toml", "name = \"d\"\n"),
            ("p/dep/D.lean", "def d := 1\n"),
            ("p/specs/a.feature.md", "# Feature: A\n"),
            ("p/openspec/specs/a/spec.md", "# A\n"),
            ("p/.bluffproof.toml", "[openspec]\ncapabilities = \"all\"\n"),
        ] {
            write(dir.path(), path, text);
        }
        let (repository, _) = Repository::find(dir.path()).expect("repository");
        (dir, repository)
    }

    fn key(repository: &Repository) -> String {
        proof_cache_key(repository, b"p", VERSIONS).expect("key")
    }

    #[test]
    fn every_proof_input_changes_the_key() {
        let (dir, repository) = project();
        let original = key(&repository);
        assert!(original.starts_with("sha256:"));
        for path in [
            "p/formal/lakefile.toml",
            "p/formal/lake-manifest.json",
            "p/formal/lean-toolchain",
            "p/formal/Specs/A.lean",
            "p/dep/lakefile.toml",
            "p/dep/D.lean",
            "p/specs/a.feature.md",
            "p/openspec/specs/a/spec.md",
        ] {
            let before = fs::read_to_string(dir.path().join(path)).expect("read");
            write(dir.path(), path, &format!("{before}\n"));
            assert_ne!(key(&repository), original, "{path}");
            write(dir.path(), path, &before);
            assert_eq!(key(&repository), original, "{path}");
        }
        for path in [
            "p/formal/New.lean",
            "p/specs/b.md",
            "p/dep/data.txt",
            "p/specs/corpus/lakefile.toml",
            "p/specs/corpus/A.lean",
            "p/specs/corpus/Bad Name.jsonl",
            "p/specs/corpus/helper/a.jsonl",
            "p/specs/corpus/x.jsonl/A.lean",
        ] {
            write(dir.path(), path, "");
            assert_ne!(key(&repository), original, "{path}");
            fs::remove_file(dir.path().join(path)).expect("remove");
            assert_eq!(key(&repository), original, "{path}");
        }
        fs::rename(
            dir.path().join("p/formal/Specs/A.lean"),
            dir.path().join("p/formal/Specs/B.lean"),
        )
        .expect("rename");
        assert_ne!(key(&repository), original, "a renamed file");
        fs::rename(
            dir.path().join("p/formal/Specs/B.lean"),
            dir.path().join("p/formal/Specs/A.lean"),
        )
        .expect("rename back");
        write(
            dir.path(),
            "p/.bluffproof.toml",
            "[openspec]\ncapabilities = [\"a\"]\n",
        );
        assert_ne!(key(&repository), original, "[openspec]");
    }

    #[test]
    fn versions_change_the_key_and_other_files_do_not() {
        let (dir, repository) = project();
        let original = key(&repository);
        for versions in [
            ProofVersions {
                lean: "4.37.0",
                ..VERSIONS
            },
            ProofVersions {
                bluffproof: "0.2.0",
                ..VERSIONS
            },
        ] {
            let other = proof_cache_key(&repository, b"p", versions).expect("key");
            assert_ne!(other, original);
        }
        write(dir.path(), "p/src/lib.rs", "");
        write(dir.path(), "p/specs/corpus/a.jsonl", "{}\n");
        write(dir.path(), "p/formal/.lake/build/A.olean", "");
        write(
            dir.path(),
            "p/.bluffproof.toml",
            "require_suites = true\n[openspec]\ncapabilities = \"all\"\n",
        );
        assert_eq!(key(&repository), original);
    }

    #[test]
    fn sources_in_a_custom_build_directory_count() {
        let (dir, repository) = project();
        write(
            dir.path(),
            "p/formal/lakefile.toml",
            "buildDir = \"Specs\"\n",
        );
        let original = key(&repository);
        write(dir.path(), "p/formal/Specs/A.olean", "built");
        assert_eq!(key(&repository), original);
        write(dir.path(), "p/formal/Specs/A.lean", "def a := 2\n");
        assert_ne!(key(&repository), original);
    }

    #[test]
    fn a_lake_package_that_other_checks_leave_out_has_no_key() {
        for (dep, expected) in [
            ("../specs/corpus/helper", "in `specs/`"),
            ("../SPECS/helper", "in `specs/`"),
            ("out/dep", "in a build directory"),
            (".lake/packages/dep", "in a build directory"),
        ] {
            let (dir, repository) = project();
            write(
                dir.path(),
                "p/formal/lakefile.toml",
                &format!("buildDir = \"out\"\n[[require]]\nname = \"d\"\npath = \"{dep}\"\n"),
            );
            let err = proof_cache_key(&repository, b"p", VERSIONS).expect_err(dep);
            assert!(err.contains(expected), "{dep}: {err}");
        }
    }

    #[test]
    fn a_source_that_reads_another_file_has_no_key() {
        let (dir, repository) = project();
        write(
            dir.path(),
            "p/formal/Specs/A.lean",
            "def a := include_str \"../../../elsewhere\"\n",
        );
        let err = proof_cache_key(&repository, b"p", VERSIONS).expect_err("include_str");
        assert!(
            err.contains("p/formal/Specs/A.lean uses include_str"),
            "{err}"
        );
    }

    #[test]
    fn a_link_among_the_inputs_has_no_key() {
        let (dir, repository) = project();
        std::os::unix::fs::symlink("/etc/hosts", dir.path().join("p/formal/Specs/L.lean"))
            .expect("link");
        let err = proof_cache_key(&repository, b"p", VERSIONS).expect_err("a link");
        assert!(err.contains("p/formal/Specs/L.lean"), "{err}");
    }
}
