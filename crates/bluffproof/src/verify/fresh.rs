//! `verify --fresh`: builds the proofs and the oracle from a copy of their sources in a new
//! temporary directory. Lake accepts build files that are already there when their trace says
//! so, and whoever can write to the project can write both.

use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};

use super::TempDirGuard;
use crate::config::Config;
use crate::lake_policy;

pub(super) struct FreshProject {
    _dir: TempDirGuard,
    /// Both directories with their links resolved, which is how Lake names them.
    copy: PathBuf,
    original: PathBuf,
}

impl FreshProject {
    /// Copies what the Lean stages read, without any build output. A link is refused, because
    /// it could lead back to one.
    pub(super) fn copy(
        root: &Path,
        config_path: Option<&Path>,
        lakefile: &toml::Table,
    ) -> Result<Self, String> {
        let resolved = |path: &Path| {
            path.canonicalize()
                .map_err(|err| format!("resolving {}: {err}", path.display()))
        };
        let original = resolved(root)?;
        let formal = original.join("formal");
        let mut builds = vec![
            formal.join(
                lakefile
                    .get("buildDir")
                    .and_then(toml::Value::as_str)
                    .unwrap_or(".lake"),
            ),
        ];
        let mut sources = vec![original.join("specs"), original.join(".bluffproof.toml")];
        for package in lake_policy::packages(&original)? {
            builds.push(package.dir.join(".lake"));
            sources.push(package.dir);
        }
        if let Some((_, config)) = Config::load(&original, config_path)?
            && let Some(openspec) = config.openspec
        {
            sources.push(original.join(openspec.root()));
        }
        // The build directory is compared by its parts, so `./out` and `out` are one.
        let builds: Vec<PathBuf> = builds
            .iter()
            .map(|path| path.components().collect())
            .collect();
        let dir = TempDirGuard::new("bluffproof-fresh")?;
        let project = Self {
            copy: resolved(dir.path())?,
            _dir: dir,
            original,
        };
        for source in sources {
            let relative = source
                .strip_prefix(&project.original)
                .map_err(|_| format!("{} is outside the project", source.display()))?;
            copy(&source, &project.copy.join(relative), &builds)?;
        }
        Ok(project)
    }

    pub(super) fn root(&self) -> &Path {
        &self.copy
    }

    /// `message` with the paths of the copy replaced by those of the project.
    pub(super) fn in_project(&self, message: &str) -> String {
        message.replace(
            &self.root().display().to_string(),
            &self.original.display().to_string(),
        )
    }
}

fn copy(from: &Path, to: &Path, builds: &[PathBuf]) -> Result<(), String> {
    let failed = |err: std::io::Error| format!("copying {} for --fresh: {err}", from.display());
    let meta = match fs::symlink_metadata(from) {
        Ok(meta) => meta,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(err) => return Err(failed(err)),
    };
    if is_build_directory(from, builds)? {
        return Ok(());
    }
    if meta.is_dir() {
        for (name, path) in entries(from, to).map_err(failed)? {
            copy(&path, &to.join(name), builds)?;
        }
        return Ok(());
    }
    if !meta.is_file() {
        return Err(format!(
            "{} is not a regular file, and --fresh copies only those. Replace a link by the file it leads to.",
            from.display()
        ));
    }
    if let Some(parent) = to.parent() {
        fs::create_dir_all(parent).map_err(failed)?;
    }
    fs::copy(from, to).map(drop).map_err(failed)
}

/// Creates the directory `to` and lists what `from` holds.
fn entries(from: &Path, to: &Path) -> std::io::Result<Vec<(OsString, PathBuf)>> {
    fs::create_dir_all(to)?;
    fs::read_dir(from)?
        .map(|entry| entry.map(|entry| (entry.file_name(), entry.path())))
        .collect()
}

/// Whether `path` is one of `builds`. On a file system that ignores case, `.LAKE` is `.lake`, and
/// on another it is a directory of its own, so another spelling is refused.
fn is_build_directory(path: &Path, builds: &[PathBuf]) -> Result<bool, String> {
    let lower = |path: &Path| path.to_string_lossy().to_lowercase();
    if builds.iter().any(|build| build == path) {
        return Ok(true);
    }
    match builds.iter().find(|build| lower(build) == lower(path)) {
        Some(build) => Err(format!(
            "{} differs from the build directory {} only in letter case, so --fresh cannot tell whether it holds build output. Delete or rename it.",
            path.display(),
            build.display()
        )),
        None => Ok(false),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn write(root: &Path, path: &str) {
        let path = root.join(path);
        fs::create_dir_all(path.parent().expect("parent")).expect("create parent");
        fs::write(path, "").expect("write file");
    }

    #[test]
    fn sources_are_copied_and_build_output_is_not() {
        let root = tempfile::tempdir().expect("temp dir");
        for path in [
            "specs/a.md",
            "formal/Specs/A.lean",
            "formal/.lake/build/lib/lean/Specs/A.olean",
            "formal/out/bin/bluffproof-oracle",
            "dep/D.lean",
            "dep/.lake/build/lib/lean/D.olean",
            "src/lib.rs",
        ] {
            write(root.path(), path);
        }
        let lakefile = "name = \"formal\"\nbuildDir = \"./out\"\n[[require]]\nname = \"d\"\npath = \"../dep\"\n";
        fs::write(root.path().join("formal/lakefile.toml"), lakefile).expect("lakefile");
        fs::write(root.path().join("dep/lakefile.toml"), "name = \"d\"\n").expect("lakefile");
        let lakefile: toml::Table = lakefile.parse().expect("TOML");

        let fresh = FreshProject::copy(root.path(), None, &lakefile).expect("copy");
        for (path, copied) in [
            ("specs/a.md", true),
            ("formal/Specs/A.lean", true),
            ("formal/lakefile.toml", true),
            ("dep/D.lean", true),
            ("formal/.lake", false),
            ("formal/out", false),
            ("dep/.lake", false),
            ("src", false),
        ] {
            assert_eq!(fresh.root().join(path).exists(), copied, "{path}");
        }
        let copy = fresh.root().to_path_buf();
        drop(fresh);
        assert!(!copy.exists());

        for (spelling, build) in [("formal/.LAKE", ".lake"), ("formal/Out", "out")] {
            let kept = root.path().join("formal").join(build);
            let moved = root.path().join("kept");
            fs::rename(&kept, &moved).expect("move the build directory");
            write(root.path(), &format!("{spelling}/A.olean"));
            let err = FreshProject::copy(root.path(), None, &lakefile)
                .err()
                .expect("another spelling of a build directory is refused");
            assert!(err.contains("only in letter case"), "{err}");
            fs::remove_dir_all(root.path().join(spelling)).expect("remove the other spelling");
            fs::rename(&moved, &kept).expect("restore the build directory");
        }

        std::os::unix::fs::symlink("/etc/hosts", root.path().join("formal/Specs/L.lean"))
            .expect("link");
        let err = FreshProject::copy(root.path(), None, &lakefile)
            .err()
            .expect("a link is refused");
        assert!(err.contains("L.lean"), "{err}");
    }
}
