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
        let original = resolve_path(root)?;
        let (sources, builds) = project_sources(&original, config_path, lakefile)?;
        let dir = TempDirGuard::new("bluffproof-fresh")?;
        let project = Self {
            copy: resolve_path(dir.path())?,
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

fn resolve_path(path: &Path) -> Result<PathBuf, String> {
    path.canonicalize()
        .map_err(|err| format!("resolving {}: {err}", path.display()))
}

fn project_sources(
    original: &Path,
    config_path: Option<&Path>,
    lakefile: &toml::Table,
) -> Result<(Vec<PathBuf>, Vec<PathBuf>), String> {
    let mut builds = build_directories(original, lakefile)?;
    let mut sources = vec![original.join("specs"), original.join(".bluffproof.toml")];
    for package in lake_policy::packages(original)? {
        builds.push(package.dir.join(".lake"));
        sources.push(package.dir);
    }
    add_config_sources(original, config_path, &mut sources)?;
    // The build directory is compared by its parts, so `./out` and `out` are one.
    let mut builds: Vec<PathBuf> = builds
        .iter()
        .map(|path| path.components().collect())
        .collect();
    builds.sort();
    builds.dedup();
    Ok((sources, builds))
}

fn add_config_sources(
    original: &Path,
    config_path: Option<&Path>,
    sources: &mut Vec<PathBuf>,
) -> Result<(), String> {
    let Some((loaded_path, config)) = Config::load(original, config_path)? else {
        return Ok(());
    };
    if let Ok(custom) = resolve_path(&loaded_path)
        && custom != original.join(".bluffproof.toml")
        && custom.starts_with(original)
    {
        sources.push(custom);
    }
    if let Some(openspec) = config.openspec {
        sources.push(original.join(openspec.root()));
    }
    Ok(())
}

fn build_directories(original: &Path, lakefile: &toml::Table) -> Result<Vec<PathBuf>, String> {
    let mut builds = vec![original.join("formal/.lake")];
    let Some(outputs) = super::lake_outputs(original, lakefile)? else {
        return Ok(builds);
    };
    let holds_sources = outputs
        .source_roots
        .iter()
        .any(|src| src.starts_with(&outputs.build_dir))
        || has_lean_source(&original.join(&outputs.build_dir))?;
    if holds_sources {
        for dir in [
            outputs.lean_lib_dir,
            outputs.native_lib_dir,
            outputs.bin_dir,
            outputs.ir_dir,
        ] {
            builds.push(original.join(dir));
        }
    } else {
        builds.push(original.join(outputs.build_dir));
    }
    Ok(builds)
}

fn has_lean_source(dir: &Path) -> Result<bool, String> {
    let entries = match fs::read_dir(dir) {
        Ok(entries) => entries,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(false),
        Err(err) => return Err(format!("reading {}: {err}", dir.display())),
    };
    for entry in entries {
        let entry = entry.map_err(|err| format!("reading {}: {err}", dir.display()))?;
        if entry_has_lean_source(&entry)? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn entry_has_lean_source(entry: &fs::DirEntry) -> Result<bool, String> {
    let path = entry.path();
    if path.extension().is_some_and(|ext| ext == "lean") {
        return Ok(true);
    }
    let kind = entry
        .file_type()
        .map_err(|err| format!("reading {}: {err}", path.display()))?;
    if kind.is_dir() {
        return has_lean_source(&path);
    }
    Ok(false)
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

    #[test]
    fn build_dir_at_package_root_or_overlapping_sources_copies_sources_and_skips_outputs() {
        for (lakefile_body, source_prefix, build_prefix) in [
            (
                "name = \"formal\"\nbuildDir = \".\"\n[[lean_lib]]\nname = \"Specs\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Main\"\n",
                "formal",
                "formal",
            ),
            (
                "name = \"formal\"\nbuildDir = \"out\"\nsrcDir = \"out\"\n[[lean_lib]]\nname = \"Specs\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Main\"\n",
                "formal/out",
                "formal/out",
            ),
            (
                "name = \"formal\"\nbuildDir = \"out\"\nsrcDir = \"out/src\"\n[[lean_lib]]\nname = \"Specs\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Main\"\n",
                "formal/out/src",
                "formal/out",
            ),
        ] {
            let root = tempfile::tempdir().expect("temp dir");
            for path in [
                "specs/a.md",
                "configs/ci.toml",
                &format!("{source_prefix}/Main.lean"),
                &format!("{source_prefix}/Specs/A.lean"),
                "formal/.lake/build/lib/lean/Specs/A.olean",
                &format!("{build_prefix}/lib/lean/Specs/A.olean"),
                &format!("{build_prefix}/lib/libformal_Specs.a"),
                &format!("{build_prefix}/bin/bluffproof-oracle"),
                &format!("{build_prefix}/ir/Main.c"),
            ] {
                write(root.path(), path);
            }
            fs::write(root.path().join("configs/ci.toml"), "version = 1\n").expect("config");
            fs::write(root.path().join("formal/lakefile.toml"), lakefile_body).expect("lakefile");
            let parsed: toml::Table = lakefile_body.parse().expect("TOML");
            let custom_cfg = root.path().join("configs/ci.toml");

            let fresh = FreshProject::copy(root.path(), Some(&custom_cfg), &parsed)
                .unwrap_or_else(|err| panic!("{lakefile_body}:\n{err}"));
            for (path, copied) in [
                ("specs/a.md", true),
                ("configs/ci.toml", true),
                ("formal/lakefile.toml", true),
                (&format!("{source_prefix}/Main.lean"), true),
                (&format!("{source_prefix}/Specs/A.lean"), true),
                ("formal/.lake", false),
                (&format!("{build_prefix}/lib"), false),
                (&format!("{build_prefix}/bin"), false),
                (&format!("{build_prefix}/ir"), false),
            ] {
                assert_eq!(
                    fresh.root().join(path).exists(),
                    copied,
                    "{path} in:\n{lakefile_body}"
                );
            }
        }
    }
}
