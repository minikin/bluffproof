//! What Lake writes outside `formal/.lake`, and the snapshots that leave it out.

use std::env;
use std::ffi::OsStr;
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};

use super::{INPUTS_CHANGED, config_text, executable_path, lake_name, push_relative};
use crate::agents::{self, LakeOutputs};

/// What Lake writes when the package `buildDir` is not under `formal/.lake`, which the
/// fingerprint already skips. Lake 4 resolves `leanLibDir`, `nativeLibDir`, `binDir` and `irDir`
/// inside `buildDir`, and rewrites the files it accounts for there on every build, so the
/// snapshots and the stamp leave those files out. Every other file stays an input. An output
/// directory that holds Lake sources is an error, because leaving it out would hide an edit to
/// those sources.
pub(super) fn lake_outputs(
    root: &Path,
    lakefile: &toml::Table,
) -> Result<Option<LakeOutputs>, String> {
    let formal_dir = root.join("formal");
    let package = toml::Value::Table(lakefile.clone());
    let raw = config_text(&package, "buildDir", ".lake/build", "the package")?;
    let mut build = formal_dir.clone();
    push_relative(&mut build, &raw, "the package `buildDir`")?;
    if build.starts_with(formal_dir.join(".lake")) {
        return Ok(None);
    }
    let [lean_lib_dir, native_lib_dir, bin_dir, ir_dir] = lake_output_dirs(&build, &package)?;
    let mut source_roots = lake_source_roots(&formal_dir, lakefile)?;
    let outputs = [&lean_lib_dir, &native_lib_dir, &bin_dir, &ir_dir];
    refuse_sources_in(outputs, &formal_dir, &source_roots, &raw)?;
    let mut files = lake_executables(lakefile, &bin_dir)?;
    files.extend(lake_native_libraries(lakefile, &native_lib_dir)?);
    let mut dirs = [build, lean_lib_dir, ir_dir, bin_dir, native_lib_dir];
    // Everything is under `formal/`, because `push_relative` refuses to leave it.
    make_relative(
        root,
        dirs.iter_mut().chain(&mut source_roots).chain(&mut files),
    )?;
    let [build_dir, lean_lib_dir, ir_dir, bin_dir, native_lib_dir] = dirs;
    Ok(Some(LakeOutputs {
        build_dir,
        lean_lib_dir,
        ir_dir,
        bin_dir,
        native_lib_dir,
        source_roots,
        files,
    }))
}

/// Fails when an output directory holds the package or some of its sources.
fn refuse_sources_in(
    outputs: [&PathBuf; 4],
    formal_dir: &Path,
    source_roots: &[PathBuf],
    build_dir: &str,
) -> Result<(), String> {
    for output in outputs {
        let around_sources = formal_dir.starts_with(output)
            || source_roots.iter().any(|dir| dir.starts_with(output));
        if around_sources || holds_lean_files(output)? {
            return Err(format!(
                "the package buildDir `{build_dir}` holds Lake sources, so verification cannot tell build outputs from source edits. Point buildDir at a directory without sources."
            ));
        }
    }
    Ok(())
}

/// Rewrites each path relative to the project `root`.
fn make_relative<'a>(
    root: &Path,
    paths: impl Iterator<Item = &'a mut PathBuf>,
) -> Result<(), String> {
    for path in paths {
        *path = path
            .strip_prefix(root)
            .map_err(|_| format!("the Lake output {} is outside the project", path.display()))?
            .to_path_buf();
    }
    Ok(())
}

/// The directories of `.olean` files, native libraries, executables and C code in `build`.
fn lake_output_dirs(build: &Path, package: &toml::Value) -> Result<[PathBuf; 4], String> {
    let output_dir = |key: &str, default: &str| {
        let raw = config_text(package, key, default, "the package")?;
        let mut dir = build.to_path_buf();
        push_relative(&mut dir, &raw, &format!("the package `{key}`")).map(|()| dir)
    };
    Ok([
        output_dir("leanLibDir", "lib/lean")?,
        output_dir("nativeLibDir", "lib")?,
        output_dir("binDir", "bin")?,
        output_dir("irDir", "ir")?,
    ])
}

/// The `srcDir` of the package, and of each target inside it, each once.
fn lake_source_roots(formal_dir: &Path, lakefile: &toml::Table) -> Result<Vec<PathBuf>, String> {
    let package = toml::Value::Table(lakefile.clone());
    let base = source_dir(formal_dir, &package, "the package")?;
    let mut roots = vec![base.clone()];
    for (_, target) in all_lake_targets(lakefile) {
        let dir = source_dir(&base, target, "a Lake target")?;
        if !roots.contains(&dir) {
            roots.push(dir);
        }
    }
    Ok(roots)
}

pub(super) fn lake_targets<'a>(
    lakefile: &'a toml::Table,
    kind: &str,
) -> impl Iterator<Item = &'a toml::Value> {
    lakefile
        .get(kind)
        .and_then(toml::Value::as_array)
        .into_iter()
        .flatten()
}

/// Every library and executable, each with its kind.
pub(super) fn all_lake_targets(
    lakefile: &toml::Table,
) -> impl Iterator<Item = (&'static str, &toml::Value)> {
    ["lean_lib", "lean_exe"]
        .into_iter()
        .flat_map(|kind| lake_targets(lakefile, kind).map(move |target| (kind, target)))
}

/// `base` with the `srcDir` of a package or target.
pub(super) fn source_dir(base: &Path, table: &toml::Value, owner: &str) -> Result<PathBuf, String> {
    let mut dir = base.to_path_buf();
    push_relative(&mut dir, &config_text(table, "srcDir", ".", owner)?, owner)?;
    Ok(dir)
}

/// Every declared executable in `bin_dir`. `lake build` in verify builds all of them, not only
/// the oracle, so each one is a build output.
fn lake_executables(lakefile: &toml::Table, bin_dir: &Path) -> Result<Vec<PathBuf>, String> {
    lake_targets(lakefile, "lean_exe")
        .map(|exe| {
            let mut path = executable_path(exe, bin_dir, "a Lake executable `exeName`")?;
            path.as_mut_os_string().push(env::consts::EXE_SUFFIX);
            Ok(path)
        })
        .collect()
}

/// The static and shared library of each declared library in `native_lib_dir`, named the way
/// `Lake/Config/LeanLib.lean` names them. A package name Lake cannot parse accounts for none, so
/// those files stay inputs. `lake_policy` refuses `precompileModules`, so no module has a shared
/// library of its own.
fn lake_native_libraries(
    lakefile: &toml::Table,
    native_lib_dir: &Path,
) -> Result<Vec<PathBuf>, String> {
    let package = toml::Value::Table(lakefile.clone());
    let raw_package = config_text(&package, "name", "", "the package")?;
    let Some(package_id) = lake_name(&raw_package).map(|parts| parts.join(".")) else {
        return Ok(Vec::new());
    };
    let prefix = format!("{}_", mangle_text(&package_id));
    let shared = env::consts::DLL_EXTENSION;
    let lib_prefixes: &[&str] = if cfg!(windows) {
        &["", "lib"]
    } else {
        &["lib"]
    };
    let mut files = Vec::new();
    for lib in lake_targets(lakefile, "lean_lib") {
        let raw = config_text(lib, "name", "", "a Lake library")?;
        let configured = config_text(lib, "libName", "", "a Lake library")?;
        let name = if configured.is_empty() {
            let Some(parts) = lake_name(&raw) else {
                continue;
            };
            mangle_name(&parts, &prefix)
        } else {
            configured
        };
        for lib_prefix in lib_prefixes {
            for file in [
                format!("{lib_prefix}{name}.a"),
                format!("{lib_prefix}{name}.a.export"),
                format!("{lib_prefix}{name}.{shared}"),
            ] {
                let mut path = native_lib_dir.to_path_buf();
                push_relative(&mut path, &file, "a Lake library `libName`")?;
                files.push(path);
            }
        }
    }
    Ok(files)
}

/// A Lake library's `roots` and `globs`, which decide the modules it holds: those
/// `LeanLibConfig.isBuildableModule` accepts, the predicate `LeanLib.findModule?` uses in Lake
/// v4.36.
pub(super) struct LibraryModules {
    roots: Vec<Vec<String>>,
    globs: Vec<(Vec<String>, ModuleGlob)>,
}

/// A library or executable of a Lake package.
pub(super) struct TargetModules {
    pub(super) library: bool,
    /// The directory its sources are in.
    pub(super) dir: PathBuf,
    pub(super) modules: LibraryModules,
}

impl TargetModules {
    /// The source of `module` when this target holds the module and the file exists.
    pub(super) fn source(&self, module: &[String]) -> Option<PathBuf> {
        let mut source = self.dir.join(module.iter().collect::<PathBuf>());
        source.as_mut_os_string().push(".lean");
        (self.modules.holds(module) && source.is_file()).then_some(source)
    }
}

#[derive(Clone, Copy)]
enum ModuleGlob {
    One,
    Submodules,
    AndSubmodules,
}

impl LibraryModules {
    /// The configuration of `lib`, named `raw`, or `None` when a root or glob is not a name Lake
    /// would parse.
    pub(super) fn of(lib: &toml::Value, raw: &str) -> Option<Self> {
        let names = |key: &str, default: Vec<String>| match lib.get(key) {
            None => Some(default),
            Some(toml::Value::Array(items)) => items
                .iter()
                .map(|item| item.as_str().map(str::to_owned))
                .collect(),
            Some(_) => None,
        };
        let roots = names("roots", vec![raw.to_owned()])?;
        let globs = names("globs", roots.clone())?;
        Some(Self {
            roots: roots
                .iter()
                .map(|root| lake_name(root))
                .collect::<Option<_>>()?,
            globs: globs
                .iter()
                .map(|glob| {
                    let (name, kind) = if let Some(name) = glob.strip_suffix(".+") {
                        (name, ModuleGlob::Submodules)
                    } else if let Some(name) = glob.strip_suffix(".*") {
                        (name, ModuleGlob::AndSubmodules)
                    } else {
                        (glob.as_str(), ModuleGlob::One)
                    };
                    Some((lake_name(name)?, kind))
                })
                .collect::<Option<_>>()?,
        })
    }

    /// The module of an executable. Lake looks for imports only in libraries, so an executable
    /// holds nothing below its root.
    pub(super) fn of_executable(root: &str) -> Option<Self> {
        Some(Self {
            roots: Vec::new(),
            globs: vec![(lake_name(root)?, ModuleGlob::One)],
        })
    }

    fn holds(&self, module: &[String]) -> bool {
        let matched = |module: &[String]| {
            self.globs.iter().any(|(name, kind)| match kind {
                ModuleGlob::One => module == name.as_slice(),
                ModuleGlob::Submodules => module.len() > name.len() && module.starts_with(name),
                ModuleGlob::AndSubmodules => module.starts_with(name),
            })
        };
        matched(module)
            || self
                .roots
                .iter()
                .any(|root| module.starts_with(root) && matched(root))
    }

    /// The modules with a source under `src_dir` that the library holds.
    pub(super) fn under(&self, src_dir: &Path) -> Result<Vec<Vec<String>>, String> {
        let sources = files_under(src_dir, |dir| dir.file_name() != Some(OsStr::new(".lake")))?;
        let modules = sources.iter().filter_map(|source| {
            let relative = source.strip_prefix(src_dir).ok()?.with_extension("");
            let parts: Vec<String> = relative
                .components()
                .map(|part| part.as_os_str().to_str().map(str::to_owned))
                .collect::<Option<_>>()?;
            (source.extension() == Some(OsStr::new("lean")) && self.holds(&parts)).then_some(parts)
        });
        Ok(modules.collect())
    }
}

/// `String.Internal.mangle` in Lean 4 `Lean/Compiler/NameMangling.lean`.
fn mangle_text(text: &str) -> String {
    use std::fmt::Write as _;
    let mut mangled = String::new();
    for ch in text.chars() {
        let code = u32::from(ch);
        if ch.is_ascii_alphanumeric() {
            mangled.push(ch);
        } else if ch == '_' {
            mangled.push_str("__");
        } else if code < 0x100 {
            let _ = write!(mangled, "_x{code:02x}");
        } else if code < 0x1_0000 {
            let _ = write!(mangled, "_u{code:04x}");
        } else {
            let _ = write!(mangled, "_U{code:08x}");
        }
    }
    mangled
}

/// `checkDisambiguation` in `NameMangling.lean`: whether a mangled component could be read as
/// the escape that ends the component before it.
fn mangled_needs_disambiguation(mangled: &str) -> bool {
    let rest = mangled.trim_start_matches('_').as_bytes();
    let hex = |digits: usize| {
        rest.len() > digits
            && rest[1..=digits]
                .iter()
                .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(byte))
    };
    match rest.first() {
        None => true,
        Some(b'x') => hex(2),
        Some(b'u') => hex(4),
        Some(b'U') => hex(8),
        Some(byte) => byte.is_ascii_digit(),
    }
}

/// `Name.mangle` in `NameMangling.lean` for a name of string components.
fn mangle_name(parts: &[String], prefix: &str) -> String {
    let mut mangled = prefix.to_owned();
    for (index, part) in parts.iter().enumerate() {
        let text = mangle_text(part);
        let ambiguous = mangled_needs_disambiguation(&text);
        match index.checked_sub(1).map(|previous| &parts[previous]) {
            None if ambiguous => mangled.push_str("00"),
            None => {}
            Some(previous) if ambiguous || previous.ends_with('_') => mangled.push_str("_00"),
            Some(_) => mangled.push('_'),
        }
        mangled.push_str(&text);
    }
    mangled
}

/// Every file under `dir`, without following symlinks, in the directories that `enter` accepts.
/// A directory that does not exist holds none, and one that cannot be read is an error.
pub(super) fn files_under(
    dir: &Path,
    enter: impl Fn(&Path) -> bool,
) -> Result<Vec<PathBuf>, String> {
    let mut files = Vec::new();
    let mut pending = vec![dir.to_path_buf()];
    while let Some(current) = pending.pop() {
        let failed = |err: std::io::Error| format!("cannot read {}: {err}", current.display());
        let entries = match fs::read_dir(&current) {
            Err(err) if err.kind() == ErrorKind::NotFound => continue,
            entries => entries.map_err(failed)?,
        };
        for entry in entries {
            let entry = entry.map_err(failed)?;
            let path = entry.path();
            if !entry.file_type().map_err(failed)?.is_dir() {
                files.push(path);
            } else if enter(&path) {
                pending.push(path);
            }
        }
    }
    Ok(files)
}

fn holds_lean_files(dir: &Path) -> Result<bool, String> {
    let files = files_under(dir, |_| true)?;
    Ok(files
        .iter()
        .any(|file| file.extension() == Some(OsStr::new("lean"))))
}

pub(super) fn snapshot_excluding_lake_outputs(
    root: &Path,
    config_path: Option<&Path>,
    outputs: &[PathBuf],
    lake_outputs: Option<&LakeOutputs>,
) -> Result<agents::InputSnapshot, String> {
    agents::snapshot_with(root, config_path, outputs, lake_outputs)
}

/// Fails with `INPUTS_CHANGED` and the changed inputs when `snapshot` no longer matches
/// `expected`. A file in the Lake `buildDir` gets a note, because there it is usually one Lake
/// wrote that verification does not know about, such as a Windows `.pdb`.
pub(super) fn require_snapshot(
    expected: &agents::InputSnapshot,
    snapshot: &impl Fn() -> Result<agents::InputSnapshot, String>,
    lake_outputs: Option<&LakeOutputs>,
) -> Result<(), String> {
    const SHOWN: usize = 5;
    let current = snapshot()?;
    if current.fingerprint == expected.fingerprint {
        return Ok(());
    }
    let changes = expected.changes(&current);
    if changes.is_empty() {
        return Err(INPUTS_CHANGED.into());
    }
    let mut named = changes
        .iter()
        .take(SHOWN)
        .map(|path| match lake_outputs {
            Some(outputs) if path.starts_with(&outputs.build_dir) => format!(
                "`{}` (in the Lake buildDir `{}`, but not a file verification knows Lake writes)",
                path.display(),
                outputs.build_dir.display()
            ),
            _ => format!("`{}`", path.display()),
        })
        .collect::<Vec<_>>();
    if changes.len() > SHOWN {
        named.push(format!("and {} more", changes.len() - SHOWN));
    }
    Err(format!("{INPUTS_CHANGED} Changed: {}.", named.join(", ")))
}

#[cfg(test)]
mod tests {
    use super::super::layout_tests::{lake_table, write};
    use super::super::*;
    use super::*;

    #[test]
    fn lake_outputs_follow_the_package_layout() {
        let project = tempfile::tempdir().expect("build dir project");
        let root = project.path();
        let lakefile = lake_table(
            "name = \"f\"\nbuildDir = \"out\"\n[[lean_lib]]\nname = \"Specs\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Main\"\n[[lean_exe]]\nname = \"«+Worker»\"\nroot = \"Main\"\n",
        );
        let outputs = lake_outputs(root, &lakefile)
            .expect("output directories")
            .expect("a custom buildDir");
        let exe =
            |name: &str| PathBuf::from(format!("formal/out/bin/{name}{}", env::consts::EXE_SUFFIX));
        let shared = env::consts::DLL_EXTENSION;
        let mut files = vec![exe("bluffproof-oracle"), exe("+Worker")];
        let prefixes: &[&str] = if cfg!(windows) {
            &["", "lib"]
        } else {
            &["lib"]
        };
        for prefix in prefixes {
            for name in [
                format!("{prefix}f_Specs.a"),
                format!("{prefix}f_Specs.a.export"),
                format!("{prefix}f_Specs.{shared}"),
            ] {
                files.push(PathBuf::from("formal/out/lib").join(name));
            }
        }
        assert_eq!(
            outputs,
            LakeOutputs {
                build_dir: PathBuf::from("formal/out"),
                lean_lib_dir: PathBuf::from("formal/out/lib/lean"),
                ir_dir: PathBuf::from("formal/out/ir"),
                bin_dir: PathBuf::from("formal/out/bin"),
                native_lib_dir: PathBuf::from("formal/out/lib"),
                source_roots: vec![PathBuf::from("formal")],
                files,
            }
        );
        for default in [
            "name = \"f\"\n",
            "name = \"f\"\nbuildDir = \".lake/build\"\n",
        ] {
            assert_eq!(lake_outputs(root, &lake_table(default)), Ok(None));
        }
        let relocated = lake_outputs(
            root,
            &lake_table(
                "name = \"f\"\nbuildDir = \"out\"\nbinDir = \"exe\"\nirDir = \"c\"\nsrcDir = \"src\"\n[[lean_lib]]\nname = \"Specs\"\nsrcDir = \"models\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Main\"\nexeName = \"./oracle\"\n",
            ),
        )
        .expect("relocated outputs")
        .expect("a custom buildDir");
        assert_eq!(relocated.ir_dir, PathBuf::from("formal/out/c"));
        assert_eq!(
            relocated.source_roots,
            [
                PathBuf::from("formal/src"),
                PathBuf::from("formal/src/models")
            ]
        );
        let renamed = PathBuf::from(format!("formal/out/exe/oracle{}", env::consts::EXE_SUFFIX));
        assert!(relocated.files.contains(&renamed), "{:?}", relocated.files);
    }

    #[test]
    fn a_library_holds_the_modules_of_its_roots_and_globs() {
        let project = tempfile::tempdir().expect("library project");
        let src = project.path();
        for module in [
            "Specs",
            "Specs/Alpha",
            "Worker",
            "Tools/Gen",
            "D",
            "D/Sub",
            "E",
            "E/Sub",
            "F",
            "F/Sub",
            "B/C/Deep",
            "B/Other",
            ".lake/build/Specs/Old",
            "tools/Tools/Gen",
        ] {
            write(&src.join(format!("{module}.lean")), "");
        }
        write(&src.join("Specs/Alpha.md"), "");
        let held = |config: &str, dir: &Path| {
            let lib = toml::Value::Table(lake_table(config));
            let modules = LibraryModules::of(&lib, "Specs").expect("module names");
            let modules = modules.under(dir).expect("readable sources");
            let names: BTreeSet<String> = modules.iter().map(|parts| parts.join(".")).collect();
            names.into_iter().collect::<Vec<_>>()
        };
        assert_eq!(held("", src), ["Specs", "Specs.Alpha"]);
        assert_eq!(
            held(
                "roots = [\"A\", \"B.C\"]\nglobs = [\"D.+\", \"E.*\", \"F\"]",
                src
            ),
            ["D.Sub", "E", "E.Sub", "F"],
            "a root counts only when a glob matches it, as in `isBuildableModule`"
        );
        assert_eq!(
            held("globs = [\"Tools.*\"]", &src.join("tools")),
            ["Tools.Gen"],
            "only modules under the library's own srcDir"
        );
        let unreadable = toml::Value::Table(lake_table("globs = 3"));
        assert!(LibraryModules::of(&unreadable, "Specs").is_none());
    }

    #[test]
    #[cfg(unix)]
    fn a_directory_that_cannot_be_read_is_not_an_empty_one() {
        let project = tempfile::tempdir().expect("project");
        let dir = project.path();
        write(&dir.join("sub/A.lean"), "");
        assert_eq!(files_under(&dir.join("missing"), |_| true), Ok(Vec::new()));
        let err = files_under(&dir.join("sub/A.lean"), |_| true).expect_err("a file");
        assert!(err.contains("cannot read"), "{err}");
        assert_eq!(files_under(dir, |_| false), Ok(Vec::new()));

        let sub = dir.join("sub");
        fs::set_permissions(&sub, fs::Permissions::from_mode(0o000)).expect("chmod");
        // Root reads every directory.
        if fs::read_dir(&sub).is_err() {
            files_under(dir, |_| true).expect_err("an unreadable directory");
            holds_lean_files(dir).expect_err("an unreadable directory");
        }
        fs::set_permissions(&sub, fs::Permissions::from_mode(0o700)).expect("chmod");
        assert_eq!(holds_lean_files(dir), Ok(true));
    }

    #[test]
    fn every_accepted_layout_survives_the_stamp() {
        let project = tempfile::tempdir().expect("build dir project");
        let root = project.path();
        write(&root.join("formal/src/Specs/Alpha.lean"), "");
        let targets = "[[lean_lib]]\nname = \"Specs\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Main\"\n";
        for layout in [
            "buildDir = \"out\"",
            "buildDir = \".\"",
            "buildDir = \"target\"\nsrcDir = \"src\"",
            "buildDir = \"out\"\nsrcDir = \"out\"",
            "buildDir = \"out\"\nsrcDir = \"out/src\"",
            "buildDir = \"out\"\nbinDir = \"exe/bin\"\nleanLibDir = \"lean\"\nnativeLibDir = \"native\"\nirDir = \"c\"",
        ] {
            for extra in ["", "exeName = \"sub/oracle\"\n"] {
                let config = format!("name = \"f\"\n{layout}\n{targets}{extra}");
                let outputs = lake_outputs(root, &lake_table(&config))
                    .expect("an accepted layout")
                    .expect("a custom buildDir");
                assert_eq!(
                    agents::stamp_round_trip(root, &outputs).as_ref(),
                    Some(&outputs),
                    "{config}"
                );
            }
        }
    }

    #[test]
    fn inputs_changed_during_verification_are_named() {
        let project = tempfile::tempdir().expect("build dir project");
        let root = project.path();
        let formal = root.join("formal");
        write(&formal.join("Main.lean"), "");
        write(&formal.join("out/bin/bluffproof-oracle.pdb"), "[1]");
        let lakefile = lake_table(
            "name = \"f\"\nbuildDir = \"out\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Main\"\n",
        );
        let outputs = lake_outputs(root, &lakefile)
            .expect("output directories")
            .expect("a custom buildDir");
        let snapshot = || snapshot_excluding_lake_outputs(root, None, &[], Some(&outputs));
        let before = snapshot().expect("snapshot");
        require_snapshot(&before, &snapshot, Some(&outputs)).expect("unchanged inputs");
        write(&formal.join("out/bin/bluffproof-oracle.pdb"), "[2]");
        write(&root.join("model.rs"), "changed");
        let err = require_snapshot(&before, &snapshot, Some(&outputs)).expect_err("changed");
        assert_eq!(
            err,
            "verification inputs changed during verification. Run `bluffproof verify` again. Changed: `formal/out/bin/bluffproof-oracle.pdb` (in the Lake buildDir `formal/out`, but not a file verification knows Lake writes), `model.rs`."
        );
    }

    #[test]
    fn a_custom_build_dir_snapshot_leaves_out_only_what_lake_accounts_for() {
        let project = tempfile::tempdir().expect("build dir project");
        let root = project.path();
        let formal = root.join("formal");
        write(&formal.join("Main.lean"), "");
        write(&formal.join("out/lib/lean/Main.olean"), "built");
        write(&formal.join("out/cases.json"), "[1]");
        let lakefile = lake_table(
            "name = \"f\"\nbuildDir = \"out\"\n[[lean_lib]]\nname = \"Specs\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Main\"\n",
        );
        let outputs = lake_outputs(root, &lakefile)
            .expect("output directories")
            .expect("a custom buildDir");
        let snapshot =
            || snapshot_excluding_lake_outputs(root, None, &[], Some(&outputs)).expect("snapshot");
        write(&formal.join("out/lib/cases.json"), "[1]");
        let before = snapshot();
        write(
            &formal.join("out/bin/bluffproof-oracle"),
            "\u{7f}ELF binary",
        );
        write(&formal.join("out/ir/Main.c"), "code");
        write(&formal.join("out/ir/Main.c.o.export.trace"), "{}");
        write(&formal.join("out/lib/lean/Main.olean"), "rebuilt");
        write(&formal.join("out/lib/libf_Specs.a"), "archive");
        assert_eq!(snapshot(), before);
        write(&formal.join("out/cases.json"), "[2]");
        assert_ne!(snapshot(), before, "a data file under buildDir is an input");
        for data in [
            "out/lib/cases.json",
            "out/lib/cases.olean",
            "out/lib/lean/Cases.olean",
            "out/lib/lean/cases.json.trace",
            "out/bin/table",
        ] {
            write(&formal.join(data), "\u{7f}ELF [1]");
            let before = snapshot();
            write(&formal.join(data), "\u{7f}ELF [2]");
            assert_ne!(snapshot(), before, "{data} is an input");
        }

        for layout in ["buildDir = \".\"", "srcDir = \"out\"\nbuildDir = \"out\""] {
            let table = lake_table(&format!("name = \"f\"\n{layout}\n"));
            assert!(lake_outputs(root, &table).is_ok(), "{layout}");
        }
        for overlapping in [
            "srcDir = \"out/bin\"\nbuildDir = \"out\"",
            "buildDir = \"src\"\nsrcDir = \"src/lib\"",
            "buildDir = \"out\"\nbinDir = \".\"\nsrcDir = \"out/src\"",
        ] {
            let err = lake_outputs(root, &lake_table(&format!("name = \"f\"\n{overlapping}\n")))
                .expect_err("output directory holding sources");
            assert!(err.contains("buildDir"), "{overlapping}: {err}");
        }
        write(&formal.join("out/ir/Stray.lean"), "");
        let err = lake_outputs(root, &lakefile).expect_err("Lean source in an output");
        assert!(err.contains("holds Lake sources"), "{err}");
    }

    #[test]
    fn lake_library_names_are_mangled_like_lean() {
        // Expected values from `mkModuleInitializationStem` in Lean v4.36.0.
        let name = |parts: &[&str]| {
            mangle_name(
                &parts
                    .iter()
                    .map(|part| (*part).to_owned())
                    .collect::<Vec<_>>(),
                "formal_",
            )
        };
        assert_eq!(name(&["Specs", "Alpha"]), "formal_Specs_Alpha");
        assert_eq!(name(&["Oracle.Main"]), "formal_Oracle_x2eMain");
        assert_eq!(name(&["my_lib"]), "formal_my__lib");
        assert_eq!(name(&["A", "1b"]), "formal_A_001b");
        assert_eq!(name(&["a_", "b"]), "formal_a___00b");
        assert_eq!(name(&["x", "_x41"]), "formal_x_00__x41");
        assert_eq!(name(&["λ"]), "formal_00_u03bb");
        assert_eq!(mangle_text("my-pkg"), "my_x2dpkg");
    }
}
