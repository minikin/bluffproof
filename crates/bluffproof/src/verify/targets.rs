//! Lake target resolution, oracle target validation, and `Specs` source discovery.

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};

use super::lake_outputs::{TargetModules, all_lake_targets, lake_targets, source_dir};
use super::parity::{ParityOracle, oracle_env_override};
use crate::gherkin;
use crate::lean_audit::canonical_lean_ident_segment;

/// The Lake executable that answers oracle requests: its target name, the module file Lake
/// compiles for it (relative to the project root) and the artifact Lake writes for it.
pub(crate) struct OracleTarget {
    pub(super) name: String,
    /// The root module as Lean prints it.
    pub(super) module: String,
    pub(super) entry: PathBuf,
    pub(super) binary: PathBuf,
}

/// Names of the oracle executable, current first, then the pre-rename target.
pub(super) const ORACLE_TARGETS: [&str; 2] = ["bluffproof-oracle", "spec-oracle"];

pub(super) fn config_text(
    table: &toml::Value,
    key: &str,
    default: &str,
    owner: &str,
) -> Result<String, String> {
    match table.get(key) {
        None => Ok(default.to_owned()),
        Some(toml::Value::String(text)) => Ok(text.clone()),
        Some(_) => Err(format!(
            "cannot resolve `{key}` of {owner}: it is not a string"
        )),
    }
}

/// The components of a Lake target or module name, decoding `«...»` escapes the way Lake reads
/// names from its configuration. `lake translate-config` writes `«bluffproof-oracle»` for a
/// name that is not a plain identifier. `None` when a component is empty or an escape is open.
pub(crate) fn lake_name(raw: &str) -> Option<Vec<String>> {
    let mut parts = Vec::new();
    let mut rest = raw;
    loop {
        let (part, after) = if let Some(quoted) = rest.strip_prefix('«') {
            let end = quoted.find('»')?;
            (&quoted[..end], &quoted[end + '»'.len_utf8()..])
        } else {
            let end = rest.find('.').unwrap_or(rest.len());
            (&rest[..end], &rest[end..])
        };
        if part.is_empty() {
            return None;
        }
        parts.push(part.to_owned());
        if after.is_empty() {
            return Some(parts);
        }
        rest = after.strip_prefix('.')?;
    }
}

fn lake_name_is(raw: Option<&str>, wanted: &[&str]) -> bool {
    raw.and_then(lake_name)
        .is_some_and(|parts| parts.iter().map(String::as_str).eq(wanted.iter().copied()))
}

pub(super) fn push_relative(path: &mut PathBuf, part: &str, owner: &str) -> Result<(), String> {
    for component in Path::new(part).components() {
        match component {
            std::path::Component::Normal(name) => path.push(name),
            std::path::Component::CurDir => {}
            _ => {
                return Err(format!(
                    "cannot resolve {owner}: `{part}` leaves the Lake package directory"
                ));
            }
        }
    }
    Ok(())
}

/// Resolves the oracle executable from the effective Lake configuration the way Lake 4 does:
/// `root` defaults to the target name, `srcDir` of the target is inside the package `srcDir`,
/// and the artifact is `<buildDir>/<binDir>/<exeName>`. Any part it cannot resolve is an error,
/// because parity must not credit replies to a module it did not read.
pub(super) fn resolve_oracle_target(
    formal_dir: &Path,
    lakefile: &toml::Table,
) -> Result<OracleTarget, String> {
    let exe = declared_oracle(lakefile).ok_or(
        "the Lake configuration declares no `bluffproof-oracle` or `spec-oracle` executable",
    )?;
    let package = toml::Value::Table(lakefile.clone());
    let raw_name = config_text(exe, "name", "", "the oracle executable")?;
    let name = lake_name(&raw_name)
        .ok_or_else(|| format!("cannot resolve the oracle executable name `{raw_name}`"))?
        .join(".");
    let owner = format!("the `{name}` executable");
    let (module, entry) = oracle_entry(formal_dir, &package, exe, &raw_name, &owner)?;
    let bin_dir = oracle_bin_dir(formal_dir, &package, &owner)?;
    let binary = executable_path(exe, &bin_dir, &owner)?;
    refuse_shared_executable(lakefile, exe, &bin_dir, &binary, &name)?;
    let mut binary = binary.into_os_string();
    binary.push(env::consts::EXE_SUFFIX);
    Ok(OracleTarget {
        name,
        module,
        entry,
        binary: PathBuf::from(binary),
    })
}

fn oracle_bin_dir(
    formal_dir: &Path,
    package: &toml::Value,
    owner: &str,
) -> Result<PathBuf, String> {
    let mut bin_dir = formal_dir.to_path_buf();
    for (key, default) in [("buildDir", ".lake/build"), ("binDir", "bin")] {
        let dir = config_text(package, key, default, "the package")?;
        push_relative(&mut bin_dir, &dir, owner)?;
    }
    Ok(bin_dir)
}

/// The executable with the current name, or else the one with the name before the rename.
fn declared_oracle(lakefile: &toml::Table) -> Option<&toml::Value> {
    ORACLE_TARGETS.iter().find_map(|wanted| {
        lake_targets(lakefile, "lean_exe")
            .find(|exe| lake_name_is(exe.get("name").and_then(toml::Value::as_str), &[wanted]))
    })
}

/// The root module of the oracle as Lean prints it, and its file relative to the project root.
fn oracle_entry(
    formal_dir: &Path,
    package: &toml::Value,
    exe: &toml::Value,
    raw_name: &str,
    owner: &str,
) -> Result<(String, PathBuf), String> {
    let root = config_text(exe, "root", raw_name, owner)?;
    let base = source_dir(Path::new("formal"), package, owner)?;
    let mut entry = source_dir(&base, exe, owner)?;
    let in_a_file_name = |part: &String| part != "." && part != ".." && !part.contains(['/', '\\']);
    let parts = lake_name(&root)
        .filter(|parts| parts.iter().all(in_a_file_name))
        .ok_or_else(|| format!("cannot resolve the root module `{root}` of {owner}"))?;
    entry.extend(&parts);
    entry.as_mut_os_string().push(".lean");
    let on_disk = formal_dir.join(entry.strip_prefix("formal").unwrap_or(&entry));
    if !on_disk.is_file() {
        return Err(format!(
            "the root module `{root}` of {owner} has no source file at {}",
            entry.display()
        ));
    }
    let segments: Vec<String> = parts
        .iter()
        .map(|part| canonical_lean_ident_segment(part))
        .collect();
    Ok((segments.join("."), entry))
}

/// Where Lake writes an executable, without the suffix of the platform. The file is named by
/// `exeName`, or else by the parts of the target name with `-` between them.
pub(super) fn executable_path(
    exe: &toml::Value,
    bin_dir: &Path,
    owner: &str,
) -> Result<PathBuf, String> {
    let raw = config_text(exe, "name", "", owner)?;
    let default = lake_name(&raw).map_or_else(|| raw.clone(), |parts| parts.join("-"));
    let file = config_text(exe, "exeName", &default, owner)?;
    let mut path = bin_dir.to_path_buf();
    push_relative(&mut path, &file, owner)?;
    Ok(path)
}

/// Lake writes two executables with one `exeName` to the same path, so the artifact could be the
/// other target. The paths are compared, because `./x` and `x` name the same file. Names that
/// differ only in case name the same file on a case-insensitive file system, the default on macOS
/// and Windows, so they collide on every host.
fn refuse_shared_executable(
    lakefile: &toml::Table,
    oracle: &toml::Value,
    bin_dir: &Path,
    binary: &Path,
    name: &str,
) -> Result<(), String> {
    let folded = |path: &Path| path.to_string_lossy().to_lowercase();
    for other in lake_targets(lakefile, "lean_exe").filter(|exe| !std::ptr::eq(*exe, oracle)) {
        let path = executable_path(other, bin_dir, "a Lake executable `exeName`")?;
        if folded(&path) == folded(binary) {
            let other = config_text(other, "name", "", "a Lake executable")?;
            let other = lake_name(&other).map_or(other, |parts| parts.join("."));
            let shared = binary.strip_prefix(bin_dir).unwrap_or(binary).display();
            return Err(format!(
                "the `{name}` and `{other}` executables share the executable name `{shared}`, so parity cannot tell which one Lake wrote to `{shared}`. Give each a distinct `exeName`."
            ));
        }
    }
    Ok(())
}

/// The `Specs` directory Lake builds: inside the package `srcDir` and the `srcDir` of the library
/// whose name, roots or globs select `Specs`. Libraries that disagree are an error, because the
/// proofs audited must be the ones Lake compiles.
pub(super) fn specs_source_dir(
    formal_dir: &Path,
    lakefile: &toml::Table,
) -> Result<PathBuf, String> {
    let package = toml::Value::Table(lakefile.clone());
    let base = source_dir(formal_dir, &package, "the package")?;
    let mut dirs = BTreeSet::new();
    for lib in lake_targets(lakefile, "lean_lib") {
        if let Some(specs) = lib_specs_dir(&base, lib)? {
            dirs.insert(specs);
        }
    }
    pick_single_specs_dir(&base, dirs)
}

fn lib_specs_dir(base: &Path, lib: &toml::Value) -> Result<Option<PathBuf>, String> {
    let raw_name = lib.get("name").and_then(toml::Value::as_str);
    let name = raw_name.unwrap_or_default();
    let patterns: Vec<Vec<String>> = ["roots", "globs"]
        .into_iter()
        .filter_map(|key| lib.get(key).and_then(toml::Value::as_array))
        .flatten()
        .filter_map(toml::Value::as_str)
        .filter_map(lake_name)
        .collect();
    // `Specs.<X>` roots and `Specs.*` globs live in `<srcDir>/Specs`. A library rooted at the
    // aggregate `Specs` module only counts when that directory exists next to it.
    let names_children = patterns
        .iter()
        .any(|pat| pat.len() > 1 && pat[0] == "Specs");
    let names_aggregate = if lib.get("roots").is_some() || lib.get("globs").is_some() {
        patterns.iter().any(|pat| pat.as_slice() == ["Specs"])
    } else {
        lake_name_is(raw_name, &["Specs"])
    };
    if !(names_children || names_aggregate) {
        return Ok(None);
    }
    let owner = format!("the `{name}` library");
    let specs = source_dir(base, lib, &owner)?.join("Specs");
    Ok((names_children || specs.is_dir()).then_some(specs))
}

fn pick_single_specs_dir(base: &Path, dirs: BTreeSet<PathBuf>) -> Result<PathBuf, String> {
    let mut dirs = dirs.into_iter();
    match (dirs.next(), dirs.next()) {
        (None, _) => Ok(base.join("Specs")),
        (Some(dir), None) => Ok(dir),
        (Some(first), Some(second)) => Err(format!(
            "`Specs` is split across several Lake libraries with different source directories ({} and {}). Parity supports one `Specs` source directory.",
            first.display(),
            second.display()
        )),
    }
}

/// The oracle binary parity runs: an explicit `BLUFFPROOF_ORACLE_BIN` or `LEAN_ORACLE_BIN`, or
/// the artifact of the oracle target this run just built.
pub(super) fn parity_oracle_binary(
    oracle: &Result<OracleTarget, String>,
    bluffproof_bin: Option<&OsStr>,
    legacy_bin: Option<&OsStr>,
) -> Result<ParityOracle, String> {
    if let Some(found) = oracle_env_override(bluffproof_bin, legacy_bin) {
        return found;
    }
    let target = oracle.as_ref().map_err(Clone::clone)?;
    if !target.binary.is_file() {
        return Err(format!(
            "`lake build {}` succeeded but its artifact {} does not exist",
            target.name,
            target.binary.display()
        ));
    }
    Ok(ParityOracle {
        path: target.binary.clone(),
        override_var: None,
    })
}

pub(super) fn push_unique_target(targets: &mut Vec<String>, target: &str) {
    if !targets.iter().any(|existing| existing == target) {
        targets.push(target.to_owned());
    }
}

/// Two targets that find one module in different files make Lake pick one of them, which need not
/// be the file the source checks read.
pub(super) fn one_source_per_module(
    package_dir: &Path,
    lakefile: &toml::Table,
) -> Result<(), String> {
    let mut sources: BTreeMap<Vec<String>, PathBuf> = BTreeMap::new();
    for target in target_modules(package_dir, lakefile)? {
        record_module_sources(&mut sources, &target)?;
    }
    Ok(())
}

fn record_module_sources(
    sources: &mut BTreeMap<Vec<String>, PathBuf>,
    target: &TargetModules,
) -> Result<(), String> {
    for module in target.modules.under(&target.dir)? {
        let shown = module.join(".");
        if let Some(other) = sources.insert(module, target.dir.clone())
            && other != target.dir
        {
            return Err(format!(
                "module `{shown}` has a source file in both {} and {}. Rename one.",
                other.display(),
                target.dir.display()
            ));
        }
    }
    Ok(())
}

/// The modules of each target of a package, and where their sources are.
pub(super) fn target_modules(
    package_dir: &Path,
    lakefile: &toml::Table,
) -> Result<Vec<TargetModules>, String> {
    let package = toml::Value::Table(lakefile.clone());
    let base = source_dir(package_dir, &package, "the package")?;
    let modules = |(kind, target)| {
        let raw = config_text(target, "name", "", "a Lake target")?;
        let owner = format!("the `{raw}` target");
        let dir = source_dir(&base, target, &owner)?;
        let modules = if kind == "lean_lib" {
            super::lake_outputs::LibraryModules::of(target, &raw)
        } else {
            super::lake_outputs::LibraryModules::of_executable(&config_text(
                target, "root", &raw, &owner,
            )?)
        };
        let modules = modules.ok_or_else(|| format!("cannot resolve the modules of {owner}"))?;
        Ok(TargetModules {
            library: kind == "lean_lib",
            dir,
            modules,
        })
    };
    all_lake_targets(lakefile).map(modules).collect()
}

/// Every target the run builds: the package defaults and each declared library and executable,
/// so a broken non-default target or a stale oracle artifact cannot pass.
pub(super) fn lake_build_targets(lakefile: &toml::Table) -> Vec<String> {
    let mut targets = vec![String::from("@")];
    for (_, target) in all_lake_targets(lakefile) {
        if let Some(name) = target.get("name").and_then(toml::Value::as_str) {
            push_unique_target(&mut targets, &lake_target_arg(name));
        }
    }
    targets
}

/// A target name as `lake build` must receive it. On the command line `+Name` selects the module
/// `Name`, `@` a package and `/` or `:` split a target spec, so such a component is passed as a
/// `«...»` escape, which Lake resolves to the declared target.
fn lake_target_arg(raw: &str) -> String {
    let Some(parts) = lake_name(raw) else {
        return raw.to_owned();
    };
    parts
        .iter()
        .map(|part| {
            let plain = !part.starts_with(['+', '@'])
                && part
                    .chars()
                    .all(|ch| ch.is_alphanumeric() || matches!(ch, '_' | '-' | '\'' | '!' | '?'));
            if plain {
                part.clone()
            } else {
                format!("«{part}»")
            }
        })
        .collect::<Vec<_>>()
        .join(".")
}

/// The `Specs` directory the entrypoint preflight reads. A Lake configuration or `srcDir` error is
/// reported after discovery, so the preflight then reads the default `formal/Specs`.
pub(super) fn preflight_specs_dir(formal_dir: &Path, lakefile: Option<&toml::Table>) -> PathBuf {
    lakefile
        .and_then(|lakefile| specs_source_dir(formal_dir, lakefile).ok())
        .unwrap_or_else(|| formal_dir.join("Specs"))
}

/// Why compiled features cannot pass in this layout: `bluffproof compile` writes them to
/// `formal/Main.lean` and `formal/Specs` with its own `lakefile.toml`, so a `srcDir` that moves
/// the oracle or `Specs` leaves the generated files where Lake does not build them.
pub(super) fn relocated_feature_layout(
    repo_root: &Path,
    lakefile: &toml::Table,
    oracle: &Result<OracleTarget, String>,
) -> Option<String> {
    let has_features = fs::read_dir(repo_root.join("specs"))
        .into_iter()
        .flatten()
        .flatten()
        .any(|entry| gherkin::feature_stem(&entry.path()).is_some())
        || matches!(gherkin::openspec::configured(repo_root), Ok(Some(_)));
    if !has_features {
        return None;
    }
    let formal_dir = repo_root.join("formal");
    let entry = oracle.as_ref().ok().map(|target| target.entry.clone());
    let specs = specs_source_dir(&formal_dir, lakefile).ok();
    let relocated = entry
        .as_deref()
        .is_some_and(|e| e != Path::new("formal/Main.lean"))
        || specs
            .as_deref()
            .is_some_and(|s| s != formal_dir.join("Specs"));
    relocated.then(|| {
        "Compiled features need the generated layout: `bluffproof compile` writes formal/Main.lean and formal/Specs, but this Lake configuration sets `srcDir` so Lake builds the oracle or Specs from another directory. Relocated sources are supported only for hand-written specs.".to_owned()
    })
}
