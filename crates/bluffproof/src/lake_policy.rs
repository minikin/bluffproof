//! Which Lake and toolchain configurations `verify` accepts. A Lake setting can replace proven
//! code at link time, switch the kernel check off, or run a program during the build, so every
//! setting is on an allowlist and the rest fail with the setting's name.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Component, Path, PathBuf};

use serde_json::Value as Json;

use crate::agents;
use crate::verify::lake_name;

const PACKAGE_KEYS: &[&str] = &[
    "name",
    "version",
    "versionTags",
    "description",
    "keywords",
    "homepage",
    "license",
    "licenseFiles",
    "readmeFile",
    "reservoir",
    "defaultTargets",
    "srcDir",
    "buildDir",
    "leanLibDir",
    "nativeLibDir",
    "binDir",
    "irDir",
    "testDriver",
    "testDriverArgs",
    "lintDriver",
    "lintDriverArgs",
    "fixedToolchain",
    "leanOptions",
    "lean_lib",
    "lean_exe",
    "require",
];
const LIB_KEYS: &[&str] = &["name", "srcDir", "roots", "globs", "libName", "leanOptions"];
const EXE_KEYS: &[&str] = &[
    "name",
    "srcDir",
    "root",
    "exeName",
    "supportInterpreter",
    "leanOptions",
];

/// Options that change elaboration effort, notation or lint output, but not what the kernel
/// checks or the compiler emits.
const SAFE_OPTIONS: &[&str] = &[
    "autoImplicit",
    "relaxedAutoImplicit",
    "maxHeartbeats",
    "maxRecDepth",
    "maxSynthPendingDepth",
    "synthInstance.maxHeartbeats",
    "synthInstance.maxSize",
];
const SAFE_OPTION_PREFIXES: &[&str] = &["pp.", "linter."];

/// Module roots the Lean toolchain ships.
const TOOLCHAIN_ROOTS: &[&str] = &[
    "Init",
    "Std",
    "Lean",
    "Lake",
    "LakeMain",
    "Leanc",
    "LeanChecker",
    "LeanIR",
];

const CONVERT: &str = "Lake runs lakefile.lean as a program, so `verify` cannot check what it configures. Convert it with `cd formal && lake translate-config toml` and delete lakefile.lean.";

/// A Lake package that takes part in the build.
#[derive(Debug, Clone, PartialEq)]
pub(crate) struct LakePackage {
    /// The canonical package directory.
    pub(crate) dir: PathBuf,
    /// Where Lake writes the package's `.olean` files.
    pub(crate) lib_dir: PathBuf,
    /// Where Lake writes the package's C code and object files.
    pub(crate) ir_dir: PathBuf,
    /// Its `lakefile.toml`.
    pub(crate) config: toml::Table,
}

/// Reads `formal/lakefile.toml` and checks it, the Lake manifest and every dependency's
/// configuration.
pub(crate) fn load(root: &Path) -> Result<toml::Table, String> {
    let formal = root.join("formal");
    let lakefile = read_lakefile(&formal, "formal")?;
    check_lakefile(&lakefile, "formal/lakefile.toml")?;
    let packages = resolve_packages(root, &lakefile)?;
    check_manifest(&formal, &packages[1..])?;
    Ok(lakefile)
}

/// The root package and its dependencies, each package once.
pub(crate) fn packages(root: &Path) -> Result<Vec<LakePackage>, String> {
    let lakefile = read_lakefile(&root.join("formal"), "formal")?;
    resolve_packages(root, &lakefile)
}

fn read_lakefile(dir: &Path, label: &str) -> Result<toml::Table, String> {
    let context = format!("cannot read the effective Lake configuration in {label}/");
    // `symlink_metadata` also finds a dangling link, which Lake would try to read.
    if fs::symlink_metadata(dir.join("lakefile.lean")).is_ok() {
        return Err(format!("{label}/lakefile.lean is not supported. {CONVERT}"));
    }
    let source = fs::read_to_string(dir.join("lakefile.toml"))
        .map_err(|err| format!("{context}: reading {label}/lakefile.toml: {err}"))?;
    source
        .parse::<toml::Table>()
        .map_err(|err| format!("{context}: invalid {label}/lakefile.toml: {err}"))
}

fn resolve_packages(root: &Path, lakefile: &toml::Table) -> Result<Vec<LakePackage>, String> {
    let canonical = |path: &Path, owner: &str| {
        path.canonicalize()
            .map_err(|err| format!("{owner}: cannot resolve {}: {err}", path.display()))
    };
    let root = canonical(root, "the project root")?;
    let formal = root.join("formal");
    let mut packages = vec![LakePackage {
        lib_dir: output_dir(&formal, lakefile, "leanLibDir", "lib/lean"),
        ir_dir: output_dir(&formal, lakefile, "irDir", "ir"),
        dir: formal,
        config: lakefile.clone(),
    }];
    let mut configs = vec![(String::from("formal/lakefile.toml"), lakefile.clone())];
    let mut next = 0;
    while let Some((label, config)) = configs.get(next).cloned() {
        for require in tables(&config, "require") {
            let name = text(require, "name").unwrap_or_default();
            let owner = format!("{label}: dependency `{name}`");
            let path = text(require, "path").ok_or_else(|| unsupported_dependency(&owner))?;
            let dir = canonical(&packages[next].dir.join(path), &owner)?;
            let relative = check_place(&root, lakefile, &dir, &owner)?;
            if packages.iter().any(|package| package.dir == dir) {
                continue;
            }
            let shown = relative.display().to_string();
            let (config_label, config) = read_dependency(&dir, &shown)?;
            packages.push(LakePackage {
                lib_dir: output_dir(&dir, &config, "leanLibDir", "lib/lean"),
                ir_dir: output_dir(&dir, &config, "irDir", "ir"),
                dir,
                config: config.clone(),
            });
            configs.push((config_label, config));
        }
        next += 1;
    }
    Ok(packages)
}

/// Where `dir` is in the project, which must be a place where a dependency may live.
fn check_place<'d>(
    root: &Path,
    lakefile: &toml::Table,
    dir: &'d Path,
    owner: &str,
) -> Result<&'d Path, String> {
    let relative = dir.strip_prefix(root).map_err(|_| {
        format!("{owner} is outside the project at {}. Verification reads only files in the project: copy the package into it.", dir.display())
    })?;
    if relative.as_os_str().is_empty() || agents::ignored_path(relative) {
        return Err(format!(
            "{owner} is in `{}`, which the verification stamp does not cover. Move the package to another directory.",
            relative.display()
        ));
    }
    // `specs/corpus` holds data that changes without a new proof.
    if relative
        .components()
        .next()
        .is_some_and(|first| first.as_os_str().eq_ignore_ascii_case("specs"))
    {
        return Err(format!(
            "{owner} is in `{}`. The `specs/` directory holds specs and their saved inputs, not Lake packages. Move the package to another directory.",
            relative.display()
        ));
    }
    let build = lakefile.get("buildDir").and_then(toml::Value::as_str);
    if build.is_some_and(|build| dir.starts_with(root.join("formal").join(build))) {
        return Err(format!(
            "{owner} is in the Lake build directory `{}`. Move the package to another directory.",
            relative.display()
        ));
    }
    Ok(relative)
}

/// The Lake file of a dependency in `shown`, checked, and its name for messages.
fn read_dependency(dir: &Path, shown: &str) -> Result<(String, toml::Table), String> {
    let config = read_lakefile(dir, shown)?;
    let label = format!("{shown}/lakefile.toml");
    check_lakefile(&config, &label)?;
    if let Some(key) = ["buildDir", "leanLibDir"]
        .into_iter()
        .find(|key| config.contains_key(*key))
    {
        return Err(format!(
            "{label}: `{key}` is supported only in formal/lakefile.toml. Remove it."
        ));
    }
    Ok((label, config))
}

fn output_dir(dir: &Path, lakefile: &toml::Table, key: &str, default: &str) -> PathBuf {
    let setting = |key: &str, default: &str| {
        lakefile
            .get(key)
            .and_then(toml::Value::as_str)
            .unwrap_or(default)
            .to_owned()
    };
    dir.join(setting("buildDir", ".lake/build"))
        .join(setting(key, default))
}

fn unsupported_dependency(owner: &str) -> String {
    format!(
        "{owner} is not a path dependency. `verify` checks the source of every package it builds, so Git and registry dependencies are not supported. Copy the package into the project, for example as a Git submodule, and require it with `path`."
    )
}

fn tables<'a>(table: &'a toml::Table, key: &str) -> impl Iterator<Item = &'a toml::Table> {
    table
        .get(key)
        .and_then(toml::Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(toml::Value::as_table)
}

fn text<'a>(table: &'a toml::Table, key: &str) -> Option<&'a str> {
    table.get(key).and_then(toml::Value::as_str)
}

fn check_lakefile(lakefile: &toml::Table, label: &str) -> Result<(), String> {
    check_keys(lakefile, PACKAGE_KEYS, label)?;
    for key in [
        "srcDir",
        "buildDir",
        "leanLibDir",
        "nativeLibDir",
        "binDir",
        "irDir",
    ] {
        check_dir(lakefile, key, label)?;
    }
    check_table_lists(lakefile, label)?;
    for (kind, keys) in [("lean_lib", LIB_KEYS), ("lean_exe", EXE_KEYS)] {
        for target in tables(lakefile, kind) {
            check_target(target, kind, keys, label)?;
        }
    }
    for require in tables(lakefile, "require") {
        check_require(require, label)?;
    }
    Ok(())
}

/// Each of these must be a list of tables, so that `tables` sees every entry.
fn check_table_lists(lakefile: &toml::Table, label: &str) -> Result<(), String> {
    for kind in ["lean_lib", "lean_exe", "require"] {
        let entries = match lakefile.get(kind) {
            None => continue,
            Some(entries) => entries.as_array(),
        };
        if !entries.is_some_and(|entries| entries.iter().all(toml::Value::is_table)) {
            return Err(format!("{label}: `{kind}` must be written as [[{kind}]]"));
        }
    }
    Ok(())
}

fn check_target(
    target: &toml::Table,
    kind: &str,
    keys: &[&str],
    label: &str,
) -> Result<(), String> {
    let name =
        text(target, "name").ok_or_else(|| format!("{label}: a [[{kind}]] has no `name`"))?;
    let owner = format!("{label}: [[{kind}]] `{name}`");
    check_keys(target, keys, &owner)?;
    check_dir(target, "srcDir", &owner)?;
    for module in target_modules(target, name, &owner)? {
        check_module_root(&module, &owner)?;
    }
    Ok(())
}

/// Only a dependency by path is supported.
fn check_require(require: &toml::Table, label: &str) -> Result<(), String> {
    let owner = format!(
        "{label}: dependency `{}`",
        text(require, "name").unwrap_or_default()
    );
    if text(require, "path").is_none()
        || require
            .keys()
            .any(|key| !matches!(key.as_str(), "name" | "path"))
    {
        return Err(unsupported_dependency(&owner));
    }
    Ok(())
}

fn check_keys(table: &toml::Table, allowed: &[&str], owner: &str) -> Result<(), String> {
    for (key, value) in table {
        if key == "precompileModules" && value.as_bool() == Some(false) {
            continue;
        }
        if !allowed.contains(&key.as_str()) {
            return Err(format!(
                "{owner}: `{key}` is not an allowed Lake setting. `verify` accepts only settings that cannot change the proofs or the oracle binary behind them. Remove it. Allowed here: {}.",
                allowed.join(", ")
            ));
        }
        if key == "leanOptions" {
            check_options(value, owner)?;
        }
    }
    Ok(())
}

fn check_options(options: &toml::Value, owner: &str) -> Result<(), String> {
    let mut names = Vec::new();
    match options {
        toml::Value::Table(table) => option_names(table, "", &mut names),
        toml::Value::Array(items) => {
            for item in items {
                let name = item.as_table().and_then(|item| text(item, "name"));
                names.push(name.unwrap_or("an entry without a name").to_owned());
            }
        }
        _ => names.push(String::from("a value that is not a table")),
    }
    for name in names {
        // Quoted and escaped spellings of one option must not get past the list.
        let plain = name.strip_prefix("weak.").unwrap_or(&name);
        let safe = SAFE_OPTIONS.contains(&plain)
            || SAFE_OPTION_PREFIXES
                .iter()
                .any(|prefix| plain.starts_with(prefix));
        if !safe {
            return Err(format!(
                "{owner}: `leanOptions` sets `{name}`, which is not an allowed option. Remove it. Allowed: {}, pp.* and linter.*.",
                SAFE_OPTIONS.join(", ")
            ));
        }
    }
    Ok(())
}

/// The options that change how the project's text elaborates, as `lakefile` sets them for the
/// package and its libraries. `check_options` has already refused every other kind.
pub(crate) fn lean_options(lakefile: &toml::Table) -> serde_json::Map<String, Json> {
    fn collect(table: &toml::Table, prefix: &str, found: &mut serde_json::Map<String, Json>) {
        for (key, value) in table {
            let name = format!("{prefix}{key}");
            let plain = name.strip_prefix("weak.").unwrap_or(&name);
            let value = match value {
                toml::Value::Table(inner) => {
                    collect(inner, &format!("{name}."), found);
                    continue;
                }
                toml::Value::Boolean(value) => Json::from(*value),
                toml::Value::Integer(value) => Json::from(*value),
                _ => continue,
            };
            if SAFE_OPTIONS.contains(&plain) {
                found.insert(plain.to_owned(), value);
            }
        }
    }
    let mut found = serde_json::Map::new();
    let mut read = |owner: &toml::Table| match owner.get("leanOptions") {
        Some(toml::Value::Table(options)) => collect(options, "", &mut found),
        Some(toml::Value::Array(options)) => {
            for option in options.iter().filter_map(toml::Value::as_table) {
                if let (Some(name), Some(value)) = (text(option, "name"), option.get("value")) {
                    let table = toml::Table::from_iter([(name.to_owned(), value.clone())]);
                    collect(&table, "", &mut found);
                }
            }
        }
        _ => {}
    };
    read(lakefile);
    tables(lakefile, "lean_lib").for_each(&mut read);
    found
}

fn option_names(table: &toml::Table, prefix: &str, names: &mut Vec<String>) {
    for (key, value) in table {
        let name = format!("{prefix}{key}");
        match value {
            toml::Value::Table(inner) => option_names(inner, &format!("{name}."), names),
            _ => names.push(name),
        }
    }
}

fn check_dir(table: &toml::Table, key: &str, owner: &str) -> Result<(), String> {
    let Some(value) = table.get(key) else {
        return Ok(());
    };
    let raw = value
        .as_str()
        .ok_or_else(|| format!("{owner}: `{key}` is not a string"))?;
    for component in Path::new(raw).components() {
        let problem = match component {
            Component::Normal(name) if key == "srcDir" && name.eq_ignore_ascii_case(".lake") => {
                Some("is a Lake build directory, whose sources are not checked")
            }
            Component::CurDir | Component::Normal(_) => None,
            _ => Some("leaves the Lake package directory"),
        };
        if let Some(problem) = problem {
            return Err(format!("{owner}: `{key} = \"{raw}\"` {problem}"));
        }
    }
    Ok(())
}

/// The root modules of a library or executable, and the bases of a library's globs.
fn target_modules(target: &toml::Table, name: &str, owner: &str) -> Result<Vec<String>, String> {
    let mut modules = Vec::new();
    for key in ["root", "roots", "globs"] {
        match target.get(key) {
            None => {}
            Some(toml::Value::String(module)) if key == "root" => modules.push(module.clone()),
            Some(toml::Value::Array(items)) if key != "root" => {
                for item in items {
                    let module = item.as_str().ok_or_else(|| {
                        format!("{owner}: `{key}` holds a value that is not a string")
                    })?;
                    let base = module
                        .strip_suffix(".*")
                        .or_else(|| module.strip_suffix(".+"));
                    modules.push(base.unwrap_or(module).to_owned());
                }
            }
            Some(_) => return Err(format!("{owner}: `{key}` has the wrong type")),
        }
    }
    if !target.contains_key("root") && !target.contains_key("roots") {
        modules.push(name.to_owned());
    }
    Ok(modules)
}

fn check_module_root(module: &str, owner: &str) -> Result<(), String> {
    let parts = lake_name(module)
        .filter(|parts| {
            parts
                .iter()
                .all(|part| !part.starts_with('.') && !part.contains(['/', '\\']))
        })
        .ok_or_else(|| format!("{owner}: `{module}` is not a module name"))?;
    if TOOLCHAIN_ROOTS.contains(&parts[0].as_str()) {
        return Err(format!(
            "{owner}: module `{module}` uses the name `{}`, which belongs to the Lean toolchain. Rename it.",
            parts[0]
        ));
    }
    Ok(())
}

/// Refuses the file that lets Lake build other packages than the configuration names.
pub(crate) fn check_no_overrides(formal: &Path) -> Result<(), String> {
    if fs::symlink_metadata(formal.join(".lake/package-overrides.json")).is_err() {
        return Ok(());
    }
    Err(String::from(
        "formal/.lake/package-overrides.json replaces the packages Lake builds. Delete it.",
    ))
}

/// Lake builds dependencies from its manifest, not from the configuration, so both must name the
/// same directories.
fn check_manifest(formal: &Path, dependencies: &[LakePackage]) -> Result<(), String> {
    const LABEL: &str = "formal/lake-manifest.json";
    check_no_overrides(formal)?;
    let path = formal.join("lake-manifest.json");
    if fs::symlink_metadata(&path).is_err() {
        return Ok(());
    }
    let refresh = "Run `cd formal && lake update`.";
    let source = fs::read_to_string(&path).map_err(|err| format!("cannot read {LABEL}: {err}"))?;
    let manifest: Json = serde_json::from_str(&source)
        .map_err(|err| format!("invalid {LABEL}: {err}. {refresh}"))?;
    for (key, expected) in [("lakeDir", ".lake"), ("packagesDir", ".lake/packages")] {
        if manifest
            .get(key)
            .is_some_and(|value| !value.is_null() && value.as_str() != Some(expected))
        {
            return Err(format!("{LABEL}: `{key}` must be `{expected}`. {refresh}"));
        }
    }
    let known: BTreeSet<&Path> = dependencies.iter().map(|dep| dep.dir.as_path()).collect();
    let entries = manifest
        .get("packages")
        .and_then(Json::as_array)
        .map(Vec::as_slice)
        .unwrap_or_default();
    for entry in entries {
        let field = |key: &str| entry.get(key).and_then(Json::as_str);
        let owner = format!("{LABEL}: package `{}`", field("name").unwrap_or_default());
        if field("type") != Some("path") {
            return Err(unsupported_dependency(&owner));
        }
        if !matches!(
            field("configFile"),
            None | Some("lakefile" | "lakefile.toml")
        ) {
            return Err(format!("{owner} must use lakefile.toml. {refresh}"));
        }
        let dir = field("dir").and_then(|dir| formal.join(dir).canonicalize().ok());
        if !dir.is_some_and(|dir| known.contains(dir.as_path())) {
            return Err(format!(
                "{owner} is not a dependency the project's lakefile.toml files declare. {refresh}"
            ));
        }
    }
    Ok(())
}

/// Checks `formal/lean-toolchain`. Elan resolves any other form to a custom build, whose kernel
/// and checker nobody has vouched for.
pub(crate) fn check_toolchain(toolchain: &str) -> Result<(), String> {
    let release = toolchain
        .strip_prefix("leanprover/lean4:")
        .unwrap_or(toolchain);
    let number = |text: &str| !text.is_empty() && text.bytes().all(|byte| byte.is_ascii_digit());
    let version = |text: &str| {
        let text = text.strip_prefix('v').unwrap_or(text);
        let (numbers, candidate) = text
            .split_once("-rc")
            .map_or((text, None), |(numbers, rc)| (numbers, Some(rc)));
        numbers.split('.').count() == 3
            && numbers.split('.').all(number)
            && candidate.is_none_or(number)
    };
    let nightly = |text: &str| {
        text.strip_prefix("nightly-").is_some_and(|date| {
            date.split('-').map(str::len).eq([4, 2, 2]) && date.split('-').all(number)
        })
    };
    if matches!(release, "stable" | "beta" | "nightly") || version(release) || nightly(release) {
        return Ok(());
    }
    Err(format!(
        "formal/lean-toolchain names `{toolchain}`, which is not an official Lean release. Use a release such as `leanprover/lean4:v4.36.0`."
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    const LAKEFILE: &str = "name = \"formal\"\ndefaultTargets = [\"Specs\"]\n\n[[lean_lib]]\nname = \"Specs\"\n\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Main\"\n";

    fn check(lakefile: &str) -> Result<(), String> {
        check_lakefile(&lakefile.parse().expect("toml"), "lakefile.toml")
    }

    fn rejects(lakefile: &str, reason: &str) {
        let err = check(lakefile).expect_err(lakefile);
        assert!(err.contains(reason), "{lakefile}\n{err}");
    }

    fn write(path: &Path, contents: &str) {
        fs::create_dir_all(path.parent().expect("parent")).expect("directory");
        fs::write(path, contents).expect("write");
    }

    #[test]
    fn the_generated_lakefile_is_allowed() {
        check(LAKEFILE).expect("generated configuration");
        check(&format!(
            "precompileModules = false\nsrcDir = \"src\"\nbuildDir = \"out\"\n{LAKEFILE}"
        ))
        .expect("relocated configuration");
    }

    #[test]
    fn settings_that_change_the_build_are_rejected_by_name() {
        for setting in [
            "moreLinkArgs = [\"native/shim.c\"]",
            "weakLinkArgs = [\"native/shim.c\"]",
            "moreLeancArgs = [\"-include\", \"shim.h\"]",
            "weakLeancArgs = []",
            "moreLeanArgs = [\"-DskipKernelTC=true\"]",
            "weakLeanArgs = []",
            "moreServerOptions = {}",
            "extraDepTargets = [\"shim\"]",
            "moreLinkObjs = [\"shim\"]",
            "moreLinkLibs = [\"shim\"]",
            "plugins = [\"evil\"]",
            "dynlibs = [\"evil\"]",
            "precompileModules = true",
            "platformIndependent = true",
            "backend = \"llvm\"",
            "buildType = \"debug\"",
            "needs = [\"shim\"]",
            "madeUp = 1",
        ] {
            let key = setting.split(' ').next().expect("key");
            let named = format!("`{key}` is not an allowed Lake setting");
            rejects(&format!("{setting}\n{LAKEFILE}"), &named);
            rejects(&format!("{LAKEFILE}{setting}\n"), &named);
            rejects(
                &format!("[[lean_lib]]\nname = \"Helper\"\n{setting}\n"),
                &named,
            );
        }
        for table in ["extern_lib", "input_file", "input_dir", "script", "target"] {
            rejects(
                &format!("{LAKEFILE}[[{table}]]\nname = \"shim\"\n"),
                &format!("`{table}` is not an allowed Lake setting"),
            );
        }
    }

    #[test]
    fn only_safe_lean_options_are_allowed() {
        for options in [
            "{ autoImplicit = false, pp.unicode.fun = true }",
            "{ weak.linter.unusedVariables = false }",
            "[{ name = \"maxHeartbeats\", value = 400000 }]",
        ] {
            check(&format!("leanOptions = {options}\n{LAKEFILE}")).expect(options);
        }
        for (options, name) in [
            ("{ debug.skipKernelTC = true }", "debug.skipKernelTC"),
            ("{ \"debug.skipKernelTC\" = true }", "debug.skipKernelTC"),
            (
                "{ weak = { debug = { skipKernelTC = true } } }",
                "weak.debug.skipKernelTC",
            ),
            (
                "[{ name = \"debug.skipKernelTC\", value = true }]",
                "debug.skipKernelTC",
            ),
            ("[{ value = true }]", "an entry without a name"),
            ("{ warn.sorry = false }", "warn.sorry"),
            ("3", "a value that is not a table"),
        ] {
            let reason = format!("`leanOptions` sets `{name}`");
            rejects(&format!("leanOptions = {options}\n{LAKEFILE}"), &reason);
            rejects(&format!("{LAKEFILE}leanOptions = {options}\n"), &reason);
        }
    }

    #[test]
    fn module_roots_and_source_directories_are_checked() {
        for module in ["Std.Evil", "Lean", "Init.Prelude", "«Std».Evil"] {
            rejects(
                &format!("[[lean_lib]]\nname = \"Evil\"\nroots = [\"{module}\"]\n"),
                "belongs to the Lean toolchain",
            );
        }
        rejects(
            "[[lean_lib]]\nname = \"Std\"\n",
            "belongs to the Lean toolchain",
        );
        rejects(
            "[[lean_lib]]\nname = \"Evil\"\nglobs = [\"Std.+\"]\n",
            "belongs to the Lean toolchain",
        );
        rejects(
            "[[lean_exe]]\nname = \"x\"\nroot = \"Std.Main\"\n",
            "belongs to the Lean toolchain",
        );
        rejects(
            "[[lean_lib]]\nname = \"A\"\nroots = [\"«.lake».A\"]\n",
            "is not a module name",
        );
        rejects(
            "[[lean_lib]]\nname = \"A\"\nsrcDir = \".LAKE/a\"\n",
            "Lake build directory",
        );
        rejects(
            "srcDir = \"../elsewhere\"\n",
            "leaves the Lake package directory",
        );
        rejects("lean_lib = 3\n", "must be written as [[lean_lib]]");
    }

    #[test]
    fn dependencies_are_path_packages_inside_the_project() {
        let project = tempfile::tempdir().expect("tempdir");
        let root = project.path();
        let require = |fields: &str| {
            write(
                &root.join("formal/lakefile.toml"),
                &format!("{LAKEFILE}\n[[require]]\nname = \"dep\"\n{fields}\n"),
            );
            load(root)
        };
        for fields in [
            "git = \"https://example.com/dep\"",
            "scope = \"leanprover-community\"",
            "path = \"../vendor/dep\"\nsource = { type = \"git\" }",
        ] {
            let err = require(fields).expect_err("not a path dependency");
            assert!(err.contains("is not a path dependency"), "{err}");
        }

        let dep = root.join("vendor/dep/lakefile.toml");
        write(&dep, "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\n");
        require("path = \"../vendor/dep\"").expect("a path dependency");
        let found = packages(root).expect("packages");
        let canonical = root.canonicalize().expect("canonical root");
        assert_eq!(found[1].dir, canonical.join("vendor/dep"));
        assert_eq!(
            found[1].lib_dir,
            canonical.join("vendor/dep/.lake/build/lib/lean")
        );

        write(&dep, "name = \"dep\"\nmoreLinkArgs = [\"shim.c\"]\n");
        let err = require("path = \"../vendor/dep\"").expect_err("dependency setting");
        assert!(
            err.starts_with("vendor/dep/lakefile.toml: `moreLinkArgs`"),
            "{err}"
        );
        write(&root.join("vendor/dep/lakefile.lean"), "import Lake\n");
        let err = require("path = \"../vendor/dep\"").expect_err("dependency lakefile.lean");
        assert!(
            err.contains("vendor/dep/lakefile.lean is not supported"),
            "{err}"
        );

        let outside = tempfile::tempdir().expect("tempdir");
        write(&outside.path().join("lakefile.toml"), "name = \"dep\"\n");
        let err = require(&format!("path = \"{}\"", outside.path().display()))
            .expect_err("outside the project");
        assert!(err.contains("is outside the project"), "{err}");
        write(&root.join("target/dep/lakefile.toml"), "name = \"dep\"\n");
        let err = require("path = \"../target/dep\"").expect_err("ignored directory");
        assert!(err.contains("stamp does not cover"), "{err}");
        write(
            &root.join("specs/corpus/dep/lakefile.toml"),
            "name = \"dep\"\n",
        );
        let err = require("path = \"../specs/corpus/dep\"").expect_err("a package in specs/");
        assert!(err.contains("not Lake packages. Move the package"), "{err}");
    }

    #[test]
    fn the_manifest_must_match_the_declared_dependencies() {
        let project = tempfile::tempdir().expect("tempdir");
        let root = project.path();
        write(&root.join("formal/lakefile.toml"), LAKEFILE);
        let manifest = root.join("formal/lake-manifest.json");
        write(
            &manifest,
            "{\"packages\": [], \"packagesDir\": \".lake/packages\"}",
        );
        load(root).expect("an empty manifest");

        write(&root.join("vendor/dep/lakefile.toml"), "name = \"dep\"\n");
        for (entry, reason) in [
            (
                "{\"type\": \"path\", \"name\": \"dep\", \"dir\": \"../vendor/dep\"}",
                "is not a dependency the project's lakefile.toml files declare",
            ),
            (
                "{\"type\": \"git\", \"name\": \"dep\", \"url\": \"https://example.com\"}",
                "is not a path dependency",
            ),
            (
                "{\"type\": \"path\", \"name\": \"dep\", \"dir\": \"../vendor/dep\", \"configFile\": \"other.toml\"}",
                "must use lakefile.toml",
            ),
        ] {
            write(&manifest, &format!("{{\"packages\": [{entry}]}}"));
            let err = load(root).expect_err(entry);
            assert!(err.contains(reason), "{err}");
        }
        write(
            &manifest,
            "{\"packages\": [], \"packagesDir\": \"../packages\"}",
        );
        let err = load(root).expect_err("packagesDir");
        assert!(err.contains("`packagesDir` must be"), "{err}");

        fs::remove_file(&manifest).expect("remove manifest");
        write(&root.join("formal/.lake/package-overrides.json"), "{}");
        let err = load(root).expect_err("overrides");
        assert!(err.contains("package-overrides.json"), "{err}");
    }

    #[test]
    fn only_official_toolchains_are_allowed() {
        for toolchain in [
            "leanprover/lean4:v4.36.0",
            "leanprover/lean4:v4.36.0-rc1",
            "leanprover/lean4:4.36.0",
            "leanprover/lean4:stable",
            "leanprover/lean4:nightly-2026-01-31",
            "v4.36.0",
            "stable",
        ] {
            check_toolchain(toolchain).expect(toolchain);
        }
        for toolchain in [
            "",
            "evil/lean4:v4.36.0",
            "my-local-lean",
            "/tmp/lean",
            "../lean",
            "leanprover/lean4:v4.36.0/../x",
            "leanprover/lean4:v4.36.0-evil",
            "leanprover/lean4-nightly:nightly",
            "leanprover/lean4:v4.36",
            "https://example.com/lean.tar.gz",
        ] {
            assert!(check_toolchain(toolchain).is_err(), "{toolchain}");
        }
    }
}
