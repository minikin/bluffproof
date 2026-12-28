use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};

use super::super::outcome::Outcome;
use super::super::{Dialect, FeatureSpec, placeholder};
use super::markers::{GeneratedBlocks, has_generated_markers, out_of_sync};
use super::plan::{plan_compile_outputs, spec_path};
use super::routes::{
    check_entrypoint_imports, check_entrypoints, check_generated, check_oracle_routes, check_wire,
    collect_spec_imports, load_spec_sources,
};
use super::tx::{apply_init_write_plan, exists_or_symlink};
use super::{CompileOptions, failed};
use crate::config::Config;
use crate::diagnostics::{Code, Failure, Stage};
use crate::lean_audit::{check_bdd_theorems, strip_lean_comments_and_literals};
use crate::verify::{InitLanguage, canonical_target};

pub(super) fn canonical_or_self(path: &Path) -> PathBuf {
    canonical_target(path).unwrap_or_else(|| path.to_path_buf())
}

pub(super) fn read(path: &Path) -> Result<String, String> {
    fs::read_to_string(path).map_err(|err| format!("reading {}: {err}", path.display()))
}

pub(super) fn ensure_regular_feature(path: &Path) -> Result<(), String> {
    let meta =
        fs::symlink_metadata(path).map_err(|err| format!("reading {}: {err}", path.display()))?;
    if meta.file_type().is_symlink() {
        return Err(format!("refusing symlinked feature {}", path.display()));
    }
    if !meta.is_file() {
        return Err(format!(
            "feature path {} is not a regular file",
            path.display()
        ));
    }
    Ok(())
}

#[derive(Clone, Copy)]
pub(super) struct FeatureIdentity<'a> {
    pub(super) slug: &'a str,
    pub(super) module: &'a str,
}

pub(super) struct SiblingIdentity {
    pub(super) slug: String,
    pub(super) module: String,
}

impl FeatureSpec {
    pub(super) fn identity(&self) -> FeatureIdentity<'_> {
        FeatureIdentity {
            slug: &self.slug,
            module: &self.module,
        }
    }
}

impl SiblingIdentity {
    pub(super) fn identity(&self) -> FeatureIdentity<'_> {
        FeatureIdentity {
            slug: &self.slug,
            module: &self.module,
        }
    }
}

fn read_feature_source(path: &Path) -> Result<String, String> {
    let source = read(path)?;
    if source.contains('\0') {
        return Err(format!(
            "reading {}: feature contains NUL bytes",
            path.display()
        ));
    }
    Ok(source)
}

fn load_sibling_identity(path: &Path) -> Result<Option<SiblingIdentity>, String> {
    let (slug_hint, dialect) = super::super::dialect_and_stem(path);
    let source = read_feature_source(path)?;
    if let Ok(feature) = super::super::parse_feature_with_dialect(slug_hint, &source, dialect) {
        return Ok(Some(SiblingIdentity {
            slug: feature.slug,
            module: feature.module,
        }));
    }
    let Some(slug) = super::super::draft_slug(slug_hint, &source, dialect) else {
        return Ok(None);
    };
    let Ok(module) = super::super::module_name(&slug) else {
        return Ok(None);
    };
    Ok(Some(SiblingIdentity { slug, module }))
}

pub(super) fn load_siblings(
    root: &Path,
    paths: &[PathBuf],
) -> Result<Vec<SiblingIdentity>, String> {
    let selected: BTreeSet<PathBuf> = paths.iter().map(|path| canonical_or_self(path)).collect();
    let mut siblings: Vec<_> = super::super::openspec::identities(root)?
        .into_iter()
        .map(|(slug, module)| SiblingIdentity { slug, module })
        .collect();
    for path in discover_features(root)? {
        let key = canonical_or_self(&path);
        if !selected.contains(&key)
            && let Some(sibling) = load_sibling_identity(&path)?
        {
            siblings.push(sibling);
        }
    }
    Ok(siblings)
}

pub(super) fn validate_feature_set<'a>(
    root: &Path,
    features: impl IntoIterator<Item = FeatureIdentity<'a>>,
    languages: &[InitLanguage],
) -> Result<(), String> {
    let all: Vec<FeatureIdentity<'a>> = features.into_iter().collect();
    let mut outputs = BTreeSet::new();
    for &feature in &all {
        let module = feature.module;
        if module.to_ascii_lowercase().ends_with("check")
            || module.eq_ignore_ascii_case("OracleWire")
        {
            return Err(format!("reserved Lean module name {module}"));
        }
        let tests = languages
            .iter()
            .map(|language| super::super::harness::path_for_slug(root, feature.slug, *language));
        for path in [
            super::plan::spec_path_for(root, module),
            super::plan::check_path_for(root, module),
        ]
        .into_iter()
        .chain(tests)
        {
            let target = canonical_or_self(&path);
            if !outputs.insert(target.to_string_lossy().to_ascii_lowercase()) {
                return Err(format!(
                    "multiple feature files share output path {}",
                    path.display()
                ));
            }
        }
    }
    check_oracle_routes(all)
}

/// Every feature in `specs/` and every `OpenSpec` capability the config lists.
pub(super) fn load_features(
    root: &Path,
    config_path: Option<&Path>,
) -> Result<(Vec<FeatureSpec>, super::super::openspec::Project), String> {
    let features = discover_features(root)?
        .iter()
        .map(|path| read_feature(path))
        .collect::<Result<Vec<_>, _>>()?;
    let project = super::super::openspec::load(root, config_path)?;
    for capability in &project.capabilities {
        if let Some(feature) = features.iter().find(|feature| {
            feature
                .module
                .eq_ignore_ascii_case(&capability.feature.module)
        }) {
            return Err(format!(
                "OpenSpec capability {:?} and the feature {:?} in specs/ both compile to Lean module {}. Rename one, or keep the behavior in one place.",
                capability.id, feature.slug, feature.module
            ));
        }
    }
    Ok((features, project))
}

/// An `OpenSpec` project has a second way to lose the source of a generated module.
pub(super) fn orphan_hint(root: &Path, err: String) -> String {
    if root.join("openspec").is_dir()
        || matches!(super::super::openspec::configured(root), Ok(Some(_)))
    {
        format!(
            "{err} An OpenSpec capability counts only while [openspec] capabilities in .bluffproof.toml lists it."
        )
    } else {
        err
    }
}

/// `OpenSpec` specs are selected in the config, so a path to one is a mistake worth naming.
pub(super) fn reject_openspec_path(path: &Path) -> Result<(), String> {
    if path.file_name().is_some_and(|name| name == "spec.md")
        && fs::read_to_string(path).is_ok_and(|source| source.contains("Requirement:"))
    {
        return Err(format!(
            "{} is an OpenSpec spec. List its capability under [openspec] capabilities in .bluffproof.toml and run `bluffproof compile` without a path.",
            path.display()
        ));
    }
    Ok(())
}

/// The error of loading features, which also reads the configuration.
pub(super) fn load_failure(
    root: &Path,
    config_path: Option<&Path>,
    stage: Stage,
) -> impl Fn(String) -> Failure {
    let code = if Config::load(root, config_path).is_err() {
        Code::Config
    } else {
        Code::Feature
    };
    Failure::at(stage, code)
}

/// The features that parse, to name them in the report of a failed run.
pub(crate) fn feature_index(root: &Path, config_path: Option<&Path>) -> Vec<FeatureSpec> {
    if let Ok((mut features, project)) = load_features(root, config_path) {
        features.extend(
            project
                .capabilities
                .into_iter()
                .map(|capability| capability.feature),
        );
        return features;
    }
    discover_features(root)
        .unwrap_or_default()
        .iter()
        .filter_map(|path| read_feature(path).ok())
        .collect()
}

fn init_candidate(
    root: &Path,
    slug: Option<&str>,
    from: Option<&Path>,
) -> Result<Option<(PathBuf, FeatureSpec, String)>, String> {
    if let Some(from) = from {
        return imported_feature(root, slug, from).map(Some);
    }
    let slug = slug.ok_or("--bdd requires a slug or --name <slug>")?;
    if existing_feature(root, slug)?.is_some() {
        return Ok(None);
    }
    let (feature, source) = example_feature(slug)?;
    Ok(Some((feature_paths(root, slug).1, feature, source)))
}

/// The feature `init` works on, and its text when the file still has to be written.
fn resolve_init_target(
    root: &Path,
    slug: Option<&str>,
    from: Option<&Path>,
) -> Result<(PathBuf, FeatureSpec, Option<String>), String> {
    let Some((path, feature, source)) = init_candidate(root, slug, from)? else {
        let slug = slug.ok_or("--bdd requires a slug or --name <slug>")?;
        let (path, feature) = existing_feature(root, slug)?.ok_or("missing existing feature")?;
        return Ok((path, feature, None));
    };
    if !exists_or_symlink(&path) {
        return Ok((path, feature, Some(source)));
    }
    ensure_regular_feature(&path)?;
    if read_feature_source(&path)? != source {
        return Err(format!(
            "refusing to overwrite existing feature {}.",
            path.display()
        ));
    }
    Ok((path, feature, None))
}

/// The feature that `specs/` already holds for `slug`.
fn existing_feature(root: &Path, slug: &str) -> Result<Option<(PathBuf, FeatureSpec)>, String> {
    let (classic, markdown) = feature_paths(root, slug);
    let path = match [&classic, &markdown].map(|path| exists_or_symlink(path)) {
        [true, true] => return Err(feature_path_conflict(&classic, &markdown)),
        [true, false] => classic,
        [false, true] => markdown,
        [false, false] => return Ok(None),
    };
    super::super::module_name(slug)?;
    ensure_regular_feature(&path)?;
    let feature = read_feature(&path)?;
    Ok(Some((path, feature)))
}

/// The feature in `from`, with its text and its place in `specs/`.
fn imported_feature(
    root: &Path,
    slug: Option<&str>,
    from: &Path,
) -> Result<(PathBuf, FeatureSpec, String), String> {
    reject_openspec_path(from)?;
    let source = read_feature_source(from)?;
    let (stem, dialect) = super::super::dialect_and_stem(from);
    let feature = super::super::parse_feature_with_dialect(slug.or(stem), &source, dialect)
        .map_err(|err| format!("{}: {err}", from.display()))?;
    if slug.is_some_and(|slug| slug != feature.slug) {
        return Err(format!(
            "the requested slug differs from @slug({})",
            feature.slug
        ));
    }
    let (classic, markdown) = feature_paths(root, &feature.slug);
    let (destination, opposite) = match dialect {
        Dialect::Classic => (classic, markdown),
        Dialect::Markdown => (markdown, classic),
    };
    if exists_or_symlink(&opposite) {
        return Err(feature_path_conflict(&destination, &opposite));
    }
    Ok((destination, feature, source))
}

/// The feature `init` starts a new spec with.
fn example_feature(slug: &str) -> Result<(FeatureSpec, String), String> {
    let module = super::super::module_name(slug)?;
    let source = format!(
        "`@slug({slug})`\n# Feature: {module}\n\n## Rule: The result equals the input value\n\n### Scenario: Identity round trip\n\n- Given value is 3\n- When the input is evaluated\n- Then result is 3\n"
    );
    let feature = super::super::parse_feature_with_dialect(Some(slug), &source, Dialect::Markdown)?;
    Ok((feature, source))
}

/// Whether `init` has to create a project for the tests.
fn init_needs_manifest(root: &Path, language: Option<InitLanguage>) -> bool {
    let has = |name: &&str| root.join(name).is_file();
    // Another manifest does not make the project a Go module.
    if language == Some(InitLanguage::Go) {
        !has(&"go.mod")
    } else {
        !super::super::harness::MANIFESTS.iter().any(has)
    }
}

fn plan_init_project_files(
    root: &Path,
    feature: &FeatureSpec,
    opts: &CompileOptions,
) -> Result<Vec<(PathBuf, String)>, Failure> {
    if !init_needs_manifest(root, opts.language) {
        return Ok(Vec::new());
    }
    plan_init_test_project(
        root,
        &feature.slug,
        opts.language.unwrap_or(InitLanguage::Rust),
    )
    .map_err(failed(Code::Internal))
}

pub(crate) fn init_bdd(
    root: &Path,
    slug: Option<&str>,
    from: Option<&Path>,
    opts: &CompileOptions,
) -> Result<Outcome, Failure> {
    let (path, feature, pending_write) =
        resolve_init_target(root, slug, from).map_err(failed(Code::Feature))?;
    let siblings =
        load_siblings(root, std::slice::from_ref(&path)).map_err(failed(Code::Feature))?;
    let languages = super::super::harness::compile_languages(root, opts.language)
        .map_err(failed(Code::Config))?;
    validate_feature_set(
        root,
        std::iter::once(feature.identity()).chain(siblings.iter().map(SiblingIdentity::identity)),
        &languages,
    )
    .map_err(failed(Code::Feature))?;
    let all_modules: BTreeSet<String> = std::iter::once(feature.module.to_ascii_lowercase())
        .chain(siblings.iter().map(|s| s.module.to_ascii_lowercase()))
        .collect();
    check_orphan_marker_files(root, &all_modules, std::slice::from_ref(&feature))
        .map_err(failed(Code::OutOfSync))?;
    let project_files = plan_init_project_files(root, &feature, opts)?;
    let planned = plan_compile_outputs(
        root,
        std::slice::from_ref(&feature),
        &siblings,
        &languages,
        opts,
    )
    .map_err(failed(Code::OutOfSync))?;
    let extra = pending_write
        .as_deref()
        .map(|source| (path.as_path(), source))
        .into_iter()
        .chain(
            project_files
                .iter()
                .map(|(file, content)| (file.as_path(), content.as_str())),
        )
        // `init` keeps a file that is already there.
        .filter(|(file, _)| !exists_or_symlink(file));
    let mut outcome = Outcome::planned(&planned, extra);
    outcome.notes = placeholder::kept_models(root, std::slice::from_ref(&feature))
        .map_err(failed(Code::Internal))?;
    apply_init_write_plan(root, &path, pending_write, project_files, &planned)
        .map_err(failed(Code::Internal))?;
    outcome
        .finish(root, std::slice::from_ref(&feature))
        .map_err(failed(Code::Internal))?;
    Ok(outcome)
}

fn feature_paths(root: &Path, slug: &str) -> (PathBuf, PathBuf) {
    (
        root.join(format!("specs/{slug}.feature")),
        root.join(format!("specs/{slug}.feature.md")),
    )
}

fn feature_path_conflict(first: &Path, second: &Path) -> String {
    format!(
        "two feature paths for the same slug: {} and {}",
        first.display(),
        second.display()
    )
}

fn rust_test_project(root: &Path, name: &str) -> Result<Vec<(PathBuf, String)>, String> {
    let mut files = vec![
        (
            root.join("Cargo.toml"),
            format!(
                "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\nrust-version = \"1.88\"\npublish = false\n"
            ),
        ),
        (
            root.join("Cargo.lock"),
            format!("version = 4\n\n[[package]]\nname = \"{name}\"\nversion = \"0.1.0\"\n"),
        ),
    ];
    let lib = root.join("src/lib.rs");
    match fs::symlink_metadata(&lib) {
        Ok(meta) if !meta.file_type().is_symlink() && meta.is_file() => {}
        Ok(_) => return Err(format!("refusing to overwrite existing {}", lib.display())),
        Err(err) if err.kind() == ErrorKind::NotFound => files.push((lib, String::new())),
        Err(err) => return Err(format!("checking {}: {err}", lib.display())),
    }
    Ok(files)
}

fn plan_init_test_project(
    root: &Path,
    slug: &str,
    language: InitLanguage,
) -> Result<Vec<(PathBuf, String)>, String> {
    let name = format!("bdd-{slug}");
    let planned = match language {
        InitLanguage::Rust => rust_test_project(root, &name)?,
        InitLanguage::TypeScript => vec![(
            root.join("package.json"),
            format!("{{\"name\":\"{name}\",\"private\":true,\"type\":\"module\"}}\n"),
        )],
        InitLanguage::Python => vec![(
            root.join("pyproject.toml"),
            format!("[project]\nname = \"{name}\"\nversion = \"0.1.0\"\n"),
        )],
        InitLanguage::Go => vec![(root.join("go.mod"), super::super::go::module_file(root))],
    };
    let check_existing: Vec<_> = match language {
        InitLanguage::Rust => planned.iter().take(2).map(|(p, _)| p).collect(),
        _ => planned.iter().map(|(p, _)| p).collect(),
    };
    for path in check_existing {
        if exists_or_symlink(path) {
            return Err(format!("refusing to overwrite existing {}", path.display()));
        }
    }
    Ok(planned)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum SpecsDirState {
    Empty,
    HasRegularFeatures,
    Ambiguous,
}

/// Whether the project has compiled specs, as features in `specs/` or `OpenSpec` capabilities.
pub(crate) fn specs_dir_state(root: &Path) -> SpecsDirState {
    match feature_dir_state(root) {
        SpecsDirState::HasRegularFeatures => SpecsDirState::HasRegularFeatures,
        state => match super::super::openspec::configured(root) {
            Ok(Some(_)) => SpecsDirState::HasRegularFeatures,
            Ok(None) => state,
            Err(()) => SpecsDirState::Ambiguous,
        },
    }
}

fn feature_dir_state(root: &Path) -> SpecsDirState {
    let specs = root.join("specs");
    let meta = match fs::symlink_metadata(&specs) {
        Ok(meta) => meta,
        Err(err) if err.kind() == ErrorKind::NotFound => return SpecsDirState::Empty,
        Err(_) => return SpecsDirState::Ambiguous,
    };
    if meta.file_type().is_symlink() || !meta.is_dir() {
        return SpecsDirState::Ambiguous;
    }
    let Ok(entries) = fs::read_dir(&specs) else {
        return SpecsDirState::Ambiguous;
    };
    let mut has_feature_name = false;
    for entry in entries {
        let Ok(entry) = entry else {
            return SpecsDirState::Ambiguous;
        };
        let path = entry.path();
        if super::super::feature_stem(&path).is_none() {
            continue;
        }
        has_feature_name = true;
        if fs::symlink_metadata(&path)
            .is_ok_and(|entry_meta| !entry_meta.file_type().is_symlink() && entry_meta.is_file())
        {
            return SpecsDirState::HasRegularFeatures;
        }
    }
    if has_feature_name {
        SpecsDirState::Ambiguous
    } else {
        SpecsDirState::Empty
    }
}

pub(crate) fn has_matching_feature_for_lean(root: &Path, lean_path: &Path) -> bool {
    let specs_root = root.join("formal/Specs");
    let canonical_specs = canonical_or_self(&specs_root);
    let Ok(rel) = lean_path
        .strip_prefix(&specs_root)
        .or_else(|_| lean_path.strip_prefix(&canonical_specs))
    else {
        return true;
    };
    let rel_str = rel.to_string_lossy().replace('\\', "/");
    let Some(stem) = rel_str.strip_suffix(".lean") else {
        return true;
    };
    match super::super::openspec::identities(root) {
        Ok(names)
            if !names
                .iter()
                .any(|(_, module)| module.eq_ignore_ascii_case(stem)) => {}
        _ => return true,
    }
    let specs = root.join("specs");
    match fs::symlink_metadata(&specs) {
        Ok(meta) if !meta.file_type().is_symlink() && meta.is_dir() => {}
        Err(err) if err.kind() == ErrorKind::NotFound => return false,
        _ => return true,
    }
    let Ok(entries) = fs::read_dir(&specs) else {
        return true;
    };
    for entry in entries {
        let Ok(entry) = entry else {
            return true;
        };
        if may_own_module(&entry.path(), stem) {
            return true;
        }
    }
    false
}

/// Whether the file at `path` is a feature whose model is `stem`, or one that cannot be read, so
/// that its model is not known.
fn may_own_module(path: &Path, stem: &str) -> bool {
    if super::super::feature_stem(path).is_none() {
        return false;
    }
    if ensure_regular_feature(path).is_err() {
        return true;
    }
    match load_sibling_identity(path) {
        Ok(Some(identity)) => identity.module.eq_ignore_ascii_case(stem),
        Ok(None) => super::super::dialect_and_stem(path)
            .0
            .and_then(|name| super::super::module_name(name).ok())
            .is_none_or(|module| module.eq_ignore_ascii_case(stem)),
        Err(_) => true,
    }
}

fn open_specs_dir(directory: &Path) -> Result<Option<fs::ReadDir>, String> {
    match fs::symlink_metadata(directory) {
        Ok(meta) if meta.file_type().is_symlink() => Err(format!(
            "refusing symlinked specs directory {}",
            directory.display()
        )),
        Ok(meta) if !meta.is_dir() => Err(format!(
            "specs path {} is not a directory",
            directory.display()
        )),
        Ok(_) => fs::read_dir(directory)
            .map(Some)
            .map_err(|err| format!("reading {}: {err}", directory.display())),
        Err(err) if err.kind() == ErrorKind::NotFound => Ok(None),
        Err(err) => Err(format!("reading {}: {err}", directory.display())),
    }
}

pub(super) fn discover_features(root: &Path) -> Result<Vec<PathBuf>, String> {
    let directory = root.join("specs");
    let Some(entries) = open_specs_dir(&directory)? else {
        return Ok(Vec::new());
    };
    let mut files = Vec::new();
    for entry in entries {
        let path = entry
            .map_err(|err| format!("reading {}: {err}", directory.display()))?
            .path();
        if super::super::feature_stem(&path).is_some() {
            ensure_regular_feature(&path)?;
            files.push(path);
        }
    }
    files.sort();
    Ok(files)
}

pub(super) fn read_feature(path: &Path) -> Result<FeatureSpec, String> {
    let (slug_hint, dialect) = super::super::dialect_and_stem(path);
    let source = read_feature_source(path)?;
    let mut feature = super::super::parse_feature_with_dialect(slug_hint, &source, dialect)
        .map_err(|err| format!("{}: {err}", path.display()))?;
    feature.lines.files = vec![path.to_path_buf()];
    Ok(feature)
}

pub(crate) struct CheckedFeatures {
    pub(crate) features: Vec<FeatureSpec>,
    pub(crate) all_slugs: Vec<String>,
    pub(crate) all_modules: BTreeSet<String>,
    /// The generated blocks of each selected feature, by Lean module.
    pub(crate) blocks: BTreeMap<String, GeneratedBlocks>,
    pub(crate) openspec: Option<crate::report::OpenSpecReport>,
}

/// The Lean module of each feature in lower case, which no two features may share.
fn distinct_modules(features: &[FeatureSpec]) -> Result<BTreeSet<String>, String> {
    let mut modules = BTreeSet::new();
    for feature in features {
        if !modules.insert(feature.module.to_ascii_lowercase()) {
            return Err(format!(
                "multiple feature files share Lean module {}",
                feature.module
            ));
        }
    }
    Ok(modules)
}

/// Checks the compiled features. `specs_root` is the `Specs` directory Lake builds the spec
/// library from, `formal/Specs` unless a library `srcDir` moves it.
pub(crate) fn verify_features(
    root: &Path,
    specs_root: &Path,
    filter: Option<&str>,
    config_path: Option<&Path>,
) -> Result<CheckedFeatures, Failure> {
    checked_features(root, specs_root, filter, config_path, check_bdd_theorems)
}

/// The same checks for `prove`, which also takes theorems that state nothing yet.
pub(crate) fn unproved_features(
    root: &Path,
    specs_root: &Path,
    filter: Option<&str>,
    config_path: Option<&Path>,
) -> Result<CheckedFeatures, Failure> {
    checked_features(
        root,
        specs_root,
        filter,
        config_path,
        crate::lean_audit::rule_theorems,
    )
}

/// Finds the theorems of the rules in the source of a module, given its name and the rules.
type RuleCheck = fn(&str, &str, &[String]) -> Result<Vec<String>, String>;

fn check_discovered_feature(
    root: &Path,
    feature: &FeatureSpec,
    config_path: Option<&Path>,
    check_rules: RuleCheck,
) -> Result<GeneratedBlocks, Failure> {
    let failed = |code| Failure::at(Stage::SpecDiscovery, code);
    let source =
        check_generated(root, feature, config_path, None).map_err(failed(Code::OutOfSync))?;
    let rules = check_rules(&source, &feature.module, &feature.rules)
        .map_err(|err| format!("formal/Specs/{}.lean: {err}", feature.module))
        .map_err(failed(Code::RuleMissing))?;
    GeneratedBlocks::find(
        &source,
        feature.scenarios.len(),
        rules,
        feature.machine.is_some(),
    )
    .ok_or_else(|| out_of_sync(&spec_path(root, feature)))
    .map_err(failed(Code::OutOfSync))
}

fn checked_features(
    root: &Path,
    specs_root: &Path,
    filter: Option<&str>,
    config_path: Option<&Path>,
    check_rules: RuleCheck,
) -> Result<CheckedFeatures, Failure> {
    let failed = |code| Failure::at(Stage::SpecDiscovery, code);
    let filter = filter.map(str::to_ascii_lowercase);
    let matches_filter = |module: &str| {
        filter.as_ref().is_none_or(|needle| {
            format!("Specs.{module}")
                .to_ascii_lowercase()
                .contains(needle)
        })
    };
    let (mut discovered, project) = load_features(root, config_path)
        .map_err(|err| load_failure(root, config_path, Stage::SpecDiscovery)(err))?;
    let openspec = project.coverage.report(|id| {
        project
            .capabilities
            .iter()
            .any(|capability| capability.id == id && matches_filter(&capability.feature.module))
    });
    let compiled = project.capabilities.into_iter();
    discovered.extend(compiled.map(|capability| capability.feature));
    let modules = distinct_modules(&discovered).map_err(failed(Code::Feature))?;
    let all_slugs: Vec<String> = discovered
        .iter()
        .map(|feature| feature.slug.clone())
        .collect();
    check_oracle_routes(discovered.iter().map(FeatureSpec::identity))
        .map_err(failed(Code::Feature))?;
    check_orphan_marker_files(root, &modules, &discovered)
        .map_err(|err| failed(Code::OutOfSync)(orphan_hint(root, err)))?;
    check_entrypoint_imports(root, specs_root, &modules).map_err(failed(Code::OutOfSync))?;
    if !discovered.is_empty() {
        check_wire(root).map_err(failed(Code::OutOfSync))?;
        check_entrypoints(root, &discovered, &modules).map_err(failed(Code::OutOfSync))?;
    }

    let mut features = Vec::new();
    let mut blocks = BTreeMap::new();
    for feature in discovered
        .into_iter()
        .filter(|feature| matches_filter(&feature.module))
    {
        let found = check_discovered_feature(root, &feature, config_path, check_rules)?;
        blocks.insert(format!("Specs.{}", feature.module), found);
        features.push(feature);
    }
    Ok(CheckedFeatures {
        features,
        all_slugs,
        all_modules: modules,
        blocks,
        openspec,
    })
}

pub(super) fn specs_module_file(specs_root: &Path, fs_stem: &str) -> PathBuf {
    specs_root.join(format!("{fs_stem}.lean"))
}

/// Whether `Specs/<stem>.lean` exists in any directory of the Lake package, which covers every
/// package and library `srcDir`. A directory that cannot be read counts as holding the module,
/// so `compile` never drops an import or a route it could not rule out.
pub(super) fn spec_module_exists(specs_root: &Path, fs_stem: &str) -> bool {
    if specs_module_file(specs_root, fs_stem).is_file() {
        return true;
    }
    let Some(formal) = specs_root.parent() else {
        return true;
    };
    let mut pending = vec![formal.to_path_buf()];
    while let Some(dir) = pending.pop() {
        let Ok(entries) = fs::read_dir(&dir) else {
            return true;
        };
        for entry in entries {
            let Ok(entry) = entry else {
                return true;
            };
            let name = entry.file_name();
            // `.lake` holds build outputs and copies of dependencies, not package sources.
            if name.to_string_lossy().starts_with('.') {
                continue;
            }
            let Ok(kind) = entry.file_type() else {
                return true;
            };
            if kind.is_dir() {
                let path = entry.path();
                if name == "Specs" && specs_module_file(&path, fs_stem).is_file() {
                    return true;
                }
                pending.push(path);
            }
        }
    }
    false
}

/// Modules that only support another spec: another module imports them and they never mention
/// `evalWireJson`, so no oracle route can answer for them. A paired Check file is no importer.
pub(crate) fn support_module_stems(specs_root: &Path) -> BTreeSet<String> {
    let Ok(sources) = load_spec_sources(specs_root) else {
        return BTreeSet::new();
    };
    let stems: BTreeSet<&str> = sources.iter().map(|spec| spec.fs_stem.as_str()).collect();
    let imported: BTreeSet<String> = sources
        .iter()
        .filter(|spec| {
            spec.fs_stem
                .strip_suffix("Check")
                .is_none_or(|base| !stems.contains(base))
        })
        .flat_map(|spec| &spec.imports)
        .filter_map(|import| import.spec.as_ref())
        .map(|import| import.fs_stem.clone())
        .collect();
    sources
        .iter()
        .filter(|spec| imported.contains(&spec.fs_stem) && !spec.source.contains("evalWireJson"))
        .map(|spec| spec.fs_stem.clone())
        .collect()
}

/// Hand-written spec stems under `specs_root`, the `Specs` directory Lake builds, which is not
/// `formal/Specs` when a package or library sets `srcDir`.
pub(crate) fn classic_spec_stems(
    specs_root: &Path,
    active_modules: &BTreeSet<String>,
) -> Vec<String> {
    let Ok(files) = lean_files_in_dir(specs_root) else {
        return Vec::new();
    };
    let all_stems: BTreeSet<String> = files
        .into_iter()
        .filter_map(|path| {
            path.strip_prefix(specs_root)
                .ok()?
                .to_string_lossy()
                .replace('\\', "/")
                .strip_suffix(".lean")
                .map(str::to_owned)
        })
        .filter(|stem| stem != "OracleWire")
        .collect();
    all_stems
        .iter()
        .filter(|stem| {
            let is_paired_check = stem
                .strip_suffix("Check")
                .is_some_and(|base| all_stems.contains(base));
            !is_paired_check && !active_modules.contains(&stem.to_ascii_lowercase())
        })
        .cloned()
        .collect()
}

pub(super) fn lean_files_in_dir(dir: &Path) -> Result<Vec<PathBuf>, String> {
    if !dir.is_dir() {
        return Ok(Vec::new());
    }
    let mut files = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(current) = stack.pop() {
        for entry in
            fs::read_dir(&current).map_err(|err| format!("reading {}: {err}", current.display()))?
        {
            let entry = entry.map_err(|err| format!("reading {}: {err}", current.display()))?;
            let path = entry.path();
            if entry
                .file_type()
                .map_err(|err| format!("reading {}: {err}", path.display()))?
                .is_dir()
            {
                stack.push(path);
            } else if path.extension().is_some_and(|ext| ext == "lean") {
                files.push(path);
            }
        }
    }
    files.sort();
    Ok(files)
}

pub(super) fn check_orphan_marker_files(
    root: &Path,
    modules: &BTreeSet<String>,
    features: &[FeatureSpec],
) -> Result<(), String> {
    let specs_root = root.join("formal/Specs");
    for path in lean_files_in_dir(&specs_root)? {
        let Ok(relative) = path.strip_prefix(&specs_root) else {
            continue;
        };
        let relative = relative.to_string_lossy().replace('\\', "/");
        let Some(stem) = relative.strip_suffix(".lean") else {
            continue;
        };
        if stem == "OracleWire" {
            continue;
        }
        let source = read(&path)?;
        if has_generated_markers(&source) && !modules.contains(&stem.to_ascii_lowercase()) {
            return Err(
                super::super::rename::advice(root, features, stem, &source).unwrap_or_else(|| {
                    format!(
                        "formal/Specs/{stem}.lean has generated Bluffproof markers without a matching feature in specs/. Delete formal/Specs/{stem}.lean, formal/Specs/{stem}Check.lean, and any generated parity test for {stem} under tests/, then run `bluffproof compile`."
                    )
                }),
            );
        }
        if let Some(base) = orphaned_check(&specs_root, modules, stem, &source)? {
            return Err(format!(
                "formal/Specs/{stem}.lean is an orphaned check module without formal/Specs/{base}.lean or a matching feature in specs/. Delete formal/Specs/{stem}.lean, then run `bluffproof compile`."
            ));
        }
    }
    Ok(())
}

/// The spec module that the check module `stem` belongs to, when neither it nor a feature for it
/// exists any more.
fn orphaned_check<'s>(
    specs_root: &Path,
    modules: &BTreeSet<String>,
    stem: &'s str,
    source: &str,
) -> Result<Option<&'s str>, String> {
    let Some(base) = stem
        .strip_suffix("Check")
        .filter(|base| !base.is_empty() && !stem.contains('/'))
    else {
        return Ok(None);
    };
    if modules.contains(&base.to_ascii_lowercase())
        || specs_root.join(format!("{base}.lean")).is_file()
        || specs_root.join(format!("{stem}Check.lean")).is_file()
    {
        return Ok(None);
    }
    let stripped = strip_lean_comments_and_literals(source)?;
    let imports_base = collect_spec_imports(source, &stripped)
        .iter()
        .any(|import| import.fs_stem == base);
    Ok(imports_base.then_some(base))
}
