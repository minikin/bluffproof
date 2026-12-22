use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::io::{ErrorKind, Write as _};
use std::ops::Range;
use std::path::{Path, PathBuf};

use serde_json::Value;

use super::outcome::Outcome;
use super::placeholder;
use super::{Dialect, FeatureSpec, Fields, KnownWireType};
use crate::agents;
use crate::config::Config;
use crate::diagnostics::{Code, CommandReport, Failure, Stage};
use crate::lean_audit::{
    bdd_rules, bdd_theorem_rules, canonical_lean_ident_segment, canonical_lean_name,
    check_bdd_theorems, extract_theorems_and_examples, format_spec_module_name, is_lean_id_first,
    is_lean_id_rest, is_lean_keyword, lean_code_tokens_with_offsets, lean_field_name, line_offsets,
    parse_lean_ident_segment, require_bdd_rule_coverage, restore_escaped_idents,
    runtime_initializer, split_lean_dots, strip_lean_comments, strip_lean_comments_and_literals,
    strip_lean_decl_suffix,
};
use crate::verify::{
    DEFAULT_LEAN_TOOLCHAIN, EMPTY_LAKE_MANIFEST, InitLanguage, LAKEFILE_TEMPLATE,
    ORACLE_WIRE_TEMPLATE, canonical_target, create_dir_all_for, is_valid_slug, render_dispatch_arm,
    render_main_lean_template, strip_numeric_prefix,
};

const TYPES_BEGIN: &str =
    "-- BEGIN GENERATED TYPES (do not edit; regenerate with: bluffproof compile)";
const TYPES_END: &str = "-- END GENERATED TYPES";
const WIRE_BEGIN: &str =
    "-- BEGIN GENERATED WIRE (do not edit; regenerate with: bluffproof compile)";
const WIRE_END: &str = "-- END GENERATED WIRE";
const EXAMPLES_BEGIN: &str =
    "-- BEGIN GENERATED EXAMPLES (do not edit; regenerate with: bluffproof compile)";
const EXAMPLES_END: &str = "-- END GENERATED EXAMPLES";

#[derive(Default)]
pub(crate) struct CompileOptions {
    pub(crate) features: Vec<PathBuf>,
    pub(crate) language: Option<InitLanguage>,
    pub(crate) check: bool,
    pub(crate) no_agents: bool,
    pub(crate) force_tests: bool,
}

pub(crate) fn run_compile(root: &Path, opts: &CompileOptions, json: bool) -> i32 {
    match compile(root, opts) {
        Ok(outcome) if json => outcome.print_json(root),
        Ok(outcome) => outcome.print(root),
        Err(failure) => {
            if json {
                CommandReport::new("compile", serde_json::Map::new())
                    .failed(root, std::slice::from_ref(&failure))
                    .print();
            } else {
                eprintln!("error: {failure}");
            }
            failure.code.exit_code()
        }
    }
}

fn canonical_or_self(path: &Path) -> PathBuf {
    canonical_target(path).unwrap_or_else(|| path.to_path_buf())
}

fn ensure_regular_feature(path: &Path) -> Result<(), String> {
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
struct FeatureIdentity<'a> {
    slug: &'a str,
    module: &'a str,
}

struct SiblingIdentity {
    slug: String,
    module: String,
}

impl FeatureSpec {
    fn identity(&self) -> FeatureIdentity<'_> {
        FeatureIdentity {
            slug: &self.slug,
            module: &self.module,
        }
    }
}

impl SiblingIdentity {
    fn identity(&self) -> FeatureIdentity<'_> {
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
    let (slug_hint, dialect) = super::dialect_and_stem(path);
    let source = read_feature_source(path)?;
    if let Ok(feature) = super::parse_feature_with_dialect(slug_hint, &source, dialect) {
        return Ok(Some(SiblingIdentity {
            slug: feature.slug,
            module: feature.module,
        }));
    }
    let Some(slug) = super::draft_slug(slug_hint, &source, dialect) else {
        return Ok(None);
    };
    let Ok(module) = super::module_name(&slug) else {
        return Ok(None);
    };
    Ok(Some(SiblingIdentity { slug, module }))
}

fn load_siblings(root: &Path, paths: &[PathBuf]) -> Result<Vec<SiblingIdentity>, String> {
    let selected: BTreeSet<PathBuf> = paths.iter().map(|path| canonical_or_self(path)).collect();
    let mut siblings: Vec<_> = super::openspec::identities(root)?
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

fn validate_feature_set<'a>(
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
            .map(|language| super::harness::path_for_slug(root, feature.slug, *language));
        for path in [spec_path_for(root, module), check_path_for(root, module)]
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

pub(super) struct PlannedCompile {
    pub(super) files: Vec<(PathBuf, String)>,
    pub(super) removals: Vec<PathBuf>,
    pub(super) installation: Option<agents::Installation>,
    /// Retired harness a renumbered destination takes its mode, attributes and ACL from.
    metadata_from: BTreeMap<PathBuf, PathBuf>,
}

struct RetiredPlan {
    retired: Vec<super::harness::RetiredHarness>,
    migrated: BTreeMap<(usize, InitLanguage), usize>,
    removals: Vec<PathBuf>,
}

fn plan_retired_harnesses(
    root: &Path,
    features: &[FeatureSpec],
    siblings: &[SiblingIdentity],
    languages: &[InitLanguage],
) -> Result<RetiredPlan, String> {
    let active_slugs: BTreeSet<&str> = features
        .iter()
        .map(|feature| feature.slug.as_str())
        .chain(siblings.iter().map(|sibling| sibling.slug.as_str()))
        .collect();
    let sibling_modules: BTreeSet<String> = siblings
        .iter()
        .map(|sibling| sibling.module.to_ascii_lowercase())
        .collect();
    let retired = super::harness::scan_retired_harnesses(root, &active_slugs)?;
    let mut migrated = BTreeMap::new();
    let mut used_retired = BTreeSet::new();
    for (idx, feature) in features.iter().enumerate() {
        let mod_lower = feature.module.to_ascii_lowercase();
        if sibling_modules.contains(&mod_lower) {
            continue;
        }
        let mut feature_langs: BTreeSet<InitLanguage> = languages.iter().copied().collect();
        feature_langs.extend(
            retired
                .iter()
                .filter(|r| r.module.eq_ignore_ascii_case(&mod_lower))
                .map(|r| r.language),
        );
        for &language in &feature_langs {
            let dest = super::harness::path(root, feature, language);
            let matching: Vec<usize> = retired
                .iter()
                .enumerate()
                .filter(|(_, r)| {
                    r.language == language && r.module.eq_ignore_ascii_case(&mod_lower)
                })
                .map(|(r_idx, _)| r_idx)
                .collect();
            if let [only] = matching.as_slice() {
                if canonical_or_self(&retired[*only].path) == canonical_or_self(&dest) {
                    used_retired.insert(*only);
                } else if !exists_or_symlink(&dest) {
                    migrated.insert((idx, language), *only);
                    used_retired.insert(*only);
                }
            }
        }
    }
    if let Some((_, orphan)) = retired
        .iter()
        .enumerate()
        .find(|(idx, _)| !used_retired.contains(idx))
    {
        return Err(super::harness::orphan_harness_error(root, orphan));
    }
    let removals = used_retired
        .into_iter()
        .filter_map(|idx| {
            let src = &retired[idx];
            let unchanged_dest = features.iter().any(|feature| {
                feature.module.eq_ignore_ascii_case(&src.module)
                    && canonical_or_self(&super::harness::path(root, feature, src.language))
                        == canonical_or_self(&src.path)
            });
            (!unchanged_dest).then(|| src.path.clone())
        })
        .collect();
    Ok(RetiredPlan {
        retired,
        migrated,
        removals,
    })
}

fn plan_compile_outputs(
    root: &Path,
    features: &[FeatureSpec],
    siblings: &[SiblingIdentity],
    languages: &[InitLanguage],
    opts: &CompileOptions,
) -> Result<PlannedCompile, String> {
    let mut files = plan_wire_project(root, features)?;
    let sibling_modules: BTreeSet<String> = siblings
        .iter()
        .map(|sibling| sibling.module.to_ascii_lowercase())
        .collect();
    let retired_plan = plan_retired_harnesses(root, features, siblings, languages)?;
    let mut metadata_from = BTreeMap::new();
    for (idx, feature) in features.iter().enumerate() {
        files.extend(plan_spec(root, feature)?);
        let mod_lower = feature.module.to_ascii_lowercase();
        let mut feature_langs: BTreeSet<InitLanguage> = languages.iter().copied().collect();
        feature_langs.extend(super::harness::existing_active_languages(root, feature));
        if !sibling_modules.contains(&mod_lower) {
            feature_langs.extend(
                retired_plan
                    .retired
                    .iter()
                    .filter(|r| r.module.eq_ignore_ascii_case(&mod_lower))
                    .map(|r| r.language),
            );
        }
        for &language in &feature_langs {
            let migrated = retired_plan
                .migrated
                .get(&(idx, language))
                .map(|&r_idx| &retired_plan.retired[r_idx]);
            let planned = super::harness::plan_with_fallback(
                root,
                feature,
                language,
                opts.force_tests,
                migrated.map(|retired| retired.source.as_str()),
            )?;
            if let Some(retired) = migrated {
                metadata_from.insert(planned.0.clone(), retired.path.clone());
            }
            files.push(planned);
        }
    }
    let installation = (!opts.no_agents)
        .then(|| agents::plan_install(root))
        .transpose()?;
    Ok(PlannedCompile {
        files,
        removals: retired_plan.removals,
        installation,
        metadata_from,
    })
}

fn apply_planned_compile(planned: &PlannedCompile) -> Result<(), String> {
    ensure_writable_planned(planned)?;
    preflight_file_size_limit(planned_write_size(planned, std::iter::empty()))?;
    let mut tx = WriteTransaction::default();
    let res = apply_planned_compile_with_tx(&mut tx, planned);
    commit_or_rollback(tx, res)
}

/// Largest file a transaction writes: new contents, plus the staged copy or recovery backup of
/// each file it replaces, plus the retired harness a renumbered harness is staged from.
fn planned_write_size<'a>(
    planned: &'a PlannedCompile,
    extra: impl Iterator<Item = (&'a Path, &'a str)>,
) -> u64 {
    let migrated_sources = planned
        .metadata_from
        .iter()
        .filter(|(dest, _)| !exists_or_symlink(dest))
        .map(|(_, source)| fs::metadata(source).map_or(0, |meta| meta.len()));
    let installation = planned
        .installation
        .iter()
        .flat_map(agents::Installation::write_targets);
    let writes = planned
        .files
        .iter()
        .map(|(path, content)| (path.as_path(), content.as_str()));
    writes
        .chain(installation)
        .chain(extra)
        .filter(|(path, content)| fs::read(path).ok().as_deref() != Some(content.as_bytes()))
        .map(|(path, content)| {
            let existing = fs::metadata(path).map_or(0, |meta| meta.len());
            existing.max(content.len() as u64)
        })
        .chain(migrated_sources)
        .max()
        .unwrap_or(0)
}

/// Creates a directory under the system temp dir that did not exist before, so cleanup can never
/// remove a file this run did not create.
#[cfg(unix)]
fn create_owned_temp_dir(label: &str) -> Result<PathBuf, String> {
    let base = std::env::temp_dir();
    for idx in 0..1000 {
        let dir = base.join(format!("bluffproof-{label}-{}-{idx}", std::process::id()));
        match fs::create_dir(&dir) {
            Ok(()) => return Ok(dir),
            Err(err) if err.kind() == ErrorKind::AlreadyExists => {}
            Err(err) => return Err(format!("creating {}: {err}", dir.display())),
        }
    }
    Err(format!(
        "cannot create a private directory in {}",
        base.display()
    ))
}

// A write past RLIMIT_FSIZE raises SIGXFSZ, which kills the process before rollback can run.
// Probing in a child that ignores the signal turns the limit into an ordinary error up front.
#[cfg(unix)]
fn preflight_file_size_limit(max_bytes: u64) -> Result<(), String> {
    use std::process::Command;
    if max_bytes == 0 {
        return Ok(());
    }
    let Ok(limit) = Command::new("/bin/sh").args(["-c", "ulimit -f"]).output() else {
        return Ok(());
    };
    if !limit.status.success() || String::from_utf8_lossy(&limit.stdout).trim() == "unlimited" {
        return Ok(());
    }
    let dir = create_owned_temp_dir("fsize")?;
    let probe = dir.join("probe");
    let status = Command::new("/bin/sh")
        .args([
            "-c",
            "trap '' XFSZ; dd if=/dev/zero bs=1 count=1 seek=\"$1\" of=\"$2\" 2>/dev/null",
            "sh",
        ])
        .arg((max_bytes - 1).to_string())
        .arg(&probe)
        .status();
    let _ = fs::remove_file(&probe);
    let _ = fs::remove_dir(&dir);
    match status {
        Ok(status) if !status.success() => Err(format!(
            "the file size limit (ulimit -f) is below the {max_bytes} bytes this command writes; raise it and retry"
        )),
        _ => Ok(()),
    }
}

#[cfg(not(unix))]
fn preflight_file_size_limit(_max_bytes: u64) -> Result<(), String> {
    Ok(())
}

fn apply_planned_compile_with_tx(
    tx: &mut WriteTransaction,
    planned: &PlannedCompile,
) -> Result<(), String> {
    for (path, content) in &planned.files {
        match planned.metadata_from.get(path) {
            Some(template) if !exists_or_symlink(path) => {
                tx.create_dirs_for(path)?;
                tx.write_new_staged_from(path, content, Some(template))?;
            }
            _ => tx.write_if_changed(path, content)?,
        }
    }
    for path in &planned.removals {
        tx.remove_file(path)?;
    }
    if let Some(installation) = &planned.installation {
        tx.apply_installation(installation)?;
    }
    Ok(())
}

fn commit_or_rollback(mut tx: WriteTransaction, result: Result<(), String>) -> Result<(), String> {
    match result {
        Ok(()) => tx.commit(),
        Err(err) => {
            let rollback_errs = tx.rollback();
            if rollback_errs.is_empty() {
                Err(err)
            } else {
                Err(format!(
                    "{err}\nrollback incomplete:\n{}",
                    rollback_errs.join("\n")
                ))
            }
        }
    }
}

/// Every feature in `specs/` and every `OpenSpec` capability the config lists.
fn load_features(
    root: &Path,
    config_path: Option<&Path>,
) -> Result<(Vec<FeatureSpec>, super::openspec::Project), String> {
    let features = discover_features(root)?
        .iter()
        .map(|path| read_feature(path))
        .collect::<Result<Vec<_>, _>>()?;
    let project = super::openspec::load(root, config_path)?;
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
fn orphan_hint(root: &Path, err: String) -> String {
    if root.join("openspec").is_dir() || matches!(super::openspec::configured(root), Ok(Some(_))) {
        format!(
            "{err} An OpenSpec capability counts only while [openspec] capabilities in .bluffproof.toml lists it."
        )
    } else {
        err
    }
}

/// `OpenSpec` specs are selected in the config, so a path to one is a mistake worth naming.
fn reject_openspec_path(path: &Path) -> Result<(), String> {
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

/// The error of a stage of `compile`.
fn failed(code: Code) -> impl Fn(String) -> Failure {
    Failure::at(Stage::Compile, code)
}

/// The error of loading features, which also reads the configuration.
fn load_failure(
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

fn compile(root: &Path, opts: &CompileOptions) -> Result<Outcome, Failure> {
    let mut notes = Vec::new();
    let (features, siblings) = if opts.features.is_empty() {
        let (mut features, project) = load_features(root, None)
            .map_err(|err| load_failure(root, None, Stage::Compile)(err))?;
        notes = project.coverage.notes();
        features.extend(
            project
                .capabilities
                .into_iter()
                .map(|capability| capability.feature),
        );
        (features, Vec::new())
    } else {
        for path in &opts.features {
            ensure_regular_feature(path)
                .and_then(|()| reject_openspec_path(path))
                .map_err(failed(Code::Feature))?;
        }
        let features = opts
            .features
            .iter()
            .map(|path| read_feature(path))
            .collect::<Result<Vec<_>, _>>()
            .map_err(failed(Code::Feature))?;
        let siblings = load_siblings(root, &opts.features).map_err(failed(Code::Feature))?;
        (features, siblings)
    };
    let languages =
        super::harness::compile_languages(root, opts.language).map_err(failed(Code::Config))?;
    validate_feature_set(
        root,
        features
            .iter()
            .map(FeatureSpec::identity)
            .chain(siblings.iter().map(SiblingIdentity::identity)),
        &languages,
    )
    .map_err(failed(Code::Feature))?;

    let all_modules: BTreeSet<String> = features
        .iter()
        .map(|feature| feature.module.to_ascii_lowercase())
        .chain(
            siblings
                .iter()
                .map(|sibling| sibling.module.to_ascii_lowercase()),
        )
        .collect();
    let all_slugs: BTreeSet<&str> = features
        .iter()
        .map(|feature| feature.slug.as_str())
        .chain(siblings.iter().map(|sibling| sibling.slug.as_str()))
        .collect();
    check_orphan_marker_files(root, &all_modules, &features)
        .map_err(|err| failed(Code::OutOfSync)(orphan_hint(root, err)))?;
    for note in &notes {
        eprintln!("note: {note}");
    }

    if opts.check {
        check_entrypoint_imports(root, &root.join("formal/Specs"), &all_modules)
            .map_err(failed(Code::OutOfSync))?;
        for feature in &features {
            let source = check_generated(root, feature, None, opts.language)
                .map_err(failed(Code::OutOfSync))?;
            bdd_theorem_rules(&source, &feature.module, &feature.rules)
                .and_then(|matched| require_bdd_rule_coverage(&feature.rules, &matched))
                .map_err(|error| format!("{}: {error}", spec_path(root, feature).display()))
                .map_err(failed(Code::RuleMissing))?;
        }
        super::harness::check_no_orphan_harnesses(root, &all_slugs)
            .map_err(failed(Code::OutOfSync))?;
        let stale = placeholder::stale_edits(root, &features).map_err(failed(Code::Internal))?;
        return if stale.is_empty() {
            Ok(Outcome::default())
        } else {
            Err(failed(Code::StaleEdit)(stale.join("\n")))
        };
    }

    if features.is_empty() {
        let planned =
            plan_empty_compile(root, &all_slugs, opts).map_err(failed(Code::OutOfSync))?;
        let outcome = Outcome::planned(&planned, std::iter::empty());
        apply_planned_compile(&planned).map_err(failed(Code::Internal))?;
        return Ok(outcome);
    }
    let planned = plan_compile_outputs(root, &features, &siblings, &languages, opts)
        .map_err(failed(Code::OutOfSync))?;
    let mut outcome = Outcome::planned(&planned, std::iter::empty());
    outcome.notes = placeholder::kept_models(root, &features).map_err(failed(Code::Internal))?;
    outcome.openspec_notes = notes;
    apply_planned_compile(&planned).map_err(failed(Code::Internal))?;
    outcome
        .finish(root, &features)
        .map_err(failed(Code::Internal))?;
    Ok(outcome)
}

fn resolve_init_target(
    root: &Path,
    slug: Option<&str>,
    from: Option<&Path>,
) -> Result<(PathBuf, FeatureSpec, Option<String>), String> {
    let (path, created) = if let Some(path) = from {
        reject_openspec_path(path)?;
        let source = read_feature_source(path)?;
        let (stem, dialect) = super::dialect_and_stem(path);
        let feature = super::parse_feature_with_dialect(slug.or(stem), &source, dialect)
            .map_err(|err| format!("{}: {err}", path.display()))?;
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
        (destination, Some((feature, source)))
    } else {
        let slug = slug.ok_or("--bdd requires a slug or --name <slug>")?;
        let module = super::module_name(slug)?;
        let (classic, markdown) = feature_paths(root, slug);
        if exists_or_symlink(&classic) && exists_or_symlink(&markdown) {
            return Err(feature_path_conflict(&classic, &markdown));
        }
        if exists_or_symlink(&classic) {
            (classic, None)
        } else if exists_or_symlink(&markdown) {
            (markdown, None)
        } else {
            let source = format!(
                "`@slug({slug})`\n# Feature: {module}\n\n## Rule: The result equals the input value\n\n### Scenario: Identity round trip\n\n- Given value is 3\n- When the input is evaluated\n- Then result is 3\n"
            );
            let feature =
                super::parse_feature_with_dialect(Some(slug), &source, Dialect::Markdown)?;
            (markdown, Some((feature, source)))
        }
    };
    let (feature, pending_write) = if let Some((feature, source)) = created {
        let mut pending = Some(source);
        if exists_or_symlink(&path) {
            ensure_regular_feature(&path)?;
            let existing = read_feature_source(&path)?;
            if from.is_some() && pending.as_ref() != Some(&existing) {
                return Err(format!(
                    "refusing to overwrite existing feature {}.",
                    path.display()
                ));
            }
            pending = None;
        }
        (feature, pending)
    } else {
        ensure_regular_feature(&path)?;
        (read_feature(&path)?, None)
    };
    Ok((path, feature, pending_write))
}

pub(crate) fn init_bdd(
    root: &Path,
    slug: Option<&str>,
    from: Option<&Path>,
    opts: &CompileOptions,
) -> Result<Outcome, Failure> {
    let manifest_missing = !["Cargo.toml", "package.json", "pyproject.toml"]
        .iter()
        .any(|name| root.join(name).is_file());
    let (path, feature, pending_write) =
        resolve_init_target(root, slug, from).map_err(failed(Code::Feature))?;
    let siblings =
        load_siblings(root, std::slice::from_ref(&path)).map_err(failed(Code::Feature))?;
    let languages =
        super::harness::compile_languages(root, opts.language).map_err(failed(Code::Config))?;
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
    let project_files = if manifest_missing {
        plan_init_test_project(
            root,
            &feature.slug,
            opts.language.unwrap_or(InitLanguage::Rust),
        )
        .map_err(failed(Code::Internal))?
    } else {
        Vec::new()
    };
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
    apply_init_write_plan(&path, pending_write, project_files, &planned)
        .map_err(failed(Code::Internal))?;
    outcome
        .finish(root, std::slice::from_ref(&feature))
        .map_err(failed(Code::Internal))?;
    Ok(outcome)
}

fn apply_init_write_plan(
    path: &Path,
    pending_write: Option<String>,
    project_files: Vec<(PathBuf, String)>,
    planned: &PlannedCompile,
) -> Result<(), String> {
    if pending_write.is_some() && !exists_or_symlink(path) {
        ensure_writable_target(path)?;
    }
    for (file, _) in &project_files {
        if !exists_or_symlink(file) {
            ensure_writable_target(file)?;
        }
    }
    ensure_writable_planned(planned)?;
    let extra = pending_write
        .as_deref()
        .map(|source| (path, source))
        .into_iter()
        .chain(
            project_files
                .iter()
                .map(|(file, content)| (file.as_path(), content.as_str())),
        );
    preflight_file_size_limit(planned_write_size(planned, extra))?;
    let mut tx = WriteTransaction::default();
    let result = (|| -> Result<(), String> {
        if let Some(source) = pending_write {
            tx.write_new(path, &source)?;
        }
        for (file, content) in project_files {
            tx.write_new(&file, &content)?;
        }
        apply_planned_compile_with_tx(&mut tx, planned)
    })();
    commit_or_rollback(tx, result)
}

fn ensure_writable_planned(planned: &PlannedCompile) -> Result<(), String> {
    for (path, content) in &planned.files {
        if read_optional(path)?.as_deref() != Some(content.as_str()) {
            ensure_writable_target(path)?;
        }
    }
    for path in &planned.removals {
        if exists_or_symlink(path) {
            ensure_writable_removable(path)?;
        }
    }
    if let Some(installation) = &planned.installation {
        for (path, content) in installation.write_targets() {
            if read_optional(path)?.as_deref() != Some(content) {
                ensure_writable_target(path)?;
            }
        }
        if let Some(wrapper) = installation.wrapper_chmod_target()
            && !exists_or_symlink(wrapper)
        {
            ensure_writable_parent(wrapper)?;
        }
    }
    Ok(())
}

fn ensure_writable_removable(path: &Path) -> Result<(), String> {
    ensure_writable_parent(path)?;
    match fs::symlink_metadata(path) {
        Ok(meta) if meta.file_type().is_symlink() || !meta.is_file() => {
            Err(format!("{} is not a regular file", path.display()))
        }
        Ok(_) => Ok(()),
        Err(err) if err.kind() == ErrorKind::NotFound => Ok(()),
        Err(err) => Err(format!("checking {}: {err}", path.display())),
    }
}

fn ensure_writable_target(path: &Path) -> Result<(), String> {
    match fs::symlink_metadata(path) {
        Ok(meta) => {
            if meta.file_type().is_symlink() || !meta.is_file() {
                return Err(format!("{} is not a regular file", path.display()));
            }
            fs::OpenOptions::new()
                .write(true)
                .open(path)
                .map(|_| ())
                .map_err(|err| format!("writing {}: {err}", path.display()))
        }
        Err(err) if err.kind() == ErrorKind::NotFound => ensure_writable_parent(path),
        Err(err) => Err(format!("checking {}: {err}", path.display())),
    }
}

struct FileBackup {
    path: PathBuf,
    bytes: Vec<u8>,
    recovery: PathBuf,
    #[cfg(unix)]
    permissions: fs::Permissions,
}

enum RollbackOp {
    Created(PathBuf),
    InPlaceBackup(FileBackup),
    StagedReplace {
        target: PathBuf,
        staged: PathBuf,
    },
    StagedRemoval {
        original: PathBuf,
        staged: PathBuf,
    },
    #[cfg(unix)]
    Chmod {
        path: PathBuf,
        permissions: fs::Permissions,
    },
}

#[derive(Default)]
struct WriteTransaction {
    seen: BTreeSet<PathBuf>,
    created_dirs: Vec<PathBuf>,
    ops: Vec<RollbackOp>,
    stage_counter: usize,
    committed: bool,
}

fn write_temp_file_raw(temp: &Path, bytes: &[u8]) -> Result<(), std::io::Error> {
    let mut file = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(temp)?;
    if let Err(err) = file.write_all(bytes).and_then(|()| file.flush()) {
        let _ = fs::remove_file(temp);
        return Err(err);
    }
    Ok(())
}

/// Refuses to replace a file that carries an access control list: the staged copy keeps mode
/// and extended attributes, but not every platform carries the ACL over, and a silent loss of
/// access rules is worse than an error.
fn refuse_acl(path: &Path) -> Result<(), String> {
    match has_acl(path) {
        Ok(false) => Ok(()),
        Ok(true) => Err(format!(
            "{} has an access control list, which regenerating it could drop. Remove the ACL, run the command again, then restore it.",
            path.display()
        )),
        Err(err) => Err(format!(
            "cannot tell whether {} has an access control list ({err}), so it is left unchanged. Make it readable, then run the command again.",
            path.display()
        )),
    }
}

#[cfg(all(unix, not(target_os = "linux")))]
fn ls_output(program: &str, flags: &str, path: &Path) -> Result<Vec<u8>, String> {
    let out = std::process::Command::new(program)
        .arg(flags)
        .arg(path)
        .output()
        .map_err(|err| format!("running {program}: {err}"))?;
    if !out.status.success() {
        return Err(format!(
            "{program} {flags} failed: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    Ok(out.stdout)
}

#[cfg(target_os = "macos")]
fn has_acl(path: &Path) -> Result<bool, String> {
    // `ls -lde` prints one line for the file and one more per ACL entry.
    let out = ls_output("/bin/ls", "-lde", path)?;
    Ok(out.split(|&b| b == b'\n').filter(|l| !l.is_empty()).count() > 1)
}

// uutils `ls`, the default on Ubuntu 26.04, marks any extended attribute with `+`, so Linux
// reads the attribute names the kernel stores ACLs under instead.
#[cfg(target_os = "linux")]
fn has_acl(path: &Path) -> Result<bool, String> {
    const ACL_NAMES: [&[u8]; 4] = [
        b"system.posix_acl_access",
        b"system.posix_acl_default",
        b"system.nfs4_acl",
        b"system.richacl",
    ];
    let file = fs::File::open(path).map_err(|err| err.to_string())?;
    match xattr_names(&file) {
        Ok(names) => Ok(names
            .split(|&byte| byte == 0)
            .any(|name| ACL_NAMES.contains(&name))),
        Err(rustix::io::Errno::NOTSUP) => Ok(false),
        Err(err) => Err(err.to_string()),
    }
}

#[cfg(all(unix, not(any(target_os = "macos", target_os = "linux"))))]
fn has_acl(path: &Path) -> Result<bool, String> {
    // `ls -ld` marks a file with an ACL by a `+` after the mode bits.
    let out = ls_output("ls", "-ld", path)?;
    match out.get(10) {
        Some(&mark) => Ok(mark == b'+'),
        None => Err("ls -ld printed no mode string".to_owned()),
    }
}

#[cfg(not(unix))]
fn has_acl(_path: &Path) -> Result<bool, String> {
    Ok(false)
}

/// Creates a fresh `.bluffproof-tx-*` file beside `target`. `create_new` fails on any existing
/// entry, a symlink included, so a name another process took in the meantime is skipped rather
/// than written through.
fn create_staged_file(
    target: &Path,
    counter: &mut usize,
) -> Result<(PathBuf, fs::File), std::io::Error> {
    let mut options = fs::OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt;
        // Without FILE_SHARE_DELETE nobody can rename or delete the staged name while this
        // handle is open, so it cannot be swapped for a link or junction during the fill.
        const FILE_SHARE_READ: u32 = 0x1;
        options.share_mode(FILE_SHARE_READ);
    }
    loop {
        let candidate = staged_name(target, counter);
        match options.open(&candidate) {
            Ok(file) => return Ok((candidate, file)),
            Err(err) if err.kind() == ErrorKind::AlreadyExists => {}
            Err(err) => return Err(err),
        }
    }
}

/// Renames `from` to `to` in one call that fails with `AlreadyExists` when `to` exists, so a file
/// another process put there is never replaced.
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn rename_no_replace(from: &Path, to: &Path) -> std::io::Result<()> {
    use rustix::fs::{CWD, RenameFlags, renameat_with};
    renameat_with(CWD, from, CWD, to, RenameFlags::NOREPLACE)
        .map_err(|err| no_replace_rename_error(from, err))
}

/// `renameat2` answers `EINVAL` on a file system without `RENAME_NOREPLACE` (`ENOSYS` on an old
/// kernel), `renameatx_np` answers `ENOTSUP`. The named error is `Unsupported`, never
/// `AlreadyExists`, which the caller retries with the next name.
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn no_replace_rename_error(from: &Path, err: rustix::io::Errno) -> std::io::Error {
    use rustix::io::Errno;
    match err {
        Errno::INVAL | Errno::NOTSUP | Errno::NOSYS => no_replace_rename_unsupported(from, err),
        other => other.into(),
    }
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
fn rename_no_replace(from: &Path, _to: &Path) -> std::io::Result<()> {
    Err(no_replace_rename_unsupported(
        from,
        "not available on this platform",
    ))
}

fn no_replace_rename_unsupported(from: &Path, cause: impl std::fmt::Display) -> std::io::Error {
    std::io::Error::new(
        ErrorKind::Unsupported,
        format!(
            "a hard link to {} failed and the file system has no rename that refuses to replace an existing name ({cause}), so the file is left unchanged. Move the project to a file system with hard links, then run the command again.",
            from.display()
        ),
    )
}

fn staged_name(target: &Path, counter: &mut usize) -> PathBuf {
    let parent = target.parent().unwrap_or_else(|| Path::new("."));
    let name = parent.join(format!(".bluffproof-tx-{}-{counter}", std::process::id()));
    *counter += 1;
    name
}

fn stage_new(target: &Path, counter: &mut usize, source: &str) -> Result<PathBuf, std::io::Error> {
    let (staged, mut file) = create_staged_file(target, counter)?;
    if let Err(err) = file
        .write_all(source.as_bytes())
        .and_then(|()| file.flush())
    {
        // Windows refuses to delete a name while a handle without FILE_SHARE_DELETE is open.
        drop(file);
        let _ = fs::remove_file(&staged);
        return Err(err);
    }
    Ok(staged)
}

/// Stages `source` beside `target` with the mode and extended attributes of `original`, which a
/// plain new file would drop.
fn stage_replacement(
    original: &Path,
    target: &Path,
    counter: &mut usize,
    source: &str,
    meta: &fs::Metadata,
) -> Result<PathBuf, std::io::Error> {
    let (staged, file) = create_staged_file(target, counter)?;
    if let Err(err) = fill_replacement(original, &staged, file, source, meta, || {}) {
        let _ = fs::remove_file(&staged);
        return Err(err);
    }
    Ok(staged)
}

/// Fills the staged file only through `file`, the handle `create_new` returned, and carries the
/// mode and extended attributes of `original` over descriptors. Nothing reopens the staged path,
/// so a symlink swapped in there is never followed. ACLs are not copied: every caller refuses a
/// file with an ACL first (`refuse_acl`).
#[cfg(unix)]
fn fill_replacement(
    original: &Path,
    staged: &Path,
    mut file: fs::File,
    source: &str,
    meta: &fs::Metadata,
    created: impl FnOnce(),
) -> Result<(), std::io::Error> {
    use std::os::unix::fs::PermissionsExt;
    created();
    // Narrow the umask default to the original mode before the new contents land, keeping
    // owner write until the attributes are copied.
    let mut writable = meta.permissions();
    writable.set_mode(writable.mode() | 0o200);
    file.set_permissions(writable)?;
    file.write_all(source.as_bytes())?;
    file.flush()?;
    copy_xattrs(original, &file)?;
    file.set_permissions(meta.permissions())?;
    ensure_staged_identity(staged, &file)
}

/// Fails with `ErrorKind::Other`, never `PermissionDenied`, so a swapped staged path stops the
/// transaction instead of falling back to an in-place write.
#[cfg(unix)]
fn ensure_staged_identity(staged: &Path, file: &fs::File) -> Result<(), std::io::Error> {
    use std::os::unix::fs::MetadataExt;
    let held = file.metadata()?;
    let on_disk = match fs::symlink_metadata(staged) {
        Ok(meta) => Some(meta),
        Err(err) if err.kind() == ErrorKind::NotFound => None,
        Err(err) => return Err(err),
    };
    if on_disk.is_some_and(|meta| {
        meta.file_type().is_file() && meta.dev() == held.dev() && meta.ino() == held.ino()
    }) {
        return Ok(());
    }
    Err(staged_replaced(staged))
}

fn staged_replaced(staged: &Path) -> std::io::Error {
    std::io::Error::other(format!(
        "staged file {} was replaced while it was being written, so the write stops. Check for another process writing in {}, then run the command again.",
        staged.display(),
        staged.parent().unwrap_or_else(|| Path::new(".")).display()
    ))
}

/// Fills the staged file only through `file`, the handle `create_new` returned, and carries the
/// permissions of `original` through that handle. std documents only the read-only bit of
/// Windows permissions, so that is the only attribute this relies on carrying. Its
/// `set_permissions` happens to write back the whole attribute word `metadata` read, so hidden,
/// system and archive usually follow, but nothing checks that. The ACL, compression, encryption
/// and alternate data streams of `original` are not carried. Nothing reopens the staged path for
/// writing, so a link or junction placed there is never followed.
#[cfg(not(unix))]
fn fill_replacement(
    _original: &Path,
    staged: &Path,
    mut file: fs::File,
    source: &str,
    meta: &fs::Metadata,
    created: impl FnOnce(),
) -> Result<(), std::io::Error> {
    created();
    file.write_all(source.as_bytes())?;
    file.flush()?;
    ensure_staged_identity(staged, &file)?;
    file.set_permissions(meta.permissions())
}

/// Fails with `ErrorKind::Other`, never `PermissionDenied`, so a swapped staged path stops the
/// transaction instead of falling back to an in-place write. On Windows the swap itself is
/// prevented by the share mode `create_staged_file` opens with. `MetadataExt::file_index` is
/// still unstable, so this check compares only creation time and size, as a second line.
#[cfg(not(unix))]
fn ensure_staged_identity(staged: &Path, file: &fs::File) -> Result<(), std::io::Error> {
    let held = file.metadata()?;
    // On Windows `symlink_metadata` opens with FILE_FLAG_OPEN_REPARSE_POINT, so a link or
    // junction at the staged name is reported as itself, not followed.
    let on_disk = match fs::symlink_metadata(staged) {
        Ok(meta) => Some(meta),
        Err(err) if err.kind() == ErrorKind::NotFound => None,
        Err(err) => return Err(err),
    };
    if on_disk.is_some_and(|meta| same_staged_file(&meta, &held)) {
        return Ok(());
    }
    Err(staged_replaced(staged))
}

#[cfg(windows)]
fn same_staged_file(on_disk: &fs::Metadata, held: &fs::Metadata) -> bool {
    use std::os::windows::fs::MetadataExt;
    const FILE_ATTRIBUTE_REPARSE_POINT: u32 = 0x400;
    on_disk.file_type().is_file()
        && on_disk.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT == 0
        && on_disk.file_size() == held.file_size()
        && on_disk.creation_time() == held.creation_time()
}

#[cfg(not(any(unix, windows)))]
fn same_staged_file(on_disk: &fs::Metadata, held: &fs::Metadata) -> bool {
    on_disk.file_type().is_file()
        && on_disk.len() == held.len()
        && matches!((on_disk.created(), held.created()), (Ok(a), Ok(b)) if a == b)
}

/// Copies every extended attribute of `original` to `staged`. An attribute that cannot be set is
/// tolerated only when `staged` already holds the same value (as `security.selinux` often does).
/// Failures are `ErrorKind::Other`, so a refused attribute never falls back to an in-place write.
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn copy_xattrs(original: &Path, staged: &fs::File) -> Result<(), std::io::Error> {
    use rustix::fs::{XattrFlags, fsetxattr};
    let refuse = |what: String| std::io::Error::other(format!("{}: {what}", original.display()));
    let source = fs::File::open(original)?;
    let names = match xattr_names(&source) {
        Ok(names) => names,
        Err(rustix::io::Errno::NOTSUP) => return Ok(()),
        Err(err) => {
            return Err(refuse(format!(
                "cannot list its extended attributes ({err})"
            )));
        }
    };
    for name in names.split(|&b| b == 0).filter(|name| !name.is_empty()) {
        let label = String::from_utf8_lossy(name);
        let value = xattr_value(&source, name)
            .map_err(|err| refuse(format!("cannot read extended attribute {label} ({err})")))?;
        if let Err(err) = fsetxattr(staged, name, &value, XattrFlags::empty())
            && xattr_value(staged, name).ok().as_deref() != Some(value.as_slice())
        {
            return Err(refuse(format!(
                "extended attribute {label} cannot be copied to the regenerated file ({err}). Remove the attribute, run the command again, then restore it."
            )));
        }
    }
    Ok(())
}

// rustix has no extended attribute calls on the other Unix systems, and `fs::copy` never carried
// them there either.
#[cfg(all(unix, not(any(target_os = "linux", target_os = "macos"))))]
fn copy_xattrs(_original: &Path, _staged: &fs::File) -> Result<(), std::io::Error> {
    Ok(())
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn xattr_names(file: &fs::File) -> rustix::io::Result<Vec<u8>> {
    loop {
        let mut names = vec![0; rustix::fs::flistxattr_query(file)?];
        match rustix::fs::flistxattr(file, &mut names[..]) {
            Ok(len) => {
                names.truncate(len);
                return Ok(names);
            }
            Err(rustix::io::Errno::RANGE) => {}
            Err(err) => return Err(err),
        }
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn xattr_value(file: &fs::File, name: &[u8]) -> rustix::io::Result<Vec<u8>> {
    loop {
        let mut value = vec![0; rustix::fs::fgetxattr_query(file, name)?];
        match rustix::fs::fgetxattr(file, name, &mut value[..]) {
            Ok(len) => {
                value.truncate(len);
                return Ok(value);
            }
            Err(rustix::io::Errno::RANGE) => {}
            Err(err) => return Err(err),
        }
    }
}

fn rollback_single_op(op: RollbackOp) -> Result<(), String> {
    match op {
        RollbackOp::Created(path) => match fs::remove_file(&path) {
            Ok(()) => Ok(()),
            Err(err) if err.kind() == ErrorKind::NotFound => Ok(()),
            Err(err) => Err(format!("removing {}: {err}", path.display())),
        },
        RollbackOp::StagedReplace { target, staged }
        | RollbackOp::StagedRemoval {
            original: target,
            staged,
        } => fs::rename(&staged, &target).map_err(|err| {
            format!(
                "restoring {} from retained backup {}: {err}",
                target.display(),
                staged.display()
            )
        }),
        RollbackOp::InPlaceBackup(backup) => {
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                if backup.permissions.readonly() {
                    let mut writable = backup.permissions.clone();
                    writable.set_mode(writable.mode() | 0o200);
                    if let Err(err) = fs::set_permissions(&backup.path, writable) {
                        return Err(format!(
                            "restoring {} (backup preserved at {}): {err}",
                            backup.path.display(),
                            backup.recovery.display()
                        ));
                    }
                }
            }
            // Overwrite before truncating so a restore that fails on its first write leaves the
            // file as it was rather than empty.
            let restored = fs::OpenOptions::new()
                .write(true)
                .open(&backup.path)
                .and_then(|mut file| {
                    file.write_all(&backup.bytes)?;
                    file.set_len(backup.bytes.len() as u64)?;
                    file.flush()
                });
            if let Err(err) = restored {
                return Err(format!(
                    "restoring {} (backup preserved at {}): {err}",
                    backup.path.display(),
                    backup.recovery.display()
                ));
            }
            #[cfg(unix)]
            if let Err(err) = fs::set_permissions(&backup.path, backup.permissions) {
                return Err(format!(
                    "restoring permissions on {}: {err}",
                    backup.path.display()
                ));
            }
            let _ = fs::remove_file(&backup.recovery);
            Ok(())
        }
        #[cfg(unix)]
        RollbackOp::Chmod { path, permissions } => fs::set_permissions(&path, permissions)
            .map_err(|err| format!("restoring permissions on {}: {err}", path.display())),
    }
}

impl Drop for WriteTransaction {
    fn drop(&mut self) {
        if self.committed {
            return;
        }
        for err in self.rollback() {
            eprintln!("warning: rollback failed: {err}");
        }
    }
}

impl WriteTransaction {
    fn rollback(&mut self) -> Vec<String> {
        let mut errs = Vec::new();
        for op in self.ops.drain(..).rev() {
            if let Err(err) = rollback_single_op(op) {
                errs.push(err);
            }
        }
        for dir in self.created_dirs.drain(..).rev() {
            let _ = fs::remove_dir(&dir);
        }
        errs
    }

    fn next_recovery_path(&mut self, label: &str) -> PathBuf {
        let dir = std::env::temp_dir();
        let pid = std::process::id();
        loop {
            let idx = self.stage_counter;
            self.stage_counter += 1;
            let candidate = dir.join(format!("bluffproof-{label}-{pid}-{idx}.bak"));
            if !exists_or_symlink(&candidate) {
                return candidate;
            }
        }
    }

    fn create_dirs_for(&mut self, path: &Path) -> Result<(), String> {
        let Some(parent) = path.parent() else {
            return Ok(());
        };
        let mut missing = Vec::new();
        let mut cur = parent;
        while !cur.as_os_str().is_empty() && !cur.exists() {
            missing.push(cur.to_path_buf());
            let Some(next) = cur.parent() else {
                break;
            };
            cur = next;
        }
        for dir in missing.into_iter().rev() {
            fs::create_dir(&dir).map_err(|err| format!("creating {}: {err}", dir.display()))?;
            self.created_dirs.push(dir);
        }
        Ok(())
    }

    fn write_new_staged(&mut self, path: &Path, source: &str) -> Result<(), String> {
        self.write_new_staged_from(path, source, None)
    }

    fn write_new_staged_from(
        &mut self,
        path: &Path,
        source: &str,
        template: Option<&Path>,
    ) -> Result<(), String> {
        let temp_new = if let Some(template) = template {
            refuse_acl(template)?;
            let meta = fs::metadata(template)
                .map_err(|err| format!("reading {}: {err}", template.display()))?;
            stage_replacement(template, path, &mut self.stage_counter, source, &meta)
        } else {
            stage_new(path, &mut self.stage_counter, source)
        }
        .map_err(|err| format!("writing {}: {err}", path.display()))?;
        if let Err(err) = fs::rename(&temp_new, path) {
            let _ = fs::remove_file(&temp_new);
            return Err(format!("writing {}: {err}", path.display()));
        }
        if self.seen.insert(path.to_path_buf()) {
            self.ops.push(RollbackOp::Created(path.to_path_buf()));
        }
        Ok(())
    }

    fn write_new(&mut self, path: &Path, source: &str) -> Result<bool, String> {
        if exists_or_symlink(path) {
            return Ok(false);
        }
        self.create_dirs_for(path)?;
        self.write_new_staged(path, source)?;
        Ok(true)
    }

    fn write_in_place_fallback(
        &mut self,
        path: &Path,
        source: &str,
        meta: &fs::Metadata,
    ) -> Result<(), String> {
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            if meta.nlink() > 1 {
                return Err(format!(
                    "{} has other hard links and its directory is not writable, so it cannot be replaced without changing them. Make the directory writable or remove the extra links.",
                    path.display()
                ));
            }
        }
        let orig_bytes =
            fs::read(path).map_err(|err| format!("reading {}: {err}", path.display()))?;
        let recovery = self.next_recovery_path("recovery");
        write_temp_file_raw(&recovery, &orig_bytes)
            .map_err(|err| format!("writing {}: {err}", path.display()))?;
        if source.len() > orig_bytes.len() {
            let probe = self.next_recovery_path("probe");
            let probe_res = write_temp_file_raw(&probe, source.as_bytes());
            let _ = fs::remove_file(&probe);
            if let Err(err) = probe_res {
                let _ = fs::remove_file(&recovery);
                return Err(format!("writing {}: {err}", path.display()));
            }
        }
        let mut file = match fs::OpenOptions::new().write(true).open(path) {
            Ok(file) => file,
            Err(err) => {
                let _ = fs::remove_file(&recovery);
                return Err(format!("writing {}: {err}", path.display()));
            }
        };
        // Register the backup before the first byte changes so rollback restores the original,
        // and keeps the recovery copy whenever that restore fails.
        if self.seen.insert(path.to_path_buf()) {
            self.ops.push(RollbackOp::InPlaceBackup(FileBackup {
                path: path.to_path_buf(),
                bytes: orig_bytes,
                recovery,
                #[cfg(unix)]
                permissions: meta.permissions(),
            }));
        } else {
            let _ = fs::remove_file(&recovery);
        }
        #[cfg(not(unix))]
        let _ = meta;
        file.write_all(source.as_bytes())
            .and_then(|()| file.set_len(source.len() as u64))
            .and_then(|()| file.flush())
            .map_err(|err| format!("writing {}: {err}", path.display()))
    }

    fn write_if_changed(&mut self, path: &Path, source: &str) -> Result<(), String> {
        if read_optional(path)?.as_deref() == Some(source) {
            return Ok(());
        }
        self.create_dirs_for(path)?;
        let meta = match fs::symlink_metadata(path) {
            Ok(meta) => meta,
            Err(err) if err.kind() == ErrorKind::NotFound => {
                return self.write_new_staged(path, source);
            }
            Err(err) => return Err(format!("checking {}: {err}", path.display())),
        };
        if meta.file_type().is_symlink() || !meta.is_file() {
            return Err(format!("{} is not a regular file", path.display()));
        }
        refuse_acl(path)?;
        let temp_new = match stage_replacement(path, path, &mut self.stage_counter, source, &meta) {
            Ok(staged) => staged,
            Err(err) if err.kind() == ErrorKind::PermissionDenied => {
                return self.write_in_place_fallback(path, source, &meta);
            }
            Err(err) => return Err(format!("writing {}: {err}", path.display())),
        };
        let staged_orig = if self.seen.insert(path.to_path_buf()) {
            match self.backup_original_with(
                path,
                |from, to| fs::hard_link(from, to),
                rename_no_replace,
            ) {
                Ok(staged) => Some(staged),
                Err(err) => {
                    let _ = fs::remove_file(&temp_new);
                    self.seen.remove(path);
                    return Err(format!("backing up {}: {err}", path.display()));
                }
            }
        } else {
            None
        };
        if let Err(err) = fs::rename(&temp_new, path) {
            let _ = fs::remove_file(&temp_new);
            if let Some((staged, hardlinked)) = staged_orig {
                if hardlinked {
                    let _ = fs::remove_file(&staged);
                } else {
                    let _ = fs::rename(&staged, path);
                }
                self.seen.remove(path);
            }
            return Err(format!("writing {}: {err}", path.display()));
        }
        if let Some((staged, _)) = staged_orig {
            self.ops.push(RollbackOp::StagedReplace {
                target: path.to_path_buf(),
                staged,
            });
        }
        Ok(())
    }

    /// Links `path` to a fresh `.bluffproof-tx-*` name beside it, and reports whether it was
    /// linked (`path` stays) or moved. `hard_link` never replaces an entry, so a name another
    /// process took is skipped. Without hard links, `path` is moved with a rename that refuses an
    /// existing name, and a taken name is skipped the same way. Where no such rename exists the
    /// backup fails, never falling back to a rename that could replace another file.
    fn backup_original_with(
        &mut self,
        path: &Path,
        link: impl Fn(&Path, &Path) -> std::io::Result<()>,
        rename: impl Fn(&Path, &Path) -> std::io::Result<()>,
    ) -> std::io::Result<(PathBuf, bool)> {
        loop {
            let candidate = staged_name(path, &mut self.stage_counter);
            match link(path, &candidate) {
                Ok(()) => return Ok((candidate, true)),
                Err(err) if err.kind() == ErrorKind::AlreadyExists => {}
                Err(_) => break,
            }
        }
        loop {
            let candidate = staged_name(path, &mut self.stage_counter);
            match rename(path, &candidate) {
                Ok(()) => return Ok((candidate, false)),
                Err(err) if err.kind() == ErrorKind::AlreadyExists => {}
                Err(err) => return Err(err),
            }
        }
    }

    fn remove_file(&mut self, path: &Path) -> Result<(), String> {
        if !exists_or_symlink(path) {
            return Ok(());
        }
        let meta = fs::symlink_metadata(path)
            .map_err(|err| format!("checking {}: {err}", path.display()))?;
        if meta.file_type().is_symlink() || !meta.is_file() {
            return Err(format!("{} is not a regular file", path.display()));
        }
        // Stage retired files under a same-directory name that keeps the inode, so rollback
        // preserves hard links and xattrs.
        let (staged, linked) = self
            .backup_original_with(path, |from, to| fs::hard_link(from, to), rename_no_replace)
            .map_err(|err| format!("removing {}: {err}", path.display()))?;
        if linked && let Err(err) = fs::remove_file(path) {
            let _ = fs::remove_file(&staged);
            return Err(format!("removing {}: {err}", path.display()));
        }
        self.ops.push(RollbackOp::StagedRemoval {
            original: path.to_path_buf(),
            staged,
        });
        Ok(())
    }

    fn apply_installation(&mut self, installation: &agents::Installation) -> Result<(), String> {
        for (path, content) in installation.write_targets() {
            self.write_if_changed(path, content)?;
        }
        #[cfg(unix)]
        if let Some(wrapper) = installation.wrapper_chmod_target() {
            use std::os::unix::fs::PermissionsExt;
            let meta = fs::symlink_metadata(wrapper)
                .map_err(|err| format!("checking {}: {err}", wrapper.display()))?;
            if meta.file_type().is_symlink() || !meta.is_file() {
                return Err(format!("{} is not a regular file", wrapper.display()));
            }
            self.ops.push(RollbackOp::Chmod {
                path: wrapper.to_path_buf(),
                permissions: meta.permissions(),
            });
            fs::set_permissions(wrapper, fs::Permissions::from_mode(0o755))
                .map_err(|err| format!("setting permissions on {}: {err}", wrapper.display()))?;
        }
        Ok(())
    }

    /// Keeps every change. A staged backup that cannot be removed is reported as an error, with
    /// its path, so the run does not exit 0 while leaving a stray copy behind.
    fn commit(mut self) -> Result<(), String> {
        self.committed = true;
        let mut retained = Vec::new();
        for op in self.ops.drain(..) {
            let cleanup_path = match op {
                RollbackOp::StagedRemoval { staged, .. }
                | RollbackOp::StagedReplace { staged, .. } => Some(staged),
                RollbackOp::InPlaceBackup(backup) => Some(backup.recovery),
                RollbackOp::Created(_) => None,
                #[cfg(unix)]
                RollbackOp::Chmod { .. } => None,
            };
            if let Some(staged) = cleanup_path
                && let Err(err) = fs::remove_file(&staged)
            {
                retained.push(format!("{}: {err}", staged.display()));
            }
        }
        if retained.is_empty() {
            Ok(())
        } else {
            Err(format!(
                "changes committed, but these staged backups could not be removed:\n{}",
                retained.join("\n")
            ))
        }
    }
}

fn ensure_writable_parent(path: &Path) -> Result<(), String> {
    let mut probe_dir = None;
    for ancestor in path.ancestors().skip(1) {
        if ancestor.as_os_str().is_empty() {
            break;
        }
        match fs::symlink_metadata(ancestor) {
            Ok(_) => match fs::metadata(ancestor) {
                Ok(meta) if meta.is_dir() => {
                    probe_dir.get_or_insert(ancestor);
                }
                Ok(_) => {
                    return Err(format!(
                        "cannot create {}: {} is not a directory",
                        path.display(),
                        ancestor.display()
                    ));
                }
                Err(err) => return Err(format!("checking {}: {err}", ancestor.display())),
            },
            Err(err) if err.kind() == ErrorKind::NotFound => {}
            Err(err) => return Err(format!("checking {}: {err}", ancestor.display())),
        }
    }
    match probe_dir {
        Some(dir) => probe_writable(dir, |probe| fs::remove_file(probe)),
        None => Ok(()),
    }
}

fn probe_writable(dir: &Path, remove: impl Fn(&Path) -> std::io::Result<()>) -> Result<(), String> {
    let mut attempt = 0usize;
    loop {
        let probe = dir.join(format!(
            ".bluffproof-write-probe-{}-{attempt}",
            std::process::id()
        ));
        match fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&probe)
        {
            Ok(_) => {
                return remove(&probe).map_err(|err| {
                    format!(
                        "could not remove the write probe {}: {err}",
                        probe.display()
                    )
                });
            }
            Err(err) if err.kind() == ErrorKind::AlreadyExists => attempt += 1,
            Err(err) => {
                return Err(format!(
                    "directory {} is not writable: {err}",
                    dir.display()
                ));
            }
        }
    }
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

fn plan_init_test_project(
    root: &Path,
    slug: &str,
    language: InitLanguage,
) -> Result<Vec<(PathBuf, String)>, String> {
    let name = format!("bdd-{slug}");
    let planned = match language {
        InitLanguage::Rust => {
            let mut list = vec![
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
                Err(err) if err.kind() == ErrorKind::NotFound => list.push((lib, String::new())),
                Err(err) => return Err(format!("checking {}: {err}", lib.display())),
            }
            list
        }
        InitLanguage::TypeScript => vec![(
            root.join("package.json"),
            format!("{{\"name\":\"{name}\",\"private\":true,\"type\":\"module\"}}\n"),
        )],
        InitLanguage::Python => vec![(
            root.join("pyproject.toml"),
            format!("[project]\nname = \"{name}\"\nversion = \"0.1.0\"\n"),
        )],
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

pub(crate) fn exists_or_symlink(path: &Path) -> bool {
    fs::symlink_metadata(path).is_ok()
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
        state => match super::openspec::configured(root) {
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
        if super::feature_stem(&path).is_none() {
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
    match super::openspec::identities(root) {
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
        let path = entry.path();
        if super::feature_stem(&path).is_none() {
            continue;
        }
        if ensure_regular_feature(&path).is_err() {
            return true;
        }
        match load_sibling_identity(&path) {
            Ok(Some(identity)) if identity.module.eq_ignore_ascii_case(stem) => return true,
            Ok(Some(_)) => {}
            Ok(None) => {
                if super::dialect_and_stem(&path)
                    .0
                    .and_then(|s| super::module_name(s).ok())
                    .is_none_or(|module| module.eq_ignore_ascii_case(stem))
                {
                    return true;
                }
            }
            Err(_) => return true,
        }
    }
    false
}

fn discover_features(root: &Path) -> Result<Vec<PathBuf>, String> {
    let directory = root.join("specs");
    match fs::symlink_metadata(&directory) {
        Ok(meta) if meta.file_type().is_symlink() => {
            return Err(format!(
                "refusing symlinked specs directory {}",
                directory.display()
            ));
        }
        Ok(meta) if !meta.is_dir() => {
            return Err(format!(
                "specs path {} is not a directory",
                directory.display()
            ));
        }
        Ok(_) => {}
        Err(err) if err.kind() == ErrorKind::NotFound => return Ok(Vec::new()),
        Err(err) => return Err(format!("reading {}: {err}", directory.display())),
    }
    let entries = fs::read_dir(&directory)
        .map_err(|err| format!("reading {}: {err}", directory.display()))?;
    let mut files = Vec::new();
    for entry in entries {
        let path = entry
            .map_err(|err| format!("reading {}: {err}", directory.display()))?
            .path();
        if super::feature_stem(&path).is_some() {
            ensure_regular_feature(&path)?;
            files.push(path);
        }
    }
    files.sort();
    Ok(files)
}

fn read_feature(path: &Path) -> Result<FeatureSpec, String> {
    let (slug_hint, dialect) = super::dialect_and_stem(path);
    let source = read_feature_source(path)?;
    let mut feature = super::parse_feature_with_dialect(slug_hint, &source, dialect)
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

/// Checks the compiled features. `specs_root` is the `Specs` directory Lake builds the spec
/// library from, `formal/Specs` unless a library `srcDir` moves it.
pub(crate) fn verify_features(
    root: &Path,
    specs_root: &Path,
    filter: Option<&str>,
    config_path: Option<&Path>,
) -> Result<CheckedFeatures, Failure> {
    let failed = |code| Failure::at(Stage::SpecDiscovery, code);
    let mut discovered = Vec::new();
    let mut modules = BTreeSet::new();
    let filter = filter.map(str::to_ascii_lowercase);
    let matches_filter = |module: &str| {
        filter.as_ref().is_none_or(|needle| {
            format!("Specs.{module}")
                .to_ascii_lowercase()
                .contains(needle)
        })
    };
    let (features, project) = load_features(root, config_path)
        .map_err(|err| load_failure(root, config_path, Stage::SpecDiscovery)(err))?;
    let openspec = project.coverage.report(|id| {
        project
            .capabilities
            .iter()
            .any(|capability| capability.id == id && matches_filter(&capability.feature.module))
    });
    let compiled = project
        .capabilities
        .into_iter()
        .map(|capability| capability.feature);
    for feature in features.into_iter().chain(compiled) {
        if !modules.insert(feature.module.to_ascii_lowercase()) {
            return Err(failed(Code::Feature)(format!(
                "multiple feature files share Lean module {}",
                feature.module
            )));
        }
        discovered.push(feature);
    }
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
        let wire = root.join("formal/Specs/OracleWire.lean");
        let current = read_optional(&wire).map_err(failed(Code::Internal))?;
        if current.as_deref() != Some(ORACLE_WIRE_TEMPLATE) {
            return Err(failed(Code::OutOfSync)(out_of_sync(&wire)));
        }
        for feature in &discovered {
            check_entrypoints(root, feature, &modules).map_err(failed(Code::OutOfSync))?;
        }
    }

    let mut features = Vec::new();
    let mut blocks = BTreeMap::new();
    for feature in discovered
        .into_iter()
        .filter(|feature| matches_filter(&feature.module))
    {
        let source =
            check_generated(root, &feature, config_path, None).map_err(failed(Code::OutOfSync))?;
        check_bdd_theorems(&source, &feature.module, &feature.rules)
            .map_err(|err| format!("formal/Specs/{}.lean: {err}", feature.module))
            .map_err(failed(Code::RuleMissing))?;
        let found = GeneratedBlocks::find(&source, feature.scenarios.len())
            .ok_or_else(|| out_of_sync(&spec_path(root, &feature)))
            .map_err(failed(Code::OutOfSync))?;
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

fn specs_module_file(specs_root: &Path, fs_stem: &str) -> PathBuf {
    specs_root.join(format!("{fs_stem}.lean"))
}

/// Whether `Specs/<stem>.lean` exists in any directory of the Lake package, which covers every
/// package and library `srcDir`. A directory that cannot be read counts as holding the module,
/// so `compile` never drops an import or a route it could not rule out.
fn spec_module_exists(specs_root: &Path, fs_stem: &str) -> bool {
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

fn lean_files_in_dir(dir: &Path) -> Result<Vec<PathBuf>, String> {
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

fn check_orphan_marker_files(
    root: &Path,
    modules: &BTreeSet<String>,
    features: &[FeatureSpec],
) -> Result<(), String> {
    let specs_root = root.join("formal/Specs");
    for path in lean_files_in_dir(&specs_root)? {
        let Ok(rel) = path.strip_prefix(&specs_root) else {
            continue;
        };
        let rel_str = rel.to_string_lossy().replace('\\', "/");
        let Some(stem) = rel_str.strip_suffix(".lean") else {
            continue;
        };
        if stem == "OracleWire" {
            continue;
        }
        let source = read(&path)?;
        if has_generated_markers(&source) && !modules.contains(&stem.to_ascii_lowercase()) {
            if let Some(advice) = super::rename::advice(root, features, stem, &source) {
                return Err(advice);
            }
            return Err(format!(
                "formal/Specs/{stem}.lean has generated Bluffproof markers without a matching feature in specs/. Delete formal/Specs/{stem}.lean, formal/Specs/{stem}Check.lean, and any generated parity test for {stem} under tests/, then run `bluffproof compile`."
            ));
        }
        if let Some(base) = stem.strip_suffix("Check")
            && !base.is_empty()
            && !stem.contains('/')
            && !modules.contains(&base.to_ascii_lowercase())
            && !specs_root.join(format!("{base}.lean")).is_file()
            && !specs_root.join(format!("{stem}Check.lean")).is_file()
            && {
                let stripped = strip_lean_comments_and_literals(&source)?;
                collect_spec_imports(&source, &stripped)
                    .iter()
                    .any(|imp| imp.fs_stem == base)
            }
        {
            return Err(format!(
                "formal/Specs/{stem}.lean is an orphaned check module without formal/Specs/{base}.lean or a matching feature in specs/. Delete formal/Specs/{stem}.lean, then run `bluffproof compile`."
            ));
        }
    }
    Ok(())
}

struct SpecsEntry {
    has_module: bool,
    imports: Vec<HeaderImport>,
}

struct SpecSource {
    fs_stem: String,
    source: String,
    stripped: String,
    has_module: bool,
    imports: Vec<HeaderImport>,
}

struct ReachableSpecs {
    all: BTreeSet<String>,
    visible: BTreeSet<String>,
    import_all: BTreeSet<String>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum EvalWireAccess {
    LocalMain,
    NormalImport { target_has_module: bool },
    ImportAll,
}

fn parse_specs_entry(source: &str) -> Result<SpecsEntry, String> {
    let stripped = strip_lean_comments_and_literals(source)?;
    let (preamble, imports, _) = parse_header(source, &stripped);
    Ok(SpecsEntry {
        has_module: preamble.has_module,
        imports,
    })
}

fn load_specs_entry(formal_dir: &Path) -> Result<Option<SpecsEntry>, String> {
    let path = formal_dir.join("Specs.lean");
    let Some(source) = read_optional(&path)? else {
        return Ok(None);
    };
    Ok(Some(parse_specs_entry(&source)?))
}

fn load_spec_sources(specs_root: &Path) -> Result<Vec<SpecSource>, String> {
    lean_files_in_dir(specs_root)?
        .into_iter()
        .map(|path| {
            let fs_stem = path
                .strip_prefix(specs_root)
                .ok()
                .and_then(|rel| {
                    rel.to_string_lossy()
                        .replace('\\', "/")
                        .strip_suffix(".lean")
                        .map(str::to_owned)
                })
                .unwrap_or_default();
            let source = read(&path)?;
            let stripped = strip_lean_comments_and_literals(&source)?;
            let (preamble, imports, _) = parse_header(&source, &stripped);
            Ok(SpecSource {
                fs_stem,
                source,
                stripped,
                has_module: preamble.has_module,
                imports,
            })
        })
        .collect()
}

fn find_spec_source<'a>(spec_sources: &'a [SpecSource], stem: &str) -> Option<&'a SpecSource> {
    spec_sources.iter().find(|s| s.fs_stem == stem)
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum GraphNode {
    RootSpecs,
    Spec(String),
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum AccessLevel {
    Visible,
    ImportAll,
}

fn push_graph_node(
    seen: &mut BTreeSet<GraphNode>,
    queue: &mut std::collections::VecDeque<GraphNode>,
    node: GraphNode,
) {
    if seen.insert(node.clone()) {
        queue.push_back(node);
    }
}

fn upgrade_access(
    access: &mut BTreeMap<GraphNode, AccessLevel>,
    queue: &mut std::collections::VecDeque<(GraphNode, AccessLevel)>,
    node: GraphNode,
    level: AccessLevel,
) {
    if access.get(&node).is_none_or(|&prev| level > prev) {
        access.insert(node.clone(), level);
        queue.push_back((node, level));
    }
}

struct RootReachCtx<'a> {
    spec_sources: &'a [SpecSource],
    specs_entry: Option<&'a SpecsEntry>,
    bypass_missing_stems: &'a BTreeSet<String>,
    err_path: &'a Path,
}

fn validate_import_modifiers(
    caller_has_module: bool,
    imp: &HeaderImport,
    err_path: &Path,
) -> Result<(), String> {
    if !caller_has_module {
        if !imp.modifiers.is_empty() || imp.has_all {
            return Err(out_of_sync(err_path));
        }
        return Ok(());
    }
    let mods: Vec<&str> = imp.modifiers.iter().map(String::as_str).collect();
    let valid_order = matches!(
        mods.as_slice(),
        [] | ["public" | "meta"] | ["public", "meta"]
    );
    if !valid_order || (imp.is_public() && imp.has_all) {
        return Err(out_of_sync(err_path));
    }
    Ok(())
}

fn check_single_import(
    caller_has_module: bool,
    imp: &HeaderImport,
    ctx: &RootReachCtx<'_>,
) -> Result<(), String> {
    validate_import_modifiers(caller_has_module, imp, ctx.err_path)?;
    if imp.is_root_specs {
        let Some(entry) = ctx.specs_entry else {
            return Err(out_of_sync(ctx.err_path));
        };
        if caller_has_module && !entry.has_module {
            return Err(out_of_sync(ctx.err_path));
        }
        return Ok(());
    }
    let Some(spec) = &imp.spec else {
        return Ok(());
    };
    if let Some(target) = find_spec_source(ctx.spec_sources, &spec.fs_stem) {
        if caller_has_module && !target.has_module {
            return Err(out_of_sync(ctx.err_path));
        }
    } else if !ctx
        .bypass_missing_stems
        .contains(&spec.fs_stem.to_ascii_lowercase())
    {
        return Err(out_of_sync(ctx.err_path));
    }
    Ok(())
}

fn node_edges<'a>(
    node: &GraphNode,
    specs_entry: Option<&'a SpecsEntry>,
    spec_sources: &'a [SpecSource],
) -> Option<(bool, &'a [HeaderImport])> {
    match node {
        GraphNode::RootSpecs => {
            specs_entry.map(|entry| (entry.has_module, entry.imports.as_slice()))
        }
        GraphNode::Spec(stem) => find_spec_source(spec_sources, stem)
            .map(|spec| (spec.has_module, spec.imports.as_slice())),
    }
}

fn import_graph_node(imp: &HeaderImport) -> Option<GraphNode> {
    if imp.is_root_specs {
        Some(GraphNode::RootSpecs)
    } else {
        imp.spec
            .as_ref()
            .map(|spec| GraphNode::Spec(spec.fs_stem.clone()))
    }
}

fn collect_reachability(
    root_has_module: bool,
    roots: &[HeaderImport],
    specs_entry: Option<&SpecsEntry>,
    spec_sources: &[SpecSource],
    strict: Option<&RootReachCtx<'_>>,
) -> Result<ReachableSpecs, String> {
    let mut reachable = ReachableSpecs {
        all: BTreeSet::new(),
        visible: BTreeSet::new(),
        import_all: BTreeSet::new(),
    };
    let mut seen_all = BTreeSet::new();
    let mut all_queue = std::collections::VecDeque::new();
    let mut access = BTreeMap::new();
    let mut vis_queue = std::collections::VecDeque::new();
    for imp in roots {
        if let Some(ctx) = strict {
            check_single_import(root_has_module, imp, ctx)?;
        }
        if let Some(node) = import_graph_node(imp) {
            push_graph_node(&mut seen_all, &mut all_queue, node.clone());
            if !imp.is_meta() {
                let level = if root_has_module && imp.has_all {
                    AccessLevel::ImportAll
                } else {
                    AccessLevel::Visible
                };
                upgrade_access(&mut access, &mut vis_queue, node, level);
            }
        }
    }
    while let Some(node) = all_queue.pop_front() {
        if let GraphNode::Spec(stem) = &node {
            reachable.all.insert(stem.clone());
        }
        let Some((node_has_module, imports)) = node_edges(&node, specs_entry, spec_sources) else {
            continue;
        };
        for child in imports {
            if let Some(ctx) = strict {
                check_single_import(node_has_module, child, ctx)?;
            }
            if let Some(target) = import_graph_node(child) {
                push_graph_node(&mut seen_all, &mut all_queue, target);
            }
        }
    }
    while let Some((node, cur_level)) = vis_queue.pop_front() {
        if access.get(&node) > Some(&cur_level) {
            continue;
        }
        let Some((node_has_module, imports)) = node_edges(&node, specs_entry, spec_sources) else {
            continue;
        };
        for child in imports {
            // Without `module` at the root every transitive import is in scope, `meta` included.
            if root_has_module && child.is_meta() {
                continue;
            }
            let Some(child_node) = import_graph_node(child) else {
                continue;
            };
            let next_level = if !root_has_module || !node_has_module || child.is_public() {
                Some(AccessLevel::Visible)
            } else if cur_level == AccessLevel::ImportAll {
                Some(if child.has_all {
                    AccessLevel::ImportAll
                } else {
                    AccessLevel::Visible
                })
            } else {
                None
            };
            if let Some(level) = next_level {
                upgrade_access(&mut access, &mut vis_queue, child_node, level);
            }
        }
    }
    for (node, level) in access {
        if let GraphNode::Spec(stem) = node {
            if level == AccessLevel::ImportAll {
                reachable.import_all.insert(stem.clone());
            }
            reachable.visible.insert(stem);
        }
    }
    Ok(reachable)
}

fn validate_and_collect_reachable(
    root_has_module: bool,
    roots: &[HeaderImport],
    specs_entry: Option<&SpecsEntry>,
    spec_sources: &[SpecSource],
    bypass_missing_stems: &BTreeSet<String>,
    err_path: &Path,
) -> Result<ReachableSpecs, String> {
    let ctx = RootReachCtx {
        spec_sources,
        specs_entry,
        bypass_missing_stems,
        err_path,
    };
    collect_reachability(
        root_has_module,
        roots,
        specs_entry,
        spec_sources,
        Some(&ctx),
    )
}

fn collect_pruning_reachability(
    root_has_module: bool,
    roots: &[HeaderImport],
    specs_entry: Option<&SpecsEntry>,
    spec_sources: &[SpecSource],
) -> Result<ReachableSpecs, String> {
    collect_reachability(root_has_module, roots, specs_entry, spec_sources, None)
}

fn check_zero_feature_bdd_main(main_raw: &str, main_code: &str, main: &Path) -> Result<(), String> {
    let comments_only = strip_comments_keep_idents(main_raw)?;
    let (arms, _) = parse_dispatch_arms(main_raw, main_code, &comments_only)
        .ok_or_else(|| out_of_sync(main))?;
    let (_, has_underscore) =
        dispatch_input_binder_span(main_raw, main_code).ok_or_else(|| out_of_sync(main))?;
    // Matches `settle_input_binder`: Lake itself rejects an `_inputJson` that is used.
    if !has_underscore && !arms.iter().any(|arm| arm.uses_input_json) {
        return Err(out_of_sync(main));
    }
    let mut routes = BTreeSet::new();
    for arm in &arms {
        for route in &arm.routes {
            if !routes.insert(route) {
                return Err(out_of_sync(main));
            }
        }
    }
    Ok(())
}

/// Every spec import of an entrypoint must resolve in formal/Specs. A module that `compile` kept
/// because it lives under another source directory gets its own error, since running `compile`
/// again cannot fix it.
fn check_import_sources(
    specs_root: &Path,
    path: &Path,
    imports: impl IntoIterator<Item = SpecImport>,
) -> Result<(), String> {
    for imp in imports {
        if specs_module_file(specs_root, &imp.fs_stem).is_file() {
            continue;
        }
        if spec_module_exists(specs_root, &imp.fs_stem) {
            return Err(format!(
                "{} imports {}, whose source is outside formal/Specs. Bluffproof reads spec modules only from formal/Specs.",
                path.display(),
                format_spec_module_name(&imp.fs_stem)
            ));
        }
        return Err(out_of_sync(path));
    }
    Ok(())
}

fn check_entrypoint_imports(
    root: &Path,
    specs_root: &Path,
    modules: &BTreeSet<String>,
) -> Result<(), String> {
    let formal_dir = root.join("formal");
    // `Specs.lean` sits beside the `Specs` directory, in the library's source directory.
    let library_dir = specs_root.parent().unwrap_or(&formal_dir);
    let wire = specs_root.join("OracleWire.lean");
    let spec_sources = load_spec_sources(specs_root)?;
    let specs_entry = load_specs_entry(library_dir)?;
    let empty_bypass = BTreeSet::new();

    let main = formal_dir.join("Main.lean");
    if let Some(main_raw) = read_optional(&main)? {
        let main_code = strip_lean_comments_and_literals(&main_raw)?;
        check_import_sources(
            specs_root,
            &main,
            collect_spec_imports(&main_raw, &main_code),
        )?;
        let (preamble, main_imps, _) = parse_header(&main_raw, &main_code);
        let reachable = validate_and_collect_reachable(
            preamble.has_module,
            &main_imps,
            specs_entry.as_ref(),
            &spec_sources,
            &empty_bypass,
            &main,
        )?;
        if reachable.all.contains("OracleWire") && !wire.is_file() {
            return Err(out_of_sync(&wire));
        }
        check_eval_wire_refs(
            &main_raw,
            &main_code,
            &spec_sources,
            &reachable,
            modules,
            &main,
        )?;
        if !modules.is_empty() {
            let dispatch = main_dispatch(&main_raw, &spec_sources, specs_entry.as_ref(), modules)
                .ok_or_else(|| out_of_sync(&main))?;
            if dispatch
                .spec_imports
                .iter()
                .filter_map(|imp| imp.spec.as_ref())
                .any(|spec| !specs_module_file(specs_root, &spec.fs_stem).is_file())
            {
                return Err(out_of_sync(&main));
            }
        } else if is_generated_bdd_main(&main_raw)? {
            check_zero_feature_bdd_main(&main_raw, &main_code, &main)?;
        }
    }
    let specs = library_dir.join("Specs.lean");
    if let Some(specs_raw) = read_optional(&specs)? {
        let specs_code = strip_lean_comments_and_literals(&specs_raw)?;
        check_import_sources(
            specs_root,
            &specs,
            collect_spec_imports(&specs_raw, &specs_code),
        )?;
    }
    if let Some(specs_entry) = &specs_entry {
        let reachable = validate_and_collect_reachable(
            specs_entry.has_module,
            &specs_entry.imports,
            None,
            &spec_sources,
            &empty_bypass,
            &specs,
        )?;
        if reachable.all.contains("OracleWire") && !wire.is_file() {
            return Err(out_of_sync(&wire));
        }
    }
    Ok(())
}

fn is_lean_ident_char(ch: char) -> bool {
    is_lean_id_rest(ch) || ch == '.'
}

fn lean_ident_segments(token: &str) -> Vec<&str> {
    let mut idents = Vec::new();
    let mut start: Option<usize> = None;
    let mut i = 0;
    while i < token.len() {
        let rest = &token[i..];
        let Some(ch) = rest.chars().next() else {
            break;
        };
        if ch == '«'
            && let Some(end) = rest['«'.len_utf8()..].find('»')
        {
            start.get_or_insert(i);
            i += '«'.len_utf8() + end + '»'.len_utf8();
            continue;
        }
        if is_lean_ident_char(ch) {
            start.get_or_insert(i);
        } else if let Some(s) = start.take() {
            idents.push(&token[s..i]);
        }
        i += ch.len_utf8();
    }
    if let Some(s) = start {
        idents.push(&token[s..]);
    }
    idents
}

fn split_eval_wire_ref(ident: &str) -> Option<SpecImport> {
    let parts = split_lean_dots(ident)?;
    let first = parts.first().copied()?;
    let parts = if parse_lean_ident_segment(first) == Some("_root_") {
        &parts[1..]
    } else {
        parts.as_slice()
    };
    let (&last, prefix) = parts.split_last()?;
    if parse_lean_ident_segment(last) != Some("evalWireJson") || prefix.is_empty() {
        return None;
    }
    parse_spec_module_parts(prefix)
}

fn check_eval_wire_refs(
    source: &str,
    code: &str,
    spec_sources: &[SpecSource],
    reachable: &ReachableSpecs,
    active_modules: &BTreeSet<String>,
    main: &Path,
) -> Result<(), String> {
    for token in lean_code_tokens(source, code) {
        for ident in lean_ident_segments(token) {
            if let Some(imp) = split_eval_wire_ref(ident)
                && imp.fs_stem != "OracleWire"
                && !declares_eval_wire_target(
                    spec_sources,
                    reachable,
                    active_modules,
                    &imp,
                    Some((source, code)),
                )
            {
                let module = format_spec_module_name(&imp.fs_stem);
                return Err(format!(
                    "{} calls {module}.evalWireJson, but no import chain through formal/Specs reaches {module}. Bluffproof does not follow imports of modules outside Specs/, so import {module} directly in {}.",
                    main.display(),
                    main.display()
                ));
            }
        }
    }
    Ok(())
}

fn declares_eval_wire_target(
    spec_sources: &[SpecSource],
    reachable: &ReachableSpecs,
    active_modules: &BTreeSet<String>,
    target: &SpecImport,
    local_main: Option<(&str, &str)>,
) -> bool {
    if active_modules.contains(&target.fs_stem.to_ascii_lowercase()) {
        return true;
    }
    if let Some((main_raw, main_code)) = local_main
        && file_declares_eval_wire(
            main_raw,
            main_code,
            &target.canonical_key,
            EvalWireAccess::LocalMain,
        )
    {
        return true;
    }
    spec_sources.iter().any(|spec| {
        if !reachable.visible.contains(&spec.fs_stem) {
            return false;
        }
        let access = if reachable.import_all.contains(&spec.fs_stem) {
            EvalWireAccess::ImportAll
        } else {
            EvalWireAccess::NormalImport {
                target_has_module: spec.has_module,
            }
        };
        file_declares_eval_wire(&spec.source, &spec.stripped, &target.canonical_key, access)
    })
}

fn line_start_offsets(source: &str) -> Vec<usize> {
    let mut starts = vec![0];
    for (idx, byte) in source.bytes().enumerate() {
        if byte == b'\n' {
            starts.push(idx + 1);
        }
    }
    starts
}

fn consume_token_attributes<'a>(mut tok: &'a str, attr_depth: &mut usize) -> (bool, &'a str) {
    let mut saw = false;
    if *attr_depth > 0 {
        saw = true;
        let mut resume_at = None;
        for (idx, byte) in tok.bytes().enumerate() {
            match byte {
                b'[' => *attr_depth += 1,
                b']' => {
                    *attr_depth = attr_depth.saturating_sub(1);
                    if *attr_depth == 0 {
                        resume_at = Some(idx + 1);
                        break;
                    }
                }
                _ => {}
            }
        }
        let Some(next) = resume_at else {
            return (true, "");
        };
        tok = &tok[next..];
    }
    while let Some(after_at) = tok.strip_prefix('@') {
        saw = true;
        if let Some(end) = crate::lean_audit::square_bracket_end(after_at) {
            tok = &after_at[end..];
        } else if after_at.starts_with('[') {
            for byte in after_at.bytes() {
                match byte {
                    b'[' => *attr_depth += 1,
                    b']' => *attr_depth = attr_depth.saturating_sub(1),
                    _ => {}
                }
            }
            return (true, "");
        } else {
            break;
        }
    }
    (saw, tok)
}

fn is_lean_decl_stop_token(tok: &str) -> bool {
    tok.starts_with('@')
        || tok.starts_with('#')
        || matches!(
            tok,
            "namespace"
                | "section"
                | "mutual"
                | "end"
                | "private"
                | "public"
                | "protected"
                | "local"
                | "scoped"
                | "noncomputable"
                | "partial"
                | "unsafe"
                | "meta"
                | "def"
                | "abbrev"
                | "opaque"
                | "theorem"
                | "lemma"
                | "example"
                | "structure"
                | "inductive"
                | "class"
                | "instance"
                | "open"
                | "variable"
                | "universe"
        )
}

fn decl_matches_target(
    next_tok: &str,
    scopes: &[(ScopeKind, Option<String>)],
    target: &str,
    allow_child: bool,
    visible: bool,
) -> bool {
    let raw_name = strip_lean_decl_suffix(next_tok);
    let Some(decl_name) = (!raw_name.is_empty())
        .then(|| canonical_lean_name(raw_name))
        .flatten()
    else {
        return false;
    };
    let prefix = active_namespace(scopes);
    let full = if let Some(rooted) = decl_name.strip_prefix("_root_.") {
        rooted.to_owned()
    } else if prefix.is_empty() {
        decl_name
    } else {
        format!("{prefix}.{decl_name}")
    };
    visible
        && (full == target
            || (allow_child
                && target
                    .strip_prefix(&full)
                    .is_some_and(|rest| rest.starts_with('.'))))
}

#[derive(Default)]
struct DeclScanState {
    scopes: Vec<(ScopeKind, Option<String>)>,
    pending_hidden: bool,
    pending_public: bool,
}

fn handle_decl_keyword_step(
    tok: &str,
    tok_line: usize,
    tokens: &[(usize, usize, &str)],
    idx: &mut usize,
    line_of: &dyn Fn(usize) -> usize,
    state: &mut DeclScanState,
) -> Option<bool> {
    match tok {
        "namespace" => {
            state.pending_hidden = false;
            state.pending_public = false;
            let name = tokens
                .get(*idx + 1)
                .filter(|(_, _, n)| !is_lean_decl_stop_token(n))
                .and_then(|(_, _, n)| canonical_lean_name(n));
            if name.is_some() {
                *idx += 1;
            }
            state.scopes.push((ScopeKind::Namespace, name));
        }
        "section" => {
            state.pending_hidden = false;
            state.pending_public = false;
            let name = tokens
                .get(*idx + 1)
                .filter(|(s, _, _)| line_of(*s) == tok_line)
                .map(|(_, _, n)| canonical_lean_name(n).unwrap_or_else(|| (*n).to_owned()));
            if name.is_some() {
                *idx += 1;
            }
            state.scopes.push((ScopeKind::Section, name));
        }
        "mutual" => {
            state.pending_hidden = false;
            state.pending_public = false;
            state.scopes.push((ScopeKind::Mutual, None));
        }
        "end" => {
            state.pending_hidden = false;
            state.pending_public = false;
            let name = tokens
                .get(*idx + 1)
                .filter(|(s, _, _)| line_of(*s) == tok_line)
                .map(|(_, _, n)| canonical_lean_name(n).unwrap_or_else(|| (*n).to_owned()));
            if name.is_some() {
                *idx += 1;
            }
            if state
                .scopes
                .pop()
                .is_none_or(|(_, open)| name.is_some() && open.as_deref() != name.as_deref())
            {
                return Some(false);
            }
        }
        "private" | "local" | "scoped" => state.pending_hidden = true,
        "public" => {
            if tokens
                .get(*idx + 1)
                .is_some_and(|(_, _, next)| *next == "section")
            {
                let sec_line = line_of(tokens[*idx + 1].0);
                state.pending_hidden = false;
                state.pending_public = false;
                *idx += 1;
                let name = tokens
                    .get(*idx + 1)
                    .filter(|(s, _, _)| line_of(*s) == sec_line)
                    .map(|(_, _, n)| canonical_lean_name(n).unwrap_or_else(|| (*n).to_owned()));
                if name.is_some() {
                    *idx += 1;
                }
                state.scopes.push((ScopeKind::PublicSection, name));
            } else {
                state.pending_public = true;
            }
        }
        "protected" | "noncomputable" | "partial" | "unsafe" | "meta" => {}
        _ => return None,
    }
    Some(true)
}

fn file_declares_symbol(
    source: &str,
    stripped: &str,
    target: &str,
    decl_keywords: &[&str],
    allow_child: bool,
    access: EvalWireAccess,
) -> bool {
    let tokens = lean_code_tokens_with_offsets(source, stripped);
    let line_starts = line_start_offsets(source);
    let line_of = |pos: usize| line_starts.partition_point(|&start| start <= pos);
    let mut state = DeclScanState::default();
    let mut attr_depth = 0usize;
    let mut idx = 0;
    while idx < tokens.len() {
        let (start, _, raw_tok) = tokens[idx];
        let (saw_attr, tok) = consume_token_attributes(raw_tok, &mut attr_depth);
        if saw_attr && tok.is_empty() {
            idx += 1;
            continue;
        }
        let tok_line = line_of(start);
        if let Some(keep_going) =
            handle_decl_keyword_step(tok, tok_line, &tokens, &mut idx, &line_of, &mut state)
        {
            if !keep_going {
                return false;
            }
        } else if decl_keywords.contains(&tok) {
            let in_public_section = state
                .scopes
                .iter()
                .any(|(kind, _)| *kind == ScopeKind::PublicSection);
            let visible = match access {
                EvalWireAccess::LocalMain | EvalWireAccess::ImportAll => true,
                EvalWireAccess::NormalImport {
                    target_has_module: false,
                } => !state.pending_hidden,
                EvalWireAccess::NormalImport {
                    target_has_module: true,
                } => !state.pending_hidden && (state.pending_public || in_public_section),
            };
            if let Some((_, _, next_tok)) = tokens.get(idx + 1) {
                if decl_matches_target(next_tok, &state.scopes, target, allow_child, visible) {
                    return true;
                }
                idx += 1;
            }
            state.pending_hidden = false;
            state.pending_public = false;
        } else {
            state.pending_hidden = false;
            state.pending_public = false;
        }
        idx += 1;
    }
    false
}

fn file_declares_eval_wire(
    source: &str,
    stripped: &str,
    canonical_mod_key: &str,
    access: EvalWireAccess,
) -> bool {
    let wire_target = format!("Specs.{canonical_mod_key}.evalWireJson");
    file_declares_symbol(
        source,
        stripped,
        &wire_target,
        &["def", "abbrev", "opaque"],
        false,
        access,
    )
}

fn active_namespace(scopes: &[(ScopeKind, Option<String>)]) -> String {
    scopes
        .iter()
        .filter_map(|(kind, name)| {
            (*kind == ScopeKind::Namespace)
                .then_some(name.as_deref())
                .flatten()
        })
        .collect::<Vec<_>>()
        .join(".")
}

fn check_oracle_routes<'a>(
    features: impl IntoIterator<Item = FeatureIdentity<'a>>,
) -> Result<(), String> {
    let mut routes = BTreeSet::new();
    for feature in features {
        let slug = feature.slug;
        let short = strip_numeric_prefix(slug);
        for route in std::iter::once(slug).chain((short != slug).then_some(short)) {
            if !routes.insert(route) {
                return Err(format!("multiple features share oracle route {route:?}"));
            }
        }
    }
    Ok(())
}

fn spec_path_for(root: &Path, module: &str) -> PathBuf {
    root.join(format!("formal/Specs/{module}.lean"))
}

fn check_path_for(root: &Path, module: &str) -> PathBuf {
    root.join(format!("formal/Specs/{module}Check.lean"))
}

pub(super) fn spec_path(root: &Path, feature: &FeatureSpec) -> PathBuf {
    spec_path_for(root, &feature.module)
}

fn check_path(root: &Path, feature: &FeatureSpec) -> PathBuf {
    check_path_for(root, &feature.module)
}

fn read(path: &Path) -> Result<String, String> {
    fs::read_to_string(path).map_err(|err| format!("reading {}: {err}", path.display()))
}

fn check_generated(
    root: &Path,
    feature: &FeatureSpec,
    config_path: Option<&Path>,
    extra_language: Option<InitLanguage>,
) -> Result<String, String> {
    let path = spec_path(root, feature);
    let source = read(&path).map_err(|err| format!("{err}. Run `bluffproof compile`."))?;
    let types = render_types(feature);
    let wire = render_wire(feature);
    let examples = render_examples(feature)?;
    let blocks = [types.as_str(), wire.as_str(), examples.as_str()];
    let stripped = strip_lean_comments_and_literals(&source)?;
    let (_, examples_found) = extract_theorems_and_examples(&stripped)?;
    if !regions(&source).is_some_and(|ranges| {
        ranges
            .iter()
            .zip(blocks)
            .all(|(range, expected)| source[range.clone()] == *expected)
            && blocks_are_live(&source, &stripped, &ranges).unwrap_or(false)
            && blocks_in_namespace(&source, &stripped, &feature.module)
    }) || examples_found < feature.scenarios.len()
    {
        return Err(out_of_sync(&path));
    }
    if shadows_evaluate(&source, &stripped)? {
        return Err(format!(
            "{} shadows the generated evaluate reference with a notation",
            path.display()
        ));
    }
    let wire = root.join("formal/Specs/OracleWire.lean");
    if read_optional(&wire)?.as_deref() != Some(ORACLE_WIRE_TEMPLATE) {
        return Err(out_of_sync(&wire));
    }
    let mut active_modules = discover_features(root)
        .unwrap_or_default()
        .iter()
        .filter_map(|p| read_feature(p).ok().map(|f| f.module.to_ascii_lowercase()))
        .chain(
            super::openspec::identities(root)
                .unwrap_or_default()
                .into_iter()
                .map(|(_, module)| module.to_ascii_lowercase()),
        )
        .collect::<BTreeSet<_>>();
    active_modules.insert(feature.module.to_ascii_lowercase());
    check_entrypoints(root, feature, &active_modules)?;
    super::harness::check(root, feature, config_path, extra_language)?;
    Ok(source)
}

fn shadows_evaluate(source: &str, stripped: &str) -> Result<bool, String> {
    let notation_commands = line_offsets(stripped)
        .filter_map(|(offset, line)| {
            let start = line.trim_start();
            if start.is_empty() {
                return None;
            }
            let mut body = &stripped[offset + line.len() - start.len()..];
            while let Some(block) = body.strip_prefix('@') {
                let end = crate::lean_audit::square_bracket_end(block)?;
                body = block[end..].trim_start();
            }
            let body = body.trim_start();
            let body = ["local", "scoped"]
                .iter()
                .find_map(|prefix| {
                    body.strip_prefix(prefix)
                        .filter(|tail| tail.starts_with(char::is_whitespace))
                })
                .unwrap_or(body)
                .trim_start();
            let keyword = body
                .split(|ch: char| ch.is_whitespace() || ch == ':')
                .next();
            matches!(
                keyword,
                Some("notation" | "infix" | "infixl" | "infixr" | "prefix" | "postfix")
            )
            .then_some(stripped.len() - body.len())
        })
        .collect::<Vec<_>>();
    if notation_commands.is_empty() {
        return Ok(false);
    }
    let source = strip_lean_comments(source)?;
    Ok(notation_commands.into_iter().any(|offset| {
        stripped[offset..].find("=>").is_some_and(|end| {
            source[offset..offset + end]
                .split('"')
                .skip(1)
                .step_by(2)
                .any(|literal| literal.trim() == "evaluate")
        })
    }))
}

fn check_entrypoints(
    root: &Path,
    feature: &FeatureSpec,
    active_modules: &BTreeSet<String>,
) -> Result<(), String> {
    let lakefile = root.join("formal/lakefile.toml");
    if read_optional(&lakefile)?
        .is_none_or(|source| source.trim_end() != LAKEFILE_TEMPLATE.trim_end())
    {
        return Err(out_of_sync(&lakefile));
    }
    let lean_config = root.join("formal/lakefile.lean");
    if fs::symlink_metadata(&lean_config).is_ok() {
        return Err(format!(
            "{} overrides the generated {}: Lake reads it first, so the oracle would not be the one Bluffproof generated. Remove it.",
            lean_config.display(),
            lakefile.display()
        ));
    }

    let specs = root.join("formal/Specs.lean");
    let raw_specs = read(&specs)?;
    let stripped_specs = strip_lean_comments_and_literals(&raw_specs)?;
    let (specs_preamble, header_imports, after_imports) = parse_header(&raw_specs, &stripped_specs);
    let check_module = format!("{}Check", feature.module);
    let has_stem = |target: &str| {
        header_imports
            .iter()
            .any(|imp| imp.spec.as_ref().is_some_and(|s| s.fs_stem == target))
    };
    if specs_preamble.has_module
        || !stripped_specs[after_imports..].trim().is_empty()
        || header_imports
            .iter()
            .any(|imp| imp.spec.is_none() || !imp.modifiers.is_empty() || imp.has_all)
        || !has_stem("OracleWire")
        || !has_stem(&feature.module)
        || !has_stem(&check_module)
    {
        return Err(out_of_sync(&specs));
    }

    let formal_dir = root.join("formal");
    let spec_sources = load_spec_sources(&formal_dir.join("Specs"))?;
    let specs_entry = load_specs_entry(&formal_dir)?;
    let main = formal_dir.join("Main.lean");
    let dispatch = main_dispatch(
        &read(&main)?,
        &spec_sources,
        specs_entry.as_ref(),
        active_modules,
    )
    .ok_or_else(|| out_of_sync(&main))?;
    if !dispatch.spec_imports.iter().any(|imp| {
        imp.spec
            .as_ref()
            .is_some_and(|s| s.fs_stem == feature.module)
    }) || !dispatch.arms.iter().any(|arm| arm.matches_feature(feature))
        || (feature.uses_int() && !dispatch.signed)
    {
        return Err(out_of_sync(&main));
    }
    Ok(())
}

fn significant_lines(source: &str) -> impl Iterator<Item = &str> {
    source
        .lines()
        .map(str::trim_end)
        .filter(|line| !line.trim().is_empty())
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct HeaderPreamble {
    has_module: bool,
    has_prelude: bool,
    span_end: usize,
}

#[derive(Clone)]
struct SpecImport {
    lean_path: String,
    fs_stem: String,
    canonical_key: String,
}

#[derive(Clone)]
struct HeaderImport {
    modifiers: Vec<String>,
    has_all: bool,
    module_path: String,
    is_root_specs: bool,
    spec: Option<SpecImport>,
    stmt_start: usize,
    mod_end: usize,
    span: Range<usize>,
}

impl HeaderImport {
    fn is_public(&self) -> bool {
        self.modifiers.iter().any(|m| m == "public")
    }

    fn is_meta(&self) -> bool {
        self.modifiers.iter().any(|m| m == "meta")
    }

    fn render(&self) -> String {
        let mut parts = self.modifiers.clone();
        parts.push(String::from("import"));
        if self.has_all {
            parts.push(String::from("all"));
        }
        if let Some(spec) = &self.spec {
            parts.push(format!("Specs.{}", spec.lean_path));
        } else {
            parts.push(self.module_path.clone());
        }
        parts.join(" ")
    }

    fn render_plain(&self) -> String {
        if let Some(spec) = &self.spec {
            format!("import Specs.{}", spec.lean_path)
        } else {
            format!("import {}", self.module_path)
        }
    }
}

struct DispatchArm {
    routes: Vec<String>,
    raw_arm: String,
    rhs_code: String,
    code_tokens: Vec<String>,
    uses_input_json: bool,
    imps: Vec<SpecImport>,
    span: Range<usize>,
}

impl DispatchArm {
    fn render(&self) -> &str {
        &self.raw_arm
    }

    fn is_canonical_for_module(&self, module: &str) -> bool {
        self.code_tokens.len() == 2
            && parse_lean_ident_segment(&self.code_tokens[1]) == Some("inputJson")
            && self.imps.len() == 1
            && self.imps[0].fs_stem.eq_ignore_ascii_case(module)
    }

    fn has_generated_route_shape(&self, feature: &FeatureSpec) -> bool {
        if !self.is_canonical_for_module(&feature.module) {
            return false;
        }
        let short = strip_numeric_prefix(&feature.slug);
        match self.routes.as_slice() {
            [only] => only == short,
            [first, second] => {
                first == short
                    && second != short
                    && strip_numeric_prefix(second) == short
                    && second[..second.len() - short.len() - 1]
                        .bytes()
                        .all(|b| b.is_ascii_digit())
            }
            _ => false,
        }
    }

    fn matches_feature(&self, feature: &FeatureSpec) -> bool {
        let short = strip_numeric_prefix(&feature.slug);
        let expected_routes: Vec<&str> = if short == feature.slug {
            vec![feature.slug.as_str()]
        } else {
            vec![short, feature.slug.as_str()]
        };
        let target_fn = format!("Specs.{}.evalWireJson", feature.module);
        self.routes.iter().map(String::as_str).eq(expected_routes)
            && self.code_tokens.len() == 2
            && canonical_lean_name(&self.code_tokens[0]).as_deref() == Some(target_fn.as_str())
            && parse_lean_ident_segment(&self.code_tokens[1]) == Some("inputJson")
    }
}

fn strip_comments_keep_idents(raw: &str) -> Result<String, String> {
    Ok(restore_escaped_idents(raw, &strip_lean_comments(raw)?))
}

fn parse_spec_module_segment(segment: &str) -> Option<&str> {
    parse_lean_ident_segment(segment)
        .filter(|inner| *inner != "." && *inner != ".." && !inner.contains(['/', '\\']))
}

fn parse_spec_module_parts(parts: &[&str]) -> Option<SpecImport> {
    let mut iter = parts.iter().copied();
    if parse_spec_module_segment(iter.next()?)? != "Specs" {
        return None;
    }
    let mut lean_parts = Vec::new();
    let mut fs_parts = Vec::new();
    for part in iter {
        let decoded = parse_spec_module_segment(part)?;
        lean_parts.push(canonical_lean_ident_segment(decoded));
        fs_parts.push(decoded);
    }
    if fs_parts.is_empty() {
        return None;
    }
    let lean_path = lean_parts.join(".");
    Some(SpecImport {
        canonical_key: lean_path.clone(),
        lean_path,
        fs_stem: fs_parts.join("/"),
    })
}

fn parse_spec_module_path(raw: &str) -> Option<SpecImport> {
    let parts = split_lean_dots(raw)?;
    parse_spec_module_parts(&parts)
}

fn lean_code_tokens<'a>(source: &'a str, stripped_code: &'a str) -> Vec<&'a str> {
    lean_code_tokens_with_offsets(source, stripped_code)
        .into_iter()
        .map(|(_, _, tok)| tok)
        .collect()
}

fn horizontal_line_start(source: &str, pos: usize) -> usize {
    let line_start = source[..pos].rfind('\n').map_or(0, |idx| idx + 1);
    if source[line_start..pos]
        .bytes()
        .all(|b| matches!(b, b' ' | b'\t'))
    {
        line_start
    } else {
        pos
    }
}

fn advance_past_trailing_line_comments(source: &str, stripped: &str, pos: usize) -> usize {
    let line_end = stripped[pos..]
        .find('\n')
        .map_or(stripped.len(), |idx| pos + idx + 1);
    if !stripped[pos..line_end].trim().is_empty() {
        return pos;
    }
    let mut i = pos;
    let mut block_depth = 0usize;
    while i < source.len() {
        let rest = &source[i..];
        if block_depth == 0 {
            if rest.starts_with("--") {
                return source[i..].find('\n').map_or(source.len(), |n| i + n + 1);
            }
            if rest.starts_with("/-") {
                block_depth = 1;
                i += 2;
                continue;
            }
            if rest.starts_with('\n') {
                return i + 1;
            }
            if rest.as_bytes()[0].is_ascii_whitespace() {
                i += 1;
                continue;
            }
            return i;
        } else if rest.starts_with("/-") {
            block_depth += 1;
            i += 2;
        } else if rest.starts_with("-/") {
            block_depth -= 1;
            i += 2;
        } else {
            i += rest.chars().next().map_or(1, char::len_utf8);
        }
    }
    source.len()
}

fn parse_header(source: &str, stripped: &str) -> (HeaderPreamble, Vec<HeaderImport>, usize) {
    let tokens = lean_code_tokens_with_offsets(source, stripped);
    let mut imports = Vec::new();
    let mut idx = 0;
    let mut after_imports = 0;
    let mut preamble = HeaderPreamble::default();
    while let Some(&(_, end, tok)) = tokens.get(idx) {
        match tok {
            "module" if !preamble.has_module => preamble.has_module = true,
            "prelude" if !preamble.has_prelude => preamble.has_prelude = true,
            _ => break,
        }
        after_imports = advance_past_trailing_line_comments(source, stripped, end);
        preamble.span_end = after_imports;
        idx += 1;
    }
    while idx < tokens.len() {
        let stmt_idx = idx;
        let mut modifiers = Vec::new();
        while modifiers.len() < 4
            && tokens
                .get(idx)
                .is_some_and(|(_, _, tok)| matches!(*tok, "public" | "private" | "meta"))
        {
            modifiers.push(tokens[idx].2.to_owned());
            idx += 1;
        }
        if tokens.get(idx).is_none_or(|(_, _, tok)| *tok != "import") {
            break;
        }
        let stmt_start = tokens[stmt_idx].0;
        idx += 1;
        let has_all = if tokens.get(idx).is_some_and(|(_, _, tok)| *tok == "all") {
            idx += 1;
            true
        } else {
            false
        };
        let Some(&(_, mod_end, raw_mod)) = tokens.get(idx) else {
            break;
        };
        let Some(module_path) = canonical_lean_name(raw_mod) else {
            break;
        };
        idx += 1;
        let is_root_specs = module_path == "Specs";
        let spec = parse_spec_module_path(raw_mod);
        let end = advance_past_trailing_line_comments(source, stripped, mod_end);
        let span_end = if end > mod_end
            && (end == source.len() || source.as_bytes().get(end - 1) == Some(&b'\n'))
        {
            end
        } else {
            mod_end
        };
        let span = horizontal_line_start(source, stmt_start)..span_end;
        after_imports = end;
        imports.push(HeaderImport {
            modifiers,
            has_all,
            module_path,
            is_root_specs,
            spec,
            stmt_start,
            mod_end,
            span,
        });
    }
    (preamble, imports, after_imports)
}

fn collect_spec_imports(source: &str, stripped_code: &str) -> Vec<SpecImport> {
    let tokens = lean_code_tokens(source, stripped_code);
    let mut imports = Vec::new();
    let mut idx = 0;
    while idx < tokens.len() {
        if tokens[idx] == "import" {
            let mut next = idx + 1;
            if tokens.get(next).copied() == Some("all") {
                next += 1;
            }
            if let Some(imp) = tokens
                .get(next)
                .and_then(|token| parse_spec_module_path(token))
            {
                imports.push(imp);
            }
        }
        idx += 1;
    }
    imports
}

fn parse_route_literal(raw: &str) -> Option<String> {
    let inner = raw.trim().strip_prefix('"')?.strip_suffix('"')?;
    let route = decode_lean_string(inner)?;
    is_valid_slug(&route).then_some(route)
}

/// The value of a Lean string literal body, so `"\x72ate"` and `"rate"` name the same route.
fn decode_lean_string(body: &str) -> Option<String> {
    let mut out = String::with_capacity(body.len());
    let mut chars = body.chars();
    while let Some(ch) = chars.next() {
        match ch {
            '"' => return None,
            '\\' => {}
            _ => {
                out.push(ch);
                continue;
            }
        }
        let escaped = match chars.next()? {
            'n' => '\n',
            't' => '\t',
            'r' => '\r',
            '\\' => '\\',
            '"' => '"',
            '\'' => '\'',
            'x' => hex_char(&mut chars, 2)?,
            'u' => hex_char(&mut chars, 4)?,
            '\n' => {
                let rest = chars.as_str().trim_start_matches([' ', '\t', '\r', '\n']);
                chars = rest.chars();
                continue;
            }
            _ => return None,
        };
        out.push(escaped);
    }
    Some(out)
}

fn hex_char(chars: &mut std::str::Chars<'_>, digits: usize) -> Option<char> {
    let hex: String = chars.by_ref().take(digits).collect();
    if hex.len() != digits {
        return None;
    }
    char::from_u32(u32::from_str_radix(&hex, 16).ok()?)
}

fn parse_arm_routes(pat_comments: &str, pat_code: &str) -> Option<Vec<String>> {
    let mut routes = Vec::new();
    let mut start = 0;
    for (idx, byte) in pat_code.bytes().enumerate() {
        if byte == b'|' {
            routes.push(parse_route_literal(&pat_comments[start..idx])?);
            start = idx + 1;
        }
    }
    routes.push(parse_route_literal(&pat_comments[start..])?);
    (!routes.is_empty()).then_some(routes)
}

fn column_of_offset(source: &str, pos: usize) -> usize {
    let line_start = source[..pos].rfind('\n').map_or(0, |idx| idx + 1);
    source[line_start..pos].chars().count()
}

fn is_standalone_keyword(stripped_all: &str, idx: usize, kw: &str) -> bool {
    if !stripped_all[idx..].starts_with(kw) {
        return false;
    }
    let before = stripped_all[..idx].chars().next_back();
    let after = stripped_all[idx + kw.len()..].chars().next();
    let is_ident = |ch: char| is_lean_id_rest(ch) || matches!(ch, '«' | '»');
    before.is_none_or(|c| !is_ident(c)) && after.is_none_or(|c| !is_ident(c))
}

fn next_non_ws_is_alt_pipe(stripped_all: &str, idx: usize) -> bool {
    let rest = stripped_all[idx..].trim_start();
    rest.starts_with('|') && !rest.starts_with("||") && !rest.starts_with("|>")
}

fn find_next_arm_pipe(
    source: &str,
    stripped_all: &str,
    from: usize,
    outer_pipe_col: usize,
) -> Option<usize> {
    let bytes = stripped_all.as_bytes();
    let mut depth = 0usize;
    let mut in_nested_alts = false;
    let mut at_line_start = false;
    let mut idx = from;
    while idx < bytes.len() {
        let b = bytes[idx];
        if b == b'\n' {
            at_line_start = true;
            idx += 1;
            continue;
        }
        if at_line_start && !b.is_ascii_whitespace() {
            at_line_start = false;
            if depth == 0 && column_of_offset(source, idx) <= outer_pipe_col {
                in_nested_alts = false;
            }
        }
        if stripped_all[idx..].starts_with('⟨') || matches!(b, b'(' | b'[' | b'{') {
            depth += 1;
        } else if stripped_all[idx..].starts_with('⟩') || matches!(b, b')' | b']' | b'}') {
            depth = depth.saturating_sub(1);
        } else if depth == 0 && is_standalone_keyword(stripped_all, idx, "match") {
            in_nested_alts = true;
            idx += "match".len();
            continue;
        } else if depth == 0
            && is_standalone_keyword(stripped_all, idx, "fun")
            && next_non_ws_is_alt_pipe(stripped_all, idx + "fun".len())
        {
            in_nested_alts = true;
            idx += "fun".len();
            continue;
        } else if depth == 0
            && is_standalone_keyword(stripped_all, idx, "λ")
            && next_non_ws_is_alt_pipe(stripped_all, idx + 'λ'.len_utf8())
        {
            in_nested_alts = true;
            idx += 'λ'.len_utf8();
            continue;
        } else if b == b'|'
            && depth == 0
            && !in_nested_alts
            && idx > from
            && bytes[idx - 1].is_ascii_whitespace()
            && bytes.get(idx + 1).is_none_or(u8::is_ascii_whitespace)
        {
            return Some(idx);
        }
        idx += stripped_all[idx..].chars().next().map_or(1, char::len_utf8);
    }
    None
}

fn parse_dispatch_arms(
    source: &str,
    stripped_all: &str,
    comments_only: &str,
) -> Option<(Vec<DispatchArm>, usize)> {
    let restored_all = restore_escaped_idents(source, stripped_all);
    let tokens = lean_code_tokens_with_offsets(source, &restored_all);
    let match_pos = tokens.windows(3).position(|w| {
        w[0].2 == "match" && w[2].2 == "with" && parse_lean_ident_segment(w[1].2) == Some("slug")
    })?;
    let start = tokens[match_pos + 2].1;
    parse_arms_from(source, stripped_all, comments_only, &restored_all, start)
}

/// A route table: the scrutinee and string-route arms of a `match`, and the offset of that
/// `match` keyword.
struct RouteTable {
    scrutinee: String,
    arms: Vec<DispatchArm>,
    match_offset: usize,
}

/// String-route arms of the first `match <ident> with` inside `region` that parses as a route
/// table. Other matches in the same declaration, such as one on a parse result, are skipped.
fn parse_route_arms_in(
    source: &str,
    stripped_all: &str,
    comments_only: &str,
    restored_all: &str,
    region: &Range<usize>,
) -> Option<RouteTable> {
    lean_code_tokens_with_offsets(source, restored_all)
        .windows(3)
        .filter(|w| region.contains(&w[0].0) && w[0].2 == "match" && w[2].2 == "with")
        .find_map(|w| {
            let scrutinee = canonical_lean_ident_segment(parse_lean_ident_segment(w[1].2)?);
            parse_arms_from(source, stripped_all, comments_only, restored_all, w[2].1)
                .map(|(arms, _)| arms)
                .filter(|arms| !arms.is_empty())
                .map(|arms| RouteTable {
                    scrutinee,
                    arms,
                    match_offset: w[0].0,
                })
        })
}

fn parse_arms_from(
    source: &str,
    stripped_all: &str,
    comments_only: &str,
    restored_all: &str,
    start: usize,
) -> Option<(Vec<DispatchArm>, usize)> {
    let mut pos = start;
    let mut arms = Vec::new();
    loop {
        let rel_pipe = restored_all[pos..]
            .bytes()
            .position(|b| !b.is_ascii_whitespace())?;
        let pipe = pos + rel_pipe;
        let bytes = restored_all.as_bytes();
        if bytes[pipe] != b'|' || matches!(bytes.get(pipe + 1), Some(b'|' | b'>')) {
            return None;
        }
        let arrow = pipe + 1 + stripped_all[pipe + 1..].find("=>")?;
        let pat_comments = &comments_only[pipe + 1..arrow];
        let pat_code = &stripped_all[pipe + 1..arrow];
        let pat_trimmed = pat_comments.trim();
        if !pat_code.contains('|')
            && (pat_trimmed == "_" || parse_lean_ident_segment(pat_trimmed).is_some())
        {
            return Some((arms, horizontal_line_start(source, pipe)));
        }
        let routes = parse_arm_routes(pat_comments, pat_code)?;
        let outer_pipe_col = column_of_offset(source, pipe);
        let next_pipe = find_next_arm_pipe(source, stripped_all, arrow + 2, outer_pipe_col)?;
        let span_end = horizontal_line_start(source, next_pipe);
        if source[arrow + 2..span_end].trim().is_empty() {
            return None;
        }
        let rhs_src = &source[arrow + 2..span_end];
        let rhs_code = &restored_all[arrow + 2..span_end];
        let code_tokens: Vec<String> = lean_code_tokens(rhs_src, rhs_code)
            .into_iter()
            .map(str::to_owned)
            .collect();
        let imps: Vec<SpecImport> = code_tokens
            .iter()
            .flat_map(|tok| lean_ident_segments(tok))
            .filter_map(split_eval_wire_ref)
            .collect();
        let uses_input_json =
            arm_uses_outer_input_json(rhs_code, column_of_offset(source, arrow + 2));
        let span = horizontal_line_start(source, pipe)..span_end;
        let raw_arm = source[span.clone()]
            .trim_end_matches([' ', '\t', '\r', '\n'])
            .to_owned();
        arms.push(DispatchArm {
            routes,
            raw_arm,
            rhs_code: rhs_code.to_owned(),
            code_tokens,
            uses_input_json,
            imps,
            span,
        });
        pos = next_pipe;
    }
}

fn dispatch_input_binder_span(source: &str, stripped_all: &str) -> Option<(Range<usize>, bool)> {
    let restored = restore_escaped_idents(source, stripped_all);
    let tokens = lean_code_tokens_with_offsets(source, &restored);
    let def_idx = tokens
        .windows(2)
        .position(|w| w[0].2 == "def" && w[1].2 == "dispatchSpec")?;
    let sig_start = tokens[def_idx + 1].1;
    let body_offset = tokens[def_idx + 2..]
        .iter()
        .find(|(_, _, tok)| *tok == ":=" || tok.starts_with(":="))
        .map_or(source.len(), |&(s, _, _)| s);
    let sig_restored = &restored[sig_start..body_offset];
    let subtokens = code_subtokens(sig_restored, column_of_offset(source, sig_start));
    let mut depth = 0usize;
    let mut i = 0;
    while i < subtokens.len() {
        match subtokens[i].kind {
            CodeTokKind::Open => depth += 1,
            CodeTokKind::Close => depth = depth.saturating_sub(1),
            CodeTokKind::Word(w) if depth == 1 => {
                if let Some(ident @ ("inputJson" | "_inputJson")) = parse_lean_ident_segment(w)
                    && matches!(
                        subtokens.get(i + 1).map(|t| t.kind),
                        Some(CodeTokKind::Colon)
                    )
                    && let Some(CodeTokKind::Word(ty)) = subtokens.get(i + 2).map(|t| t.kind)
                    && matches!(
                        canonical_lean_name(ty).as_deref(),
                        Some("Json" | "Lean.Json")
                    )
                    && matches!(
                        subtokens.get(i + 3).map(|t| t.kind),
                        Some(CodeTokKind::Close)
                    )
                {
                    let start = sig_start + subtokens[i].byte_offset;
                    return Some((start..start + w.len(), ident == "_inputJson"));
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// The dispatcher's input binder after arms were pruned. Pruning only removes uses, so an
/// `_inputJson` that built before stays, and `inputJson` becomes `_inputJson` only when the scope
/// tracker finds no remaining use. The tracker is never trusted to add a use, because a wrong
/// guess there breaks `lake build --wfail` on a file that built.
fn settle_input_binder(source: &str) -> Result<String, String> {
    let stripped = strip_lean_comments_and_literals(source)?;
    let comments = strip_comments_keep_idents(source)?;
    let Some((_, has_underscore)) = dispatch_input_binder_span(source, &stripped) else {
        return Ok(source.to_owned());
    };
    if has_underscore {
        return Ok(source.to_owned());
    }
    let used = parse_dispatch_arms(source, &stripped, &comments)
        .is_none_or(|(arms, _)| arms.iter().any(|arm| arm.uses_input_json));
    Ok(rewrite_dispatch_input_binder(source, &stripped, used))
}

fn rewrite_dispatch_input_binder(source: &str, stripped_all: &str, uses_input: bool) -> String {
    let Some((span, _)) = dispatch_input_binder_span(source, stripped_all) else {
        return source.to_owned();
    };
    let replacement = if uses_input {
        "inputJson"
    } else {
        "_inputJson"
    };
    if &source[span.clone()] == replacement {
        return source.to_owned();
    }
    format!(
        "{}{replacement}{}",
        &source[..span.start],
        &source[span.end..]
    )
}

struct MainDispatch {
    spec_imports: Vec<HeaderImport>,
    arms: Vec<DispatchArm>,
    /// Whether the oracle reads negative numbers, for features with an `Int` field.
    signed: bool,
}

/// The line of `processLine` that rejects every negative number, and the one that leaves the
/// sign to the types of each field.
const UNSIGNED_TOKENS: &str = "    validateRawNumberTokens false line\n";
const SIGNED_TOKENS: &str = "    validateRawNumberTokens true line\n";

impl MainDispatch {
    fn render(&self) -> String {
        let mut imports = vec![
            String::from("import Lean.Data.Json"),
            String::from("import Specs.OracleWire"),
        ];
        let mut seen_specs = BTreeSet::from([String::from("OracleWire")]);
        let mut seen_other = BTreeSet::from([String::from("import Lean.Data.Json")]);
        for imp in &self.spec_imports {
            if let Some(spec) = &imp.spec {
                if seen_specs.insert(spec.canonical_key.clone()) {
                    imports.push(imp.render_plain());
                }
            } else {
                let line = imp.render_plain();
                if seen_other.insert(line.clone()) {
                    imports.push(line);
                }
            }
        }
        let body_arms: Vec<&str> = self.arms.iter().map(DispatchArm::render).collect();
        let mut base = empty_generated_main_lean().replace(
            "import Lean.Data.Json\nimport Specs.OracleWire",
            &imports.join("\n"),
        );
        if self.arms.iter().any(|arm| arm.uses_input_json) {
            base = base.replace("(_inputJson : Json)", "(inputJson : Json)");
        }
        if self.signed {
            base = base.replace(UNSIGNED_TOKENS, SIGNED_TOKENS);
        }
        if body_arms.is_empty() {
            base
        } else {
            base.replace(
                "  match slug with\n",
                &format!("  match slug with\n{}\n", body_arms.join("\n")),
            )
        }
    }
}

fn main_dispatch(
    source: &str,
    spec_sources: &[SpecSource],
    specs_entry: Option<&SpecsEntry>,
    active_modules: &BTreeSet<String>,
) -> Option<MainDispatch> {
    if !is_generated_bdd_main(source).ok()? {
        return None;
    }
    let stripped_all = strip_lean_comments_and_literals(source).ok()?;
    let comments_only = strip_comments_keep_idents(source).ok()?;
    let (preamble, header_imports, _) = parse_header(source, &stripped_all);
    if preamble.has_module {
        return None;
    }
    let reachable = validate_and_collect_reachable(
        preamble.has_module,
        &header_imports,
        specs_entry,
        spec_sources,
        active_modules,
        Path::new("formal/Main.lean"),
    )
    .ok()?;
    let (parsed_arms, _) = parse_dispatch_arms(source, &stripped_all, &comments_only)?;
    let uses_input = parsed_arms.iter().any(|arm| arm.uses_input_json);
    let (_, has_underscore) = dispatch_input_binder_span(source, &stripped_all)?;
    if uses_input == has_underscore {
        return None;
    }
    let mut routes = BTreeSet::new();
    for arm in &parsed_arms {
        if arm.imps.is_empty()
            || arm.imps.iter().any(|target| {
                target.fs_stem != "OracleWire"
                    && !declares_eval_wire_target(
                        spec_sources,
                        &reachable,
                        active_modules,
                        target,
                        Some((source, &stripped_all)),
                    )
            })
        {
            return None;
        }
        for route in &arm.routes {
            if !routes.insert(route.clone()) {
                return None;
            }
        }
    }
    Some(MainDispatch {
        spec_imports: header_imports,
        arms: parsed_arms,
        signed: stripped_all
            .lines()
            .any(|line| line.trim() == SIGNED_TOKENS.trim()),
    })
}

pub(crate) struct MainRouteMap {
    pub(crate) entry: String,
    pub(crate) routes: BTreeMap<String, Option<String>>,
    /// Set when no route of the entry can be credited to any spec, with the reason.
    pub(crate) unproven: Option<String>,
}

impl MainRouteMap {
    pub(crate) fn unproven(entry: &Path, reason: String) -> Self {
        Self {
            entry: entry.display().to_string(),
            routes: BTreeMap::new(),
            unproven: Some(reason),
        }
    }
}

struct TopDecl {
    qualified: String,
    namespace: Vec<String>,
    region: Range<usize>,
    callees: Vec<String>,
}

enum DeclScope {
    Namespace(Vec<String>),
    Section,
}

fn open_namespace(scopes: &[DeclScope]) -> Vec<String> {
    scopes
        .iter()
        .filter_map(|scope| match scope {
            DeclScope::Namespace(parts) => Some(parts.iter().cloned()),
            DeclScope::Section => None,
        })
        .flatten()
        .collect()
}

fn lean_name_parts(word: &str) -> Vec<String> {
    split_lean_dots(word)
        .unwrap_or_default()
        .into_iter()
        .filter_map(parse_lean_ident_segment)
        .map(canonical_lean_ident_segment)
        .collect()
}

/// Top-level `def` and `abbrev` declarations with their namespace, source span and the
/// identifiers they mention.
fn top_level_decls(restored_all: &str) -> Vec<TopDecl> {
    let tokens = code_subtokens(restored_all, 0);
    let mut decls: Vec<TopDecl> = Vec::new();
    let mut scopes = Vec::new();
    let mut current: Option<TopDecl> = None;
    let mut close = |current: &mut Option<TopDecl>, end: usize| {
        if let Some(mut decl) = current.take() {
            decl.region.end = end;
            decls.push(decl);
        }
    };
    let mut i = 0;
    while i < tokens.len() {
        let tok = tokens[i];
        let next = tokens.get(i + 1).and_then(|t| match t.kind {
            CodeTokKind::Word(w) => Some(w),
            _ => None,
        });
        let CodeTokKind::Word(w) = tok.kind else {
            i += 1;
            continue;
        };
        match (w, next) {
            ("def" | "abbrev", Some(name)) => {
                close(&mut current, tok.byte_offset);
                let mut qualified = open_namespace(&scopes);
                qualified.extend(lean_name_parts(name));
                // Lean resolves a body of `def A.f` inside namespace `A` as well.
                let namespace = qualified[..qualified.len().saturating_sub(1)].to_vec();
                current = Some(TopDecl {
                    qualified: qualified.join("."),
                    namespace,
                    region: tok.byte_offset..restored_all.len(),
                    callees: Vec::new(),
                });
                i += 2;
                continue;
            }
            ("namespace", Some(name)) => {
                close(&mut current, tok.byte_offset);
                scopes.push(DeclScope::Namespace(lean_name_parts(name)));
                i += 2;
                continue;
            }
            ("section", _) => {
                close(&mut current, tok.byte_offset);
                scopes.push(DeclScope::Section);
            }
            ("end", _) if tok.col == 0 => {
                close(&mut current, tok.byte_offset);
                scopes.pop();
            }
            (
                "theorem" | "lemma" | "example" | "structure" | "inductive" | "class" | "instance"
                | "open" | "mutual" | "initialize" | "builtin_initialize",
                _,
            ) if tok.col == 0 => close(&mut current, tok.byte_offset),
            _ => {
                if let Some(decl) = current.as_mut() {
                    decl.callees.extend(
                        lean_ident_segments(w)
                            .into_iter()
                            .filter(|ident| !is_lean_keyword(ident))
                            .map(str::to_owned),
                    );
                }
            }
        }
        i += 1;
    }
    close(&mut current, restored_all.len());
    decls
}

/// Resolves an identifier used inside `namespace` the way Lean does for names declared in this
/// file: innermost namespace first, then the root. A name that only an `open` could supply stays
/// unresolved, because the declaration it reaches may live in another module.
fn resolve_decl<'a>(
    ident: &str,
    namespace: &[String],
    names: &'a BTreeSet<String>,
) -> Option<&'a String> {
    let key = canonical_lean_name(ident)?;
    if let Some(rooted) = key.strip_prefix("_root_.") {
        return names.get(rooted);
    }
    (0..=namespace.len()).rev().find_map(|depth| {
        let candidate = if depth == 0 {
            key.clone()
        } else {
            format!("{}.{key}", namespace[..depth].join("."))
        };
        names.get(&candidate)
    })
}

/// Every declaration of this file that `ident` could name, including through an `open`. Used to
/// over-approximate what `main` reaches, so an extra dispatcher is never missed.
fn decl_candidates<'a>(
    ident: &str,
    namespace: &[String],
    names: &'a BTreeSet<String>,
) -> Vec<&'a String> {
    let Some(key) = canonical_lean_name(ident) else {
        return Vec::new();
    };
    let suffix = format!(".{key}");
    let mut found: Vec<&String> = names
        .iter()
        .filter(|name| name.ends_with(&suffix))
        .collect();
    found.extend(resolve_decl(ident, namespace, names));
    found.sort();
    found.dedup();
    found
}

fn reachable_from_main<'a>(decls: &'a [TopDecl], names: &BTreeSet<String>) -> Vec<&'a TopDecl> {
    let mut seen = BTreeSet::from([String::from("main")]);
    let mut queue = vec![String::from("main")];
    while let Some(name) = queue.pop() {
        for decl in decls.iter().filter(|decl| decl.qualified == name) {
            for ident in &decl.callees {
                for callee in decl_candidates(ident, &decl.namespace, names) {
                    if seen.insert(callee.clone()) {
                        queue.push(callee.clone());
                    }
                }
            }
        }
    }
    decls
        .iter()
        .filter(|decl| seen.contains(&decl.qualified))
        .collect()
}

fn is_word(tok: Option<&CodeTok<'_>>, word: &str) -> bool {
    tok.is_some_and(|t| matches!(t.kind, CodeTokKind::Word(w) if w == word))
}

fn simple_ident(tok: Option<&CodeTok<'_>>) -> Option<String> {
    match tok?.kind {
        CodeTokKind::Word(w) => match lean_name_parts(w).as_slice() {
            [only] if !is_lean_keyword(only) => Some(only.clone()),
            _ => None,
        },
        _ => None,
    }
}

/// Names of the explicit parameters of a declaration, in the order a call passes them.
fn explicit_params(region: &str, tokens: &[CodeTok<'_>]) -> Vec<String> {
    let mut params = Vec::new();
    let mut i = 2;
    while let Some(tok) = tokens.get(i) {
        match tok.kind {
            CodeTokKind::Assign | CodeTokKind::Colon => break,
            CodeTokKind::Open => {
                let explicit = region[tok.byte_offset..].starts_with('(');
                let mut depth = 1;
                let mut before_colon = true;
                i += 1;
                while depth > 0 {
                    let Some(inner) = tokens.get(i) else {
                        return params;
                    };
                    match inner.kind {
                        CodeTokKind::Open => depth += 1,
                        CodeTokKind::Close => depth -= 1,
                        CodeTokKind::Colon if depth == 1 => before_colon = false,
                        CodeTokKind::Word(_) if depth == 1 && before_colon && explicit => {
                            params.extend(simple_ident(Some(inner)));
                        }
                        _ => {}
                    }
                    i += 1;
                }
                continue;
            }
            CodeTokKind::Word(_) => params.extend(simple_ident(Some(tok))),
            _ => {}
        }
        i += 1;
    }
    params
}

fn binder_positions(tokens: &[CodeTok<'_>], name: &str) -> Vec<usize> {
    (0..tokens.len())
        .filter(|&i| {
            simple_ident(tokens.get(i)).as_deref() == Some(name)
                && i > 0
                && (matches!(
                    tokens[i - 1].kind,
                    CodeTokKind::Word("let" | "fun" | "λ" | "have" | "for" | "mut")
                        | CodeTokKind::Pipe
                ) || (matches!(tokens[i - 1].kind, CodeTokKind::Open)
                    && matches!(tokens.get(i + 1).map(|t| t.kind), Some(CodeTokKind::Colon))))
        })
        .collect()
}

/// The oracle entry with comments removed, as code with literals kept and as code with literals
/// blanked. Both keep the byte offsets of the original source.
struct EntryCode<'a> {
    with_literals: &'a str,
    restored_all: &'a str,
}

/// The whitespace-normalized line holding the one `let name` binder of `decl`.
fn sole_let_line(
    entry: &EntryCode<'_>,
    decl: &TopDecl,
    tokens: &[CodeTok<'_>],
    name: &str,
) -> Option<String> {
    let [at] = binder_positions(tokens, name)[..] else {
        return None;
    };
    let binder = tokens.get(at.checked_sub(1)?)?;
    if !is_word(Some(binder), "let") {
        return None;
    }
    let code = entry.with_literals;
    let offset = decl.region.start + binder.byte_offset;
    let start = code[..offset].rfind('\n').map_or(0, |i| i + 1);
    let end = code[offset..].find('\n').map_or(code.len(), |i| offset + i);
    Some(
        code[start..end]
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" "),
    )
}

/// The parameter `j` from which `caller` binds `name` once, exactly as the generated oracle binds
/// the request's `spec` string: `let specJson ← getObjField "envelope" "spec" j` and then
/// `let name ← specJson.getStr?`.
fn envelope_slug_source(entry: &EntryCode<'_>, caller: &TopDecl, name: &str) -> Option<String> {
    let region = &entry.restored_all[caller.region.clone()];
    let tokens = code_subtokens(region, 0);
    let slug_line = sole_let_line(entry, caller, &tokens, name)?;
    let spec_json = slug_line
        .strip_prefix(&format!("let {name} ← "))
        .and_then(|rest| rest.strip_suffix(".getStr?"))?;
    envelope_field_source(entry, caller, spec_json, "spec")
}

/// The parameter `j` from which `caller` binds `name` once, exactly as the generated oracle does:
/// `let name ← getObjField "envelope" "<field>" j`, where the body never rebinds `j`.
fn envelope_field_source(
    entry: &EntryCode<'_>,
    caller: &TopDecl,
    name: &str,
    field: &str,
) -> Option<String> {
    let region = &entry.restored_all[caller.region.clone()];
    let tokens = code_subtokens(region, 0);
    let field_line = sole_let_line(entry, caller, &tokens, name)?;
    let body = tokens
        .iter()
        .position(|tok| matches!(tok.kind, CodeTokKind::Assign))
        .unwrap_or(tokens.len());
    explicit_params(region, &tokens).into_iter().find(|j| {
        binder_positions(&tokens[body..], j).is_empty()
            && ["", "OracleWire.", "Specs.OracleWire."].iter().any(|ns| {
                field_line == format!("let {name} ← {ns}getObjField \"envelope\" \"{field}\" {j}")
            })
    })
}

/// Checks that the dispatcher is the generated one: a root declaration with two explicit
/// parameters, whose body is the route `match` on the one every caller binds to the request's
/// `spec` string as the generated oracle does, and whose result every caller returns unchanged.
/// Returns the other parameter, the request input.
fn dispatcher_input(
    entry: &EntryCode<'_>,
    reachable: &[&TopDecl],
    names: &BTreeSet<String>,
    dispatcher: &TopDecl,
    table: &RouteTable,
) -> Result<String, String> {
    let scrutinee = table.scrutinee.as_str();
    let name = &dispatcher.qualified;
    if !dispatcher.namespace.is_empty() {
        return Err(format!(
            "the route table {name} is declared inside a namespace"
        ));
    }
    let region = &entry.restored_all[dispatcher.region.clone()];
    let tokens = code_subtokens(region, 0);
    let params = explicit_params(region, &tokens);
    let index = params
        .iter()
        .position(|param| param == scrutinee)
        .ok_or_else(|| {
            format!("the route `match {scrutinee}` in {name} does not scrutinize a parameter")
        })?;
    let [first, second] = params.as_slice() else {
        return Err(format!("{name} does not take exactly a slug and an input"));
    };
    let input = if index == 0 { second } else { first };
    let body = tokens
        .iter()
        .position(|tok| matches!(tok.kind, CodeTokKind::Assign))
        .unwrap_or(tokens.len());
    if let Some(rebound) = [scrutinee, input.as_str()]
        .into_iter()
        .find(|param| !binder_positions(&tokens[body..], param).is_empty())
    {
        return Err(format!("{name} rebinds {rebound} before its route `match`"));
    }
    let body_is_route_match = tokens.get(body + 1).is_some_and(|tok| {
        matches!(tok.kind, CodeTokKind::Word("match"))
            && dispatcher.region.start + tok.byte_offset == table.match_offset
    });
    if !body_is_route_match {
        return Err(format!(
            "the body of {name} is not its route `match` alone, so parity cannot prove that it returns the evaluator's result unchanged"
        ));
    }
    let mut calls = 0;
    for caller in reachable.iter().filter(|decl| decl.qualified != *name) {
        let region = &entry.restored_all[caller.region.clone()];
        let tokens = code_subtokens(region, 0);
        for (i, tok) in tokens.iter().enumerate() {
            let CodeTokKind::Word(word) = tok.kind else {
                continue;
            };
            if !decl_candidates(word, &caller.namespace, names).contains(&name) {
                continue;
            }
            calls += 1;
            let args = call_args(region, &tokens, i, 2);
            let slug_source = args[index]
                .as_deref()
                .and_then(|slug| envelope_slug_source(entry, caller, slug));
            let Some(envelope) = slug_source else {
                return Err(format!(
                    "cannot prove that {} passes the request's `spec` string to {name} unchanged",
                    caller.qualified
                ));
            };
            let input_source = args[1 - index]
                .as_deref()
                .and_then(|input| envelope_field_source(entry, caller, input, "input"));
            if input_source.as_deref() != Some(envelope.as_str()) {
                return Err(format!(
                    "cannot prove that {} passes the request's `input` value to {name} unchanged",
                    caller.qualified
                ));
            }
            if !call_is_decl_result(region, &tokens, i, 2) {
                return Err(format!(
                    "{} does not return the result of {name} as its own, so parity cannot prove that each reply is the evaluator's result unchanged",
                    caller.qualified
                ));
            }
        }
    }
    if calls == 0 {
        return Err(format!("no declaration reachable from `main` calls {name}"));
    }
    Ok(input.clone())
}

/// A reachable declaration that names a target declaration, a call or a function value alike.
struct Reference<'a> {
    decl: &'a TopDecl,
    tokens: Vec<CodeTok<'a>>,
    found: Vec<usize>,
    /// Whether every name found can only be the target. A name that another declaration could
    /// also resolve to, such as one in an enclosing namespace, proves nothing about the target.
    unique: bool,
}

/// Each reachable declaration that names `target`. The name `target` declares in its own
/// header is not a reference.
fn references<'a>(
    entry: &EntryCode<'a>,
    reachable: &[&'a TopDecl],
    names: &BTreeSet<String>,
    target: &str,
) -> Vec<Reference<'a>> {
    reachable
        .iter()
        .filter_map(|decl| {
            let tokens = code_subtokens(&entry.restored_all[decl.region.clone()], 0);
            let mut unique = true;
            let mut found: Vec<usize> = tokens
                .iter()
                .enumerate()
                .filter(|(_, tok)| {
                    let CodeTokKind::Word(word) = tok.kind else {
                        return false;
                    };
                    let candidates = decl_candidates(word, &decl.namespace, names);
                    let is_target = candidates.iter().any(|name| *name == target);
                    unique &= !is_target || candidates.len() == 1;
                    is_target
                })
                .map(|(at, _)| at)
                .collect();
            if decl.qualified == target && !found.is_empty() {
                found.remove(0);
            }
            (!found.is_empty()).then_some(Reference {
                decl,
                tokens,
                found,
                unique,
            })
        })
        .collect()
}

/// Checks the reply path of the generated oracle after the dispatcher: each declaration that
/// returns the dispatcher's result, `processPayload`, is named only by the generated
/// `processLine`, which replies with the compressed `.ok` value, and each `processLine` is named
/// only where the loop prints its result to standard output.
fn reply_path(
    entry: &EntryCode<'_>,
    reachable: &[&TopDecl],
    names: &BTreeSet<String>,
    dispatcher: &TopDecl,
) -> Result<(), String> {
    let payloads: Vec<&TopDecl> = references(entry, reachable, names, &dispatcher.qualified)
        .into_iter()
        .map(|reference| reference.decl)
        .filter(|decl| decl.qualified != dispatcher.qualified)
        .collect();
    // Reported only after every other reply-path check, which names a more specific cause.
    let mut unreached = None;
    for payload in payloads {
        let name = &payload.qualified;
        let callers = references(entry, reachable, names, name);
        if callers.is_empty() {
            return Err(format!(
                "no declaration reachable from `main` replies with the result of {name}"
            ));
        }
        for caller in callers {
            let line = caller.decl;
            let region = &entry.restored_all[line.region.clone()];
            let proven = match caller.found[..] {
                [call] => caller.unique && is_compressed_reply(region, &caller.tokens, call),
                _ => false,
            };
            if !proven {
                return Err(no_compressed_reply(&line.qualified, name));
            }
            let printers = references(entry, reachable, names, &line.qualified);
            if printers.is_empty() {
                return Err(format!(
                    "no declaration reachable from `main` prints the result of {}",
                    line.qualified
                ));
            }
            for printer in printers {
                let prints = printer.unique
                    && printer.found.iter().all(|&at| {
                        printed_stream(&printer.tokens, at).is_some_and(|stream| {
                            writes_to_stdout(
                                entry,
                                reachable,
                                names,
                                printer.decl,
                                &stream,
                                &mut BTreeSet::new(),
                            )
                        })
                    });
                if !prints {
                    return Err(format!(
                        "{} does not print the result of {} to standard output, so parity cannot prove that each reply is the evaluator's result unchanged",
                        printer.decl.qualified, line.qualified
                    ));
                }
                let loop_name = &printer.decl.qualified;
                let why = match generated_loop_fit(entry, &printer) {
                    LayoutFit::Generated => match main_fit(entry, reachable, names, printer.decl) {
                        LayoutFit::Generated => None,
                        LayoutFit::BodyOnly => Some(String::from(
                            "main is not the entry point `bluffproof compile` generates",
                        )),
                        LayoutFit::Other => Some(format!(
                            "main does not hand every request line to {loop_name}"
                        )),
                    },
                    LayoutFit::BodyOnly => Some(format!(
                        "{loop_name} is not the read loop `bluffproof compile` generates"
                    )),
                    LayoutFit::Other => Some(format!(
                        "{loop_name} does not print the result of {} for every request line",
                        line.qualified
                    )),
                };
                if let Some(why) = why {
                    unreached.get_or_insert(format!(
                        "{why}, so parity cannot prove that each reply is the evaluator's result unchanged"
                    ));
                }
            }
        }
    }
    unreached.map_or(Ok(()), Err)
}

fn no_compressed_reply(caller: &str, payload: &str) -> String {
    format!(
        "{caller} does not reply with the compressed result of {payload}, so parity cannot prove that each reply is the evaluator's result unchanged"
    )
}

/// Whether the declaration `tokens` is the generated `processLine` around its one reference at
/// `call`, read from the layout:
///
/// ```text
/// let outcome : Except String Json := do
///   <statements without `return`>
///   <call> j
/// match outcome with
/// | Except.ok out => out.compress
/// | Except.error msg => <error reply>
/// ```
fn is_compressed_reply(region: &str, tokens: &[CodeTok<'_>], call: usize) -> bool {
    let word_at = |at: usize| match tokens.get(at).map(|tok| tok.kind) {
        Some(CodeTokKind::Word(word)) => Some(word),
        _ => None,
    };
    let Some(body) = tokens
        .iter()
        .position(|tok| matches!(tok.kind, CodeTokKind::Assign))
    else {
        return false;
    };
    let let_at = body + 1;
    let Some(outcome) =
        simple_ident(tokens.get(let_at + 1)).filter(|_| is_word(tokens.get(let_at), "let"))
    else {
        return false;
    };
    let mut at = let_at + 2;
    if matches!(tokens.get(at).map(|tok| tok.kind), Some(CodeTokKind::Colon)) {
        at += 1;
        while word_at(at).is_some() {
            at += 1;
        }
    }
    let assigns = tokens.get(at).is_some_and(|tok| {
        matches!(tok.kind, CodeTokKind::Assign) && region[tok.byte_offset..].starts_with(":=")
    });
    if !assigns || !is_word(tokens.get(at + 1), "do") {
        return false;
    }
    let first = at + 2;
    let let_tok = tokens[let_at];
    let Some(match_at) = (first..tokens.len())
        .find(|&i| tokens[i].line > let_tok.line && tokens[i].col <= let_tok.col)
    else {
        return false;
    };
    let block = &tokens[first..match_at];
    let ends_with_call = call >= first
        && match_at == call + 2
        && simple_ident(tokens.get(call + 1)).is_some()
        && tokens[call + 1].line == tokens[call].line
        && tokens[call].col == tokens[first].col
        && (call == first
            || ends_statement(&tokens[call - 1]) && tokens[call - 1].line < tokens[call].line);
    let returns_early = block
        .iter()
        .any(|tok| matches!(tok.kind, CodeTokKind::Word("return")));
    if !ends_with_call || returns_early || binder_positions(tokens, &outcome).len() != 1 {
        return false;
    }
    if tokens[match_at].col != let_tok.col
        || !is_word(tokens.get(match_at), "match")
        || !is_word(tokens.get(match_at + 1), &outcome)
        || !is_word(tokens.get(match_at + 2), "with")
    {
        return false;
    }
    replies_with_compressed_ok(tokens, match_at + 3)
}

/// Whether the `match` arms from `arms_at` to the end of `tokens` are exactly
/// `| Except.ok out => out.compress` and an `| Except.error msg =>` arm, in either order.
fn replies_with_compressed_ok(tokens: &[CodeTok<'_>], arms_at: usize) -> bool {
    let word_at = |at: usize| match tokens.get(at).map(|tok| tok.kind) {
        Some(CodeTokKind::Word(word)) => Some(word),
        _ => None,
    };
    let Some(pipe) = tokens
        .get(arms_at)
        .filter(|tok| matches!(tok.kind, CodeTokKind::Pipe))
    else {
        return false;
    };
    let mut starts: Vec<usize> = (arms_at..tokens.len())
        .filter(|&i| {
            matches!(tokens[i].kind, CodeTokKind::Pipe)
                && tokens[i].col == pipe.col
                && (i == arms_at || tokens[i - 1].line < tokens[i].line)
        })
        .collect();
    starts.push(tokens.len());
    // The constructor and the binder it names, after the arm's `|`.
    let pattern = |arm: usize, ctor: &str| {
        let qualified = format!("Except.{ctor}");
        if word_at(arm + 1) == Some(qualified.as_str()) {
            Some(arm + 2)
        } else if matches!(
            tokens.get(arm + 1).map(|tok| tok.kind),
            Some(CodeTokKind::Op("."))
        ) && word_at(arm + 2) == Some(ctor)
        {
            Some(arm + 3)
        } else {
            None
        }
        .filter(|&binder| {
            matches!(
                tokens.get(binder + 1).map(|tok| tok.kind),
                Some(CodeTokKind::Arrow)
            )
        })
    };
    let ok_arm = |arm: usize, end: usize| {
        pattern(arm, "ok").is_some_and(|binder| {
            simple_ident(tokens.get(binder)).is_some_and(|out| {
                end == binder + 3 && word_at(binder + 2) == Some(format!("{out}.compress").as_str())
            })
        })
    };
    let error_arm = |arm: usize| pattern(arm, "error").is_some();
    match starts[..] {
        [a, b, end] => (ok_arm(a, b) && error_arm(b)) || (error_arm(a) && ok_arm(b, end)),
        _ => false,
    }
}

/// Whether a line ending in `tok` cannot continue onto the next line at the same column. Lean
/// reads a term left open by `else`, `<|`, `<*` or `=>` on from the next line, even at the
/// column of the `do` statements, so such a line and the next one are a single statement.
fn ends_statement(tok: &CodeTok<'_>) -> bool {
    match tok.kind {
        CodeTokKind::Word(word) => !is_lean_keyword(word),
        CodeTokKind::Close => true,
        _ => false,
    }
}

/// The stream `s` when the reference at `at` is the whole statement `s.putStrLn (<name> x)`.
fn printed_stream(tokens: &[CodeTok<'_>], at: usize) -> Option<String> {
    let put = at.checked_sub(2)?;
    let CodeTokKind::Word(word) = tokens[put].kind else {
        return None;
    };
    let stream = word.strip_suffix(".putStrLn")?;
    let paren = matches!(tokens[put + 1].kind, CodeTokKind::Open);
    let closes = tokens
        .get(at + 2)
        .is_some_and(|tok| matches!(tok.kind, CodeTokKind::Close));
    let starts_line = put == 0 || tokens[put - 1].line < tokens[put].line;
    let ends_line = tokens
        .get(at + 3)
        .is_none_or(|next| next.line > tokens[at + 2].line);
    let simple = matches!(lean_name_parts(stream).as_slice(), [only] if !is_lean_keyword(only));
    let whole = simple
        && paren
        && closes
        && starts_line
        && ends_line
        && simple_ident(tokens.get(at + 1)).is_some()
        && tokens[at + 1].line == tokens[put].line;
    whole.then(|| stream.to_owned())
}

/// The read loop of the generated oracle, in upper case where a name may differ. `REPLY` is the
/// reply function, such as `processLine`. Any other path through a loop, a dead branch, an early
/// exit or a print after the recursive call, could answer a request line without the reply.
const GENERATED_LOOP: &str = "\
def LOOP (STDIN STDOUT : IO.FS.Stream) : IO Unit := do
  let LINE ← STDIN.getLine
  if LINE.isEmpty then
    pure ()
  else
    let TRIMMED := LINE.trimAscii.toString
    if TRIMMED.isEmpty then
      STDOUT.putStrLn (Json.mkObj [(\"error\", toJson \"empty request line\")]).compress
      STDOUT.flush
    else
      STDOUT.putStrLn (REPLY TRIMMED)
      STDOUT.flush
    LOOP STDIN STDOUT
";

/// The generated loop without the empty-line reply, the shape hand-written oracles and test
/// fixtures use.
const UNGUARDED_LOOP: &str = "\
def LOOP (STDIN STDOUT : IO.FS.Stream) : IO Unit := do
  let LINE ← STDIN.getLine
  if LINE.isEmpty then
    pure ()
  else
    let TRIMMED := LINE.trimAscii.toString
    STDOUT.putStrLn (REPLY TRIMMED)
    STDOUT.flush
    LOOP STDIN STDOUT
";

const GENERATED_MAIN: &str = "\
def main : IO Unit := do
  let STDIN ← IO.getStdin
  let STDOUT ← IO.getStdout
  LOOP STDIN STDOUT
";

const LAYOUT_NAMES: [&str; 6] = ["LOOP", "STDIN", "STDOUT", "LINE", "TRIMMED", "REPLY"];

/// Modifiers of the next declaration, which the region of a declaration ends with.
const DECL_MODIFIERS: [&str; 5] = ["private", "protected", "partial", "noncomputable", "unsafe"];

/// How a declaration compares with a generated layout. `BodyOnly` is a declaration whose `do`
/// block is the layout's but whose signature or trailing commands differ, which cannot change
/// the lines that reach the print, so it is reported as a shape mismatch.
enum LayoutFit {
    Generated,
    BodyOnly,
    Other,
}

/// How `printer`, which prints the reply function it names, compares with the generated read
/// loop.
fn generated_loop_fit(entry: &EntryCode<'_>, printer: &Reference<'_>) -> LayoutFit {
    let [at] = printer.found[..] else {
        return LayoutFit::Other;
    };
    let CodeTokKind::Word(reply) = printer.tokens[at].kind else {
        return LayoutFit::Other;
    };
    let code = &entry.with_literals[printer.decl.region.clone()];
    let fits = |body_only: bool| {
        [GENERATED_LOOP, UNGUARDED_LOOP].into_iter().any(|layout| {
            let bound = BTreeMap::from([("REPLY", reply)]);
            if body_only {
                match_layout_body(code, layout, bound)
            } else {
                match_layout(code, layout, bound)
            }
            .is_some_and(|names| names.get("LOOP").is_some_and(|name| *name != reply))
        })
    };
    if fits(false) {
        LayoutFit::Generated
    } else if fits(true) {
        LayoutFit::BodyOnly
    } else {
        LayoutFit::Other
    }
}

/// How `main` compares with the generated entry point. Only `main` and `loop` itself may name
/// `loop`, and `main` only in its call.
fn main_fit(
    entry: &EntryCode<'_>,
    reachable: &[&TopDecl],
    names: &BTreeSet<String>,
    loop_decl: &TopDecl,
) -> LayoutFit {
    let callers = references(entry, reachable, names, &loop_decl.qualified);
    let mut fit = None;
    for caller in &callers {
        if caller.decl.qualified == loop_decl.qualified {
            continue;
        }
        if caller.decl.qualified != "main" || !caller.unique || fit.is_some() {
            return LayoutFit::Other;
        }
        let [at] = caller.found[..] else {
            return LayoutFit::Other;
        };
        let CodeTokKind::Word(name) = caller.tokens[at].kind else {
            return LayoutFit::Other;
        };
        let code = &entry.with_literals[caller.decl.region.clone()];
        let want = code_subtokens(GENERATED_MAIN, 0);
        // The call is the first of the last three tokens, `LOOP STDIN STDOUT`.
        let call = want.len() - 3;
        let bound = || BTreeMap::from([("LOOP", name)]);
        let body_call =
            body_start(GENERATED_MAIN, &want).zip(body_start(code, &code_subtokens(code, 0)));
        fit = Some(
            if at == call && match_layout(code, GENERATED_MAIN, bound()).is_some() {
                LayoutFit::Generated
            } else if body_call
                .is_some_and(|(want_body, got_body)| at + want_body == call + got_body)
                && match_layout_body(code, GENERATED_MAIN, bound()).is_some()
            {
                LayoutFit::BodyOnly
            } else {
                return LayoutFit::Other;
            },
        );
    }
    fit.unwrap_or(LayoutFit::Other)
}

/// The index of the first token after the first `:= do` of `tokens`, read from `src`.
fn body_start(src: &str, tokens: &[CodeTok<'_>]) -> Option<usize> {
    tokens
        .windows(2)
        .position(|pair| {
            matches!(pair[0].kind, CodeTokKind::Assign)
                && src[pair[0].byte_offset..].starts_with(":=")
                && matches!(pair[1].kind, CodeTokKind::Word("do"))
        })
        .map(|at| at + 2)
}

/// The names `code` gives the upper-case names of `layout` when it is `layout` token for token:
/// the same words, symbols and literals, the same line breaks, the same spacing within a line
/// and the same order of line indents, so that Lean reads the same blocks. Distinct names stay
/// distinct. Only the modifiers of the next declaration may follow.
fn match_layout<'a>(
    code: &'a str,
    layout: &str,
    bound: BTreeMap<&'static str, &'a str>,
) -> Option<BTreeMap<&'static str, &'a str>> {
    let want = code_subtokens(layout, 0);
    let got = code_subtokens(code, 0);
    if got.len() < want.len() {
        return None;
    }
    let (got, rest) = got.split_at(want.len());
    let tail_ok = rest
        .first()
        .is_none_or(|first| first.col == 0 && line_first_after(got, first))
        && rest
            .iter()
            .all(|tok| matches!(tok.kind, CodeTokKind::Word(w) if DECL_MODIFIERS.contains(&w)));
    if !tail_ok {
        return None;
    }
    same_tokens(layout, &want, code, got, bound)
}

/// Like `match_layout` for the `do` block of `layout` alone: what comes before the block may
/// differ, and so may what follows it from the next line at column 0, past the end of the block.
fn match_layout_body<'a>(
    code: &'a str,
    layout: &str,
    bound: BTreeMap<&'static str, &'a str>,
) -> Option<BTreeMap<&'static str, &'a str>> {
    let want = code_subtokens(layout, 0);
    let got = code_subtokens(code, 0);
    let want = &want[body_start(layout, &want)?..];
    let got = &got[body_start(code, &got)?..];
    if got.len() < want.len() {
        return None;
    }
    let (got, rest) = got.split_at(want.len());
    let ends_block = rest
        .first()
        .is_none_or(|first| first.col == 0 && line_first_after(got, first));
    if !ends_block {
        return None;
    }
    same_tokens(layout, want, code, got, bound)
}

/// The names `got`, tokens of `code`, gives the upper-case names of `want`, tokens of `layout`,
/// when the two are the same token for token, line for line and in the order of their indents.
fn same_tokens<'a>(
    layout: &str,
    want: &[CodeTok<'_>],
    code: &'a str,
    got: &[CodeTok<'a>],
    mut bound: BTreeMap<&'static str, &'a str>,
) -> Option<BTreeMap<&'static str, &'a str>> {
    for (i, (w, g)) in want.iter().zip(got).enumerate() {
        let same = match (w.kind, g.kind) {
            (CodeTokKind::Word(pattern), CodeTokKind::Word(word)) => {
                bind_layout_word(pattern, word, &mut bound)
            }
            (CodeTokKind::Op(a), CodeTokKind::Op(b)) => a == b,
            (a, b) => {
                std::mem::discriminant(&a) == std::mem::discriminant(&b)
                    && layout[w.byte_offset..].chars().next()
                        == code[g.byte_offset..].chars().next()
            }
        };
        if !same {
            return None;
        }
        if i > 0 {
            let same_line = |toks: &[CodeTok<'_>]| toks[i].line == toks[i - 1].line;
            if same_line(want) != same_line(got) {
                return None;
            }
            if same_line(got)
                && layout[token_end(layout, &want[i - 1])..w.byte_offset]
                    != code[token_end(code, &got[i - 1])..g.byte_offset]
            {
                return None;
            }
        }
    }
    let starts: Vec<usize> = (0..want.len())
        .filter(|&i| i == 0 || want[i].line != want[i - 1].line)
        .collect();
    let indents_agree = starts.iter().all(|&a| {
        starts
            .iter()
            .all(|&b| want[a].col.cmp(&want[b].col) == got[a].col.cmp(&got[b].col))
    });
    indents_agree.then_some(bound)
}

fn line_first_after(matched: &[CodeTok<'_>], next: &CodeTok<'_>) -> bool {
    matched.last().is_none_or(|last| last.line < next.line)
}

/// The byte just past the token `tok` of `src`.
fn token_end(src: &str, tok: &CodeTok<'_>) -> usize {
    let len = match tok.kind {
        CodeTokKind::Word(text) | CodeTokKind::Op(text) => text.len(),
        _ if src[tok.byte_offset..].starts_with(":=")
            || src[tok.byte_offset..].starts_with("=>") =>
        {
            2
        }
        _ => src[tok.byte_offset..]
            .chars()
            .next()
            .map_or(0, char::len_utf8),
    };
    tok.byte_offset + len
}

/// Whether `word` matches the layout word `pattern`. An upper-case name in the first segment of
/// `pattern` matches a plain identifier, the same one at every use and a different one from
/// every other name.
fn bind_layout_word<'a>(
    pattern: &str,
    word: &'a str,
    bound: &mut BTreeMap<&'static str, &'a str>,
) -> bool {
    let (head, rest) = pattern
        .split_once('.')
        .map_or((pattern, None), |(head, rest)| (head, Some(rest)));
    let Some(&slot) = LAYOUT_NAMES.iter().find(|name| **name == head) else {
        return pattern == word;
    };
    let (name, word_rest) = match rest {
        None => (word, None),
        Some(_) => match word.split_once('.') {
            Some((name, word_rest)) => (name, Some(word_rest)),
            None => return false,
        },
    };
    let plain = matches!(lean_name_parts(name).as_slice(), [only] if only == name && !is_lean_keyword(name));
    if rest != word_rest || !plain {
        return false;
    }
    match bound.get(slot) {
        Some(known) => *known == name,
        None if bound.values().any(|known| *known == name) => false,
        None => {
            bound.insert(slot, name);
            true
        }
    }
}

/// Whether `stream` in `decl` is the process's standard output: bound once by
/// `let stream ← IO.getStdout`, or a parameter that every call of `decl` passes such a stream.
/// A recursive call that passes the parameter on is assumed to keep it.
fn writes_to_stdout(
    entry: &EntryCode<'_>,
    reachable: &[&TopDecl],
    names: &BTreeSet<String>,
    decl: &TopDecl,
    stream: &str,
    visiting: &mut BTreeSet<(String, String)>,
) -> bool {
    if !visiting.insert((decl.qualified.clone(), stream.to_owned())) {
        return true;
    }
    let region = &entry.restored_all[decl.region.clone()];
    let tokens = code_subtokens(region, 0);
    let body = tokens
        .iter()
        .position(|tok| matches!(tok.kind, CodeTokKind::Assign))
        .unwrap_or(tokens.len());
    match binder_positions(&tokens[body..], stream).len() {
        0 => {}
        1 => {
            return sole_let_line(entry, decl, &tokens, stream)
                .is_some_and(|line| line == format!("let {stream} ← IO.getStdout"));
        }
        _ => return false,
    }
    let params = explicit_params(region, &tokens);
    let Some(index) = params.iter().position(|param| param == stream) else {
        return false;
    };
    let callers = references(entry, reachable, names, &decl.qualified);
    !callers.is_empty()
        && callers.into_iter().all(|caller| {
            let region = &entry.restored_all[caller.decl.region.clone()];
            caller.unique
                && caller.found.into_iter().all(|at| {
                    call_args(region, &caller.tokens, at, params.len())[index]
                        .as_deref()
                        .is_some_and(|passed| {
                            writes_to_stdout(entry, reachable, names, caller.decl, passed, visiting)
                        })
                })
        })
}

/// Whether the call to `tokens[callee]` with `count` plain arguments is the whole result of the
/// declaration `tokens` come from. The call must sit in tail position, read from the layout: the
/// last statement of a `do` block, a `then` or `else` branch, or a `match` arm, each in turn in
/// tail position, up to the body. After the call only the closing branches of those constructs
/// (`else`, another arm) and the next top-level command may follow. Anything that could use the
/// result, such as `match`, `<$>`, `>>=`, `|>.`, a wrapping call, a binding, a later statement or
/// a `return`, fails. Branches that never reach the call are not checked.
fn call_is_decl_result(region: &str, tokens: &[CodeTok<'_>], callee: usize, count: usize) -> bool {
    let is_paren = |at: usize| {
        tokens.get(at).is_some_and(|tok| {
            matches!(tok.kind, CodeTokKind::Open) && region[tok.byte_offset..].starts_with('(')
        })
    };
    let is_close = |at: usize| {
        tokens
            .get(at)
            .is_some_and(|tok| matches!(tok.kind, CodeTokKind::Close))
    };
    let outer = (0..callee).rev().take_while(|&at| is_paren(at)).count();
    let start = callee - outer;
    let mut end = callee + 1;
    for _ in 0..count {
        let mut depth = 0;
        while is_paren(end) {
            depth += 1;
            end += 1;
        }
        if simple_ident(tokens.get(end)).is_none() {
            return false;
        }
        end += 1;
        for _ in 0..depth {
            if !is_close(end) {
                return false;
            }
            end += 1;
        }
    }
    for _ in 0..outer {
        if !is_close(end) {
            return false;
        }
        end += 1;
    }
    let Some(body) = tokens
        .iter()
        .position(|tok| matches!(tok.kind, CodeTokKind::Assign))
    else {
        return false;
    };
    let returns_early = tokens
        .iter()
        .any(|tok| matches!(tok.kind, CodeTokKind::Word("return")));
    if start <= body || returns_early {
        return false;
    }
    let mut depth = 0_i32;
    for tok in &tokens[body + 1..start] {
        match tok.kind {
            CodeTokKind::Open => depth += 1,
            CodeTokKind::Close => depth -= 1,
            _ => {}
        }
    }
    depth == 0 && nothing_follows_tail(tokens, start, end) && tail_chain(tokens, body, start)
}

fn line_first(tokens: &[CodeTok<'_>], at: usize) -> bool {
    at == 0 || tokens[at - 1].line < tokens[at].line
}

/// Whether only the branches that close the constructs around the tail span `start..end` follow
/// it: each later line that starts at or left of the innermost open column is an `else` or a
/// `match` arm, until the next top-level command in column 0.
fn nothing_follows_tail(tokens: &[CodeTok<'_>], start: usize, end: usize) -> bool {
    let mut open_col = tokens[start].col;
    for (offset, tok) in tokens[end..].iter().enumerate() {
        let at = end + offset;
        let first = line_first(tokens, at);
        if offset == 0 && (!first || tok.col > open_col) {
            return false;
        }
        if !first || tok.col > open_col {
            continue;
        }
        match tok.kind {
            CodeTokKind::Word(_) | CodeTokKind::Op(_) if tok.col == 0 => {
                return matches!(tok.kind, CodeTokKind::Word(_))
                    || matches!(tok.kind, CodeTokKind::Op(op) if op.starts_with('@'));
            }
            CodeTokKind::Word("else") | CodeTokKind::Pipe => open_col = tok.col,
            _ => return false,
        }
    }
    true
}

/// Whether the expression that starts at `tokens[head]` is the declaration's result: walks out
/// through the blocks and branches that hold it until it reaches the body `:=` at `body`.
fn tail_chain(tokens: &[CodeTok<'_>], body: usize, mut head: usize) -> bool {
    let word = |at: usize, wanted: &str| {
        tokens
            .get(at)
            .is_some_and(|tok| matches!(tok.kind, CodeTokKind::Word(w) if w == wanted))
    };
    let line_start = |at: usize| (0..=at).rev().find(|&i| line_first(tokens, i)).unwrap_or(0);
    // The `if` an `else` at the start of its line closes: the nearest earlier line that starts in
    // the same column with `if`, past `else if` lines of the same chain.
    let if_of_else = |at: usize| {
        let col = tokens[at].col;
        (0..at)
            .rev()
            .filter(|&i| line_first(tokens, i) && tokens[i].col <= col)
            .find(|&i| !(tokens[i].col == col && word(i, "else")))
            .filter(|&i| tokens[i].col == col && word(i, "if"))
    };
    loop {
        let Some(prev) = head.checked_sub(1) else {
            return false;
        };
        let opener = if tokens[prev].line == tokens[head].line {
            prev
        } else {
            let col = tokens[head].col;
            let mut first = head;
            for at in (0..head).rev().filter(|&at| line_first(tokens, at)) {
                match tokens[at].col.cmp(&col) {
                    std::cmp::Ordering::Greater => {}
                    std::cmp::Ordering::Equal => first = at,
                    std::cmp::Ordering::Less => break,
                }
            }
            if head != first {
                // A statement continues onto the next line after an operator, a binder or a
                // keyword, so only a word or a closing bracket ends the one before.
                let ends_statement = match tokens[prev].kind {
                    CodeTokKind::Word(w) => !lean_name_parts(w)
                        .first()
                        .is_some_and(|part| is_lean_keyword(part)),
                    CodeTokKind::Close => true,
                    _ => false,
                };
                if !ends_statement {
                    return false;
                }
            }
            let Some(opener) = first.checked_sub(1) else {
                return false;
            };
            opener
        };
        head = match tokens[opener].kind {
            CodeTokKind::Assign => return opener == body,
            CodeTokKind::Word("do") => {
                if opener == body + 1 {
                    return true;
                }
                opener
            }
            CodeTokKind::Word("then") => {
                let at = line_start(opener);
                if word(at, "if") {
                    at
                } else if word(at, "else") {
                    match if_of_else(at) {
                        Some(found) => found,
                        None => return false,
                    }
                } else {
                    return false;
                }
            }
            CodeTokKind::Word("else") if line_first(tokens, opener) => match if_of_else(opener) {
                Some(found) => found,
                None => return false,
            },
            CodeTokKind::Arrow => {
                let arm = line_start(opener);
                if !matches!(tokens[arm].kind, CodeTokKind::Pipe) {
                    return false;
                }
                let col = tokens[arm].col;
                let found = (0..arm)
                    .rev()
                    .filter(|&i| line_first(tokens, i) && tokens[i].col <= col)
                    .find(|&i| {
                        !(tokens[i].col == col && matches!(tokens[i].kind, CodeTokKind::Pipe))
                    })
                    .filter(|&i| word(i, "match"));
                match found {
                    Some(found) => found,
                    None => return false,
                }
            }
            _ => return false,
        };
    }
}

/// The `count` arguments of the call to `tokens[callee]`. An argument is `Some` when it is a plain
/// identifier, bare or wrapped in parentheses only, followed by the next argument or, for the last
/// one, by the end of the call: `(slug)` passes the same binding as `slug`, while `(f slug)`,
/// `(slug).field` or `slug |>.f` pass something else. After the first argument that is not plain,
/// every argument is `None`. Parentheses around the whole call are allowed. This checks the
/// arguments only. `call_is_decl_result` checks what the caller does with the result.
fn call_args(
    region: &str,
    tokens: &[CodeTok<'_>],
    callee: usize,
    count: usize,
) -> Vec<Option<String>> {
    let is_paren = |tok: &CodeTok<'_>| {
        matches!(tok.kind, CodeTokKind::Open) && region[tok.byte_offset..].starts_with('(')
    };
    let closes = |at: &mut usize, depth: usize| {
        for _ in 0..depth {
            if !tokens
                .get(*at)
                .is_some_and(|tok| matches!(tok.kind, CodeTokKind::Close))
            {
                return false;
            }
            *at += 1;
        }
        true
    };
    let plain_arg = |mut at: usize| {
        let mut depth = 0;
        while tokens.get(at).is_some_and(is_paren) {
            depth += 1;
            at += 1;
        }
        let name = simple_ident(tokens.get(at))?;
        at += 1;
        closes(&mut at, depth).then_some((name, at))
    };
    let outer = tokens[..callee]
        .iter()
        .rev()
        .take_while(|tok| is_paren(tok))
        .count();
    let ends_call = |mut at: usize| {
        if !closes(&mut at, outer) {
            return false;
        }
        let last_line = at
            .checked_sub(1)
            .and_then(|prev| tokens.get(prev))
            .map(|tok| tok.line);
        tokens.get(at).is_none_or(|next| match next.kind {
            CodeTokKind::Pipe | CodeTokKind::Semi => true,
            CodeTokKind::Word(word) => Some(next.line) > last_line || word == "else",
            _ => false,
        })
    };
    let mut args = vec![None; count];
    let mut at = callee + 1;
    for (slot, arg) in args.iter_mut().enumerate() {
        let Some((name, next)) = plain_arg(at) else {
            break;
        };
        let follows = if slot + 1 < count {
            tokens
                .get(next)
                .is_some_and(|tok| is_paren(tok) || matches!(tok.kind, CodeTokKind::Word(_)))
        } else {
            ends_call(next)
        };
        if !follows {
            break;
        }
        *arg = Some(name);
        at = next;
    }
    args
}

/// The spec module a route arm evaluates, when its right-hand side is the generated call
/// `Specs.<Module>.evalWireJson <input>` on the dispatcher's own input parameter. Custom helpers
/// are not credited, whatever they call.
fn arm_owner(arm: &DispatchArm, input: &str) -> Option<SpecImport> {
    let mut words = Vec::new();
    for tok in code_subtokens(&arm.rhs_code, 0) {
        match tok.kind {
            CodeTokKind::Word(w) => words.push(w),
            CodeTokKind::Open | CodeTokKind::Close | CodeTokKind::Op("<|" | "$") => {}
            _ => return None,
        }
    }
    let [callee, arg] = words[..] else {
        return None;
    };
    if !matches!(lean_name_parts(arg).as_slice(), [only] if only == input) {
        return None;
    }
    split_eval_wire_ref(callee).filter(|target| target.fs_stem != "OracleWire")
}

/// Checks every branch of the route `match`, not only the arms parity credits: each string arm
/// must be the generated evaluator call, no route may appear in two arms, and the catch-all must
/// be the generated unknown-route error. Lean runs the first arm that matches, so a constant arm
/// or catch-all could otherwise answer a request that the credited arm never sees.
fn check_route_branches(
    entry: &EntryCode<'_>,
    dispatcher: &TopDecl,
    table: &RouteTable,
    input: &str,
) -> Result<(), String> {
    let name = &dispatcher.qualified;
    let not_a_route = || {
        format!(
            "{name} has a branch that is not a route to a spec evaluator or the unknown-route error, so parity cannot prove that each reply comes from the evaluator"
        )
    };
    let mut seen = BTreeSet::new();
    for arm in &table.arms {
        if arm_owner(arm, input).is_none() {
            return Err(not_a_route());
        }
        if let Some(route) = arm.routes.iter().find(|route| !seen.insert(route.as_str())) {
            return Err(format!(
                "{name} matches {route:?} in more than one branch, so parity cannot prove which branch replies"
            ));
        }
    }
    let fallback_start = table
        .arms
        .last()
        .map_or(table.match_offset, |arm| arm.span.end);
    let fallback = entry
        .with_literals
        .get(fallback_start..dispatcher.region.end)
        .unwrap_or_default();
    if split_next_decl_header(fallback).is_some_and(is_unknown_route_error) {
        Ok(())
    } else {
        Err(not_a_route())
    }
}

/// The catch-all arm without the start of the next declaration. A declaration region ends at
/// the next `def` keyword, so it also holds that declaration's modifiers and attributes, such as
/// the `private` before the generated `processPayload`. Anything else after the arm stays in it.
fn split_next_decl_header(fallback: &str) -> Option<&str> {
    let first_line = fallback.find('\n').map_or(fallback.len(), |at| at + 1);
    let header = fallback[first_line..]
        .match_indices('\n')
        .map(|(at, _)| first_line + at + 1)
        .chain(std::iter::once(first_line))
        .filter(|&at| fallback[at..].starts_with(|ch: char| !ch.is_whitespace()))
        .min()
        .unwrap_or(fallback.len());
    let is_header_line = |line: &str| {
        let line = line.trim();
        (line.starts_with("@[") && line.ends_with(']'))
            || line.split_whitespace().all(|word| {
                matches!(
                    word,
                    "private" | "protected" | "partial" | "noncomputable" | "unsafe" | "nonrec"
                )
            })
    };
    fallback[header..]
        .lines()
        .all(is_header_line)
        .then(|| &fallback[..header])
}

/// Whether `arm` is the catch-all the generator writes, up to its message:
/// `| other => Except.error s!"unknown spec '{other}'"`, or a `_` pattern and a plain string.
fn is_unknown_route_error(arm: &str) -> bool {
    let Some((pattern, reply)) = arm
        .trim()
        .strip_prefix('|')
        .and_then(|a| a.split_once("=>"))
    else {
        return false;
    };
    let pattern = pattern.trim();
    if pattern != "_"
        && simple_ident(code_subtokens(pattern, 0).first()).as_deref() != Some(pattern)
    {
        return false;
    }
    let Some(message) = reply.trim().strip_prefix("Except.error") else {
        return false;
    };
    if !message.starts_with(char::is_whitespace) {
        return false;
    }
    let message = message.trim_start();
    if let Some(body) = message
        .strip_prefix("s!\"")
        .and_then(|rest| rest.strip_suffix('"'))
    {
        // Holes may hold only a plain name, so no hole can hide a nested string or a call.
        return !body.contains(['"', '\\'])
            && body.split('{').skip(1).all(|hole| {
                hole.split_once('}').is_some_and(|(name, _)| {
                    simple_ident(code_subtokens(name, 0).first()).as_deref() == Some(name)
                })
            })
            && body.matches('{').count() == body.matches('}').count();
    }
    message
        .strip_prefix('"')
        .and_then(|rest| rest.strip_suffix('"'))
        .is_some_and(|body| decode_lean_string(body).is_some())
}

/// The spec sources and imports a route proof reads, taken from the `Specs` directory Lake builds.
struct EntrySpecs {
    sources: Vec<SpecSource>,
    root_entry: Option<SpecsEntry>,
    has_module: bool,
    imports: Vec<HeaderImport>,
}

impl EntrySpecs {
    fn load(specs_root: &Path, source: &str, stripped_all: &str) -> Result<Self, String> {
        let (preamble, imports, _) = parse_header(source, stripped_all);
        let root_entry = match specs_root.parent() {
            Some(dir) => load_specs_entry(dir)?,
            None => None,
        };
        Ok(Self {
            sources: load_spec_sources(specs_root)?,
            root_entry,
            has_module: preamble.has_module,
            imports,
        })
    }

    fn reach(&self, imports: &[HeaderImport]) -> Result<ReachableSpecs, String> {
        collect_pruning_reachability(
            self.has_module,
            imports,
            self.root_entry.as_ref(),
            &self.sources,
        )
    }

    /// The first non-public declaration an arm names that only an `import all` makes visible,
    /// with that import. Parity credits no route through such a declaration, whether it is a
    /// private `evalWireJson` or another helper.
    fn private_through_import_all(
        &self,
        arms: &[DispatchArm],
    ) -> Result<Option<(String, String)>, String> {
        if !self.has_module || !self.imports.iter().any(|imp| imp.has_all) {
            return Ok(None);
        }
        let with_all = self.reach(&self.imports)?;
        let plain: Vec<HeaderImport> = self
            .imports
            .iter()
            .map(|imp| HeaderImport {
                has_all: false,
                ..imp.clone()
            })
            .collect();
        let without_all = self.reach(&plain)?;
        for arm in arms {
            for tok in code_subtokens(&arm.rhs_code, 0) {
                let CodeTokKind::Word(w) = tok.kind else {
                    continue;
                };
                for decl in lean_ident_segments(w)
                    .into_iter()
                    .filter_map(spec_symbol_ref)
                {
                    if let Some(spec) = self.sources.iter().find(|spec| {
                        symbol_accessible_with_reach(spec, &with_all, &decl)
                            && !symbol_accessible_with_reach(spec, &without_all, &decl)
                    }) {
                        let import = find_blocking_import_all(
                            &self.imports,
                            self.root_entry.as_ref(),
                            &spec.fs_stem,
                        );
                        return Ok(Some((decl, import)));
                    }
                }
            }
        }
        Ok(None)
    }
}

/// Why no route of `entry` can be credited, when one of its proven arms calls a
/// `Specs.<Module>.evalWireJson` that the entry does not reach through imports of `Specs` modules,
/// or reaches only as a private declaration.
fn unreached_eval_wire(
    entry: &Path,
    specs_root: &Path,
    specs: &EntrySpecs,
    arms: &[DispatchArm],
    input: &str,
) -> Result<Option<String>, String> {
    if let Some((decl, import)) = specs.private_through_import_all(arms)? {
        return Ok(Some(format!(
            "{} reaches the private {decl} only through `{import}` in Lean `module` mode. Parity credits only a public `Specs.<Module>.evalWireJson`, never a private helper, so mark it `public` and use a plain import",
            entry.display()
        )));
    }
    let reachable = specs.reach(&specs.imports)?;
    let outside: Vec<&str> = specs
        .imports
        .iter()
        .filter(|imp| imp.spec.is_none() && !imp.is_root_specs)
        .map(|imp| imp.module_path.as_str())
        .filter(|module| {
            !["Lean", "Std", "Init"]
                .iter()
                .any(|core| *module == *core || module.starts_with(&format!("{core}.")))
        })
        .collect();
    for target in arms.iter().filter_map(|arm| arm_owner(arm, input)) {
        // Only the module the name points at may answer for it: `Specs/Beta.lean` can declare
        // `Specs.Alpha.evalWireJson`, which runs Beta's code under Alpha's name.
        let owner = find_spec_source(&specs.sources, &target.fs_stem);
        if owner.is_some_and(|owner| {
            declares_eval_wire_target(
                std::slice::from_ref(owner),
                &reachable,
                &BTreeSet::new(),
                &target,
                None,
            )
        }) {
            continue;
        }
        let module = format_spec_module_name(&target.fs_stem);
        let through = if outside.is_empty() {
            String::new()
        } else {
            format!(
                " Bluffproof does not follow imports of modules outside Specs ({}).",
                outside.join(", ")
            )
        };
        return Ok(Some(format!(
            "{} routes to {module}.evalWireJson, but no import chain through {} reaches its declaration in {module} itself.{through} Declare it in {module} and import {module} directly in {}",
            entry.display(),
            specs_root.display(),
            entry.display()
        )));
    }
    Ok(None)
}

/// Maps each string route of the oracle entrypoint's dispatcher to the one spec module its arm
/// evaluates, or to `None` when the arm is not the generated `Specs.<Module>.evalWireJson` call.
/// Routes are read only from the single dispatcher reachable from `main`, and only when the
/// request's `spec` string reaches its `match` through the generated binding. Otherwise the map
/// is empty and says why.
#[cfg(test)]
pub(crate) fn main_route_stems(root: &Path, entry: &Path) -> MainRouteMap {
    oracle_route_stems(root, entry, &root.join("formal/Specs"))
}

fn runs_before_main(path: &Path, initializer: &str) -> String {
    format!(
        "{} declares `{initializer}`, which runs before `main` and can print replies ahead of the evaluator's, so parity cannot prove that each reply is the evaluator's result unchanged",
        path.display()
    )
}

/// The one route table reachable from `main`. None, or several, leave every route unproven.
fn single_route_table<T>(mut tables: impl Iterator<Item = T>, entry: &Path) -> Result<T, String> {
    match (tables.next(), tables.next()) {
        (Some(found), None) => Ok(found),
        (None, _) => Err(format!(
            "no route table is reachable from `main` in {}",
            entry.display()
        )),
        (Some(_), Some(_)) => Err(format!(
            "several declarations reachable from `main` in {} hold route tables",
            entry.display()
        )),
    }
}

/// Like `main_route_stems`, for an entry whose spec modules live in `specs_root`, the `Specs`
/// directory Lake builds. A route is credited only when the entry reaches the public
/// `Specs.<Module>.evalWireJson` it calls through imports of `Specs` modules in that directory.
pub(crate) fn oracle_route_stems(root: &Path, entry: &Path, specs_root: &Path) -> MainRouteMap {
    let Ok(Some(source)) = read_optional(&root.join(entry)) else {
        return MainRouteMap::unproven(
            entry,
            format!("cannot read the oracle entry {}", entry.display()),
        );
    };
    let (Ok(stripped_all), Ok(comments_only)) = (
        strip_lean_comments_and_literals(&source),
        strip_comments_keep_idents(&source),
    ) else {
        return MainRouteMap::unproven(
            entry,
            format!("cannot parse the oracle entry {}", entry.display()),
        );
    };
    if let Some(initializer) = runtime_initializer(&stripped_all) {
        return MainRouteMap::unproven(entry, runs_before_main(entry, initializer));
    }
    let restored_all = restore_escaped_idents(&source, &stripped_all);
    let decls = top_level_decls(&restored_all);
    // A `Specs.<Module>.evalWireJson` declared here would make an arm look like the generated
    // call while running local code.
    if let Some(decl) = decls
        .iter()
        .find(|decl| decl.qualified.split('.').any(|part| part == "Specs"))
    {
        return MainRouteMap::unproven(
            entry,
            format!(
                "{} declares {} under a Specs namespace",
                entry.display(),
                decl.qualified
            ),
        );
    }
    let names: BTreeSet<String> = decls.iter().map(|decl| decl.qualified.clone()).collect();
    let reachable = reachable_from_main(&decls, &names);
    let tables = reachable.iter().filter_map(|decl| {
        parse_route_arms_in(
            &source,
            &stripped_all,
            &comments_only,
            &restored_all,
            &decl.region,
        )
        .map(|table| (*decl, table))
    });
    let (dispatcher, table) = match single_route_table(tables, entry) {
        Ok(found) => found,
        Err(reason) => return MainRouteMap::unproven(entry, reason),
    };
    let code = EntryCode {
        with_literals: &comments_only,
        restored_all: &restored_all,
    };
    let input = match dispatcher_input(&code, &reachable, &names, dispatcher, &table)
        .and_then(|input| reply_path(&code, &reachable, &names, dispatcher).map(|()| input))
    {
        Ok(input) => input,
        Err(reason) => {
            return MainRouteMap::unproven(entry, format!("{reason} in {}", entry.display()));
        }
    };
    let specs_label = specs_root.strip_prefix(root).unwrap_or(specs_root);
    if let Some(reason) = EntrySpecs::load(specs_root, &source, &stripped_all)
        .and_then(|specs| {
            // Lean runs the initializers of every imported module before `main`.
            if let Some((spec, initializer)) = specs.sources.iter().find_map(|spec| {
                runtime_initializer(&spec.stripped).map(|initializer| (spec, initializer))
            }) {
                let path = format!("{}/{}.lean", specs_label.display(), spec.fs_stem);
                return Ok(Some(runs_before_main(Path::new(&path), initializer)));
            }
            unreached_eval_wire(entry, specs_label, &specs, &table.arms, &input)
        })
        .unwrap_or_else(|err| {
            Some(format!(
                "cannot read the spec modules {}: {err}",
                specs_label.display()
            ))
        })
    {
        return MainRouteMap::unproven(entry, reason);
    }
    if let Err(reason) = check_route_branches(&code, dispatcher, &table, &input) {
        return MainRouteMap::unproven(entry, format!("{reason} in {}", entry.display()));
    }
    let mut map = MainRouteMap {
        entry: entry.display().to_string(),
        routes: BTreeMap::new(),
        unproven: None,
    };
    for arm in table.arms {
        let owner = arm_owner(&arm, &input).map(|target| target.fs_stem);
        for route in &arm.routes {
            map.routes.insert(route.clone(), owner.clone());
        }
    }
    map
}

pub(super) fn out_of_sync(path: &Path) -> String {
    format!(
        "{} is out of sync. Run `bluffproof compile`.",
        path.display()
    )
}

fn regions(source: &str) -> Option<[Range<usize>; 3]> {
    let markers = generated_markers(source, "--");
    let [types, wire, examples] = block_offsets(&markers)?.try_into().ok()?;
    for (range, begin, end) in [
        (&types, TYPES_BEGIN, TYPES_END),
        (&wire, WIRE_BEGIN, WIRE_END),
        (&examples, EXAMPLES_BEGIN, EXAMPLES_END),
    ] {
        let mut lines = source[range.clone()].lines();
        if lines.next()?.trim_start() != begin || lines.next_back()?.trim_start() != end {
            return None;
        }
    }
    Some([types, wire, examples])
}

/// The range between the types and wire blocks, where `evaluate` lives, and the text of the types
/// and examples blocks.
pub(super) fn model_and_blocks(source: &str) -> Option<(Range<usize>, [&str; 2])> {
    let [types, wire, examples] = regions(source)?;
    Some((types.end..wire.start, [&source[types], &source[examples]]))
}

/// The first and last line of each generated block of a Lean module, counted from one.
#[derive(Clone, Copy, Debug, serde::Serialize)]
pub(crate) struct GeneratedBlocks {
    types: (usize, usize),
    wire: (usize, usize),
    examples: (usize, usize),
    /// How many scenarios the examples block states.
    #[serde(skip)]
    pub(crate) scenarios: usize,
}

impl GeneratedBlocks {
    pub(crate) fn find(source: &str, scenarios: usize) -> Option<Self> {
        let [types, wire, examples] = regions(source)?.map(|region| {
            let start = source[..region.start].lines().count() + 1;
            (start, start + source[region].lines().count() - 1)
        });
        Some(Self {
            types,
            wire,
            examples,
            scenarios,
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ScopeKind {
    Namespace,
    Section,
    PublicSection,
    Mutual,
}

fn step_lean_scope(scopes: &mut Vec<(ScopeKind, Option<String>)>, raw: &str, live: &str) -> bool {
    let tokens = lean_code_tokens(raw, live);
    let command = tokens.first().copied();
    let second = tokens.get(1).copied();
    let rest_len = |start: usize| tokens.len() > start;
    match (command, second) {
        (Some("namespace"), raw_name) => {
            if rest_len(2) {
                return false;
            }
            let name = raw_name.map(|s| canonical_lean_name(s).unwrap_or_else(|| s.to_owned()));
            scopes.push((ScopeKind::Namespace, name));
        }
        (Some("section"), raw_name) => {
            if rest_len(2) {
                return false;
            }
            let name = raw_name.map(|s| canonical_lean_name(s).unwrap_or_else(|| s.to_owned()));
            scopes.push((ScopeKind::Section, name));
        }
        (Some("mutual"), name) => {
            if name.is_some() {
                return false;
            }
            scopes.push((ScopeKind::Mutual, None));
        }
        (Some("public"), Some("section")) => {
            if rest_len(3) {
                return false;
            }
            let section_name = tokens
                .get(2)
                .map(|s| canonical_lean_name(s).unwrap_or_else(|| (*s).to_owned()));
            scopes.push((ScopeKind::PublicSection, section_name));
        }
        (Some("noncomputable"), Some("section")) => {
            if rest_len(3) {
                return false;
            }
            let section_name = tokens
                .get(2)
                .map(|s| canonical_lean_name(s).unwrap_or_else(|| (*s).to_owned()));
            scopes.push((ScopeKind::Section, section_name));
        }
        (Some("end"), raw_name) => {
            if rest_len(2) {
                return false;
            }
            let name = raw_name.map(|s| canonical_lean_name(s).unwrap_or_else(|| s.to_owned()));
            if scopes
                .pop()
                .is_none_or(|(_, open)| name.is_some() && open.as_deref() != name.as_deref())
            {
                return false;
            }
        }
        _ => {}
    }
    true
}

fn blocks_in_namespace(source: &str, stripped: &str, module: &str) -> bool {
    let namespace = format!("Specs.{module}");
    let mut scopes: Vec<(ScopeKind, Option<String>)> = Vec::new();
    for (raw, live) in source.lines().zip(stripped.lines()) {
        if [
            TYPES_BEGIN,
            TYPES_END,
            WIRE_BEGIN,
            WIRE_END,
            EXAMPLES_BEGIN,
            EXAMPLES_END,
        ]
        .contains(&raw.trim())
            && (scopes.len() != 1
                || scopes[0].0 != ScopeKind::Namespace
                || scopes[0].1.as_deref() != Some(namespace.as_str()))
        {
            return false;
        }
        if !step_lean_scope(&mut scopes, raw, live) {
            return false;
        }
    }
    scopes.is_empty()
}

#[derive(Clone, Copy)]
pub(super) enum Marker<'a> {
    Begin(&'a str),
    End(&'a str),
}

pub(super) fn generated_markers<'a>(
    source: &'a str,
    comment: &str,
) -> Vec<(Marker<'a>, Range<usize>)> {
    line_offsets(source)
        .filter_map(|(offset, line)| {
            let marker = line.trim().strip_prefix(comment)?.strip_prefix(' ')?;
            let marker = if let Some(name) = marker.strip_prefix("BEGIN GENERATED ") {
                Marker::Begin(name.split_once(" (").map_or(name, |(name, _)| name))
            } else {
                Marker::End(marker.strip_prefix("END GENERATED ")?)
            };
            Some((marker, offset..offset + line.len()))
        })
        .collect()
}

pub(super) fn block_offsets(markers: &[(Marker<'_>, Range<usize>)]) -> Option<Vec<Range<usize>>> {
    let (pairs, remainder) = markers.as_chunks::<2>();
    if !remainder.is_empty() {
        return None;
    }
    pairs
        .iter()
        .map(|[(first, start), (last, finish)]| {
            let (Marker::Begin(begin), Marker::End(end)) = (first, last) else {
                return None;
            };
            (begin == end).then_some(start.start..finish.end)
        })
        .collect()
}

pub(crate) fn protected_blocks(source: &str) -> Result<Option<Vec<&str>>, String> {
    let Some(ranges) = block_offsets(&generated_markers(source, "--")) else {
        return Ok(None);
    };
    let stripped = strip_lean_comments_and_literals(source)?;
    if !blocks_are_live(source, &stripped, &ranges)? {
        return Ok(None);
    }
    Ok(Some(
        ranges.into_iter().map(|range| &source[range]).collect(),
    ))
}

fn blocks_are_live(source: &str, stripped: &str, ranges: &[Range<usize>]) -> Result<bool, String> {
    for range in ranges {
        if stripped.get(range.clone())
            != Some(&strip_lean_comments_and_literals(&source[range.clone()])?)
        {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(crate) fn has_generated_markers(source: &str) -> bool {
    !generated_markers(source, "--").is_empty()
}

fn legacy_regions(source: &str) -> Result<Option<(&str, &str, &str, &str)>, String> {
    let markers = generated_markers(source, "--");
    if !matches!(
        markers.as_slice(),
        [
            (Marker::Begin("TYPES AND WIRE"), _),
            (Marker::End("TYPES AND WIRE"), _),
            (Marker::Begin("EXAMPLES"), _),
            (Marker::End("EXAMPLES"), _)
        ]
    ) {
        return Ok(None);
    }
    let Some(ranges) = block_offsets(&markers) else {
        return Ok(None);
    };
    let [types, examples] = ranges.as_slice() else {
        return Ok(None);
    };
    let stripped = strip_lean_comments_and_literals(source)?;
    if !blocks_are_live(source, &stripped, &ranges)? {
        return Ok(None);
    }
    let gap = types.end..examples.start;
    let Some((end, _)) = line_offsets(&stripped[gap.clone()])
        .filter(|(_, line)| !line.trim().is_empty())
        .last()
        .filter(|(_, line)| line.trim() == "end")
    else {
        return Ok(None);
    };
    let end = gap.start + end;
    let line = stripped[end..gap.end].lines().next().unwrap_or_default();
    let closing = line
        .find("end")
        .ok_or("cannot locate the legacy mutual end")?
        + end;
    Ok(Some((
        &source[..types.start],
        &source[types.end..closing],
        &source[closing + "end".len()..examples.start],
        &source[examples.end..],
    )))
}

fn plan_spec(root: &Path, feature: &FeatureSpec) -> Result<[(PathBuf, String); 2], String> {
    let path = spec_path(root, feature);
    let source = match fs::read_to_string(&path) {
        Ok(existing) => {
            // The legacy layout has its own stub, which stays as it is.
            let mut old_examples = "";
            let (prefix, model, between, tail) =
                if let Some([types, wire, examples]) = regions(&existing) {
                    old_examples = &existing[examples.clone()];
                    (
                        &existing[..types.start],
                        &existing[types.end..wire.start],
                        &existing[wire.end..examples.start],
                        &existing[examples.end..],
                    )
                } else {
                    legacy_regions(&existing)?.ok_or_else(|| out_of_sync(&path))?
                };
            let stub = placeholder::is_untouched_model(old_examples, model)
                .then(|| render_stub(feature))
                .transpose()?;
            let model = stub.as_deref().unwrap_or(model);
            let live = strip_lean_comments_and_literals(&existing)?;
            let tail_start = existing.len() - tail.len();
            let tail = placeholder::drop_stale_stubs(feature, tail, &live[tail_start..]);
            let covered_by = format!("{}{tail}", &existing[..tail_start]);
            let tail = append_rules(feature, &tail, &covered_by)?;
            format!(
                "{prefix}{}{model}{}{between}{}{tail}",
                render_types(feature),
                render_wire(feature),
                render_examples(feature)?,
            )
        }
        Err(err) if err.kind() == ErrorKind::NotFound => {
            let module = &feature.module;
            let prelude = format!(
                "import Lean.Data.Json\nimport Specs.OracleWire\n\nnamespace Specs.{module}\n\nopen Lean (FromJson Json ToJson)\n\n"
            );
            let tail = append_rules(feature, &format!("\nend Specs.{module}\n"), "")?;
            format!(
                "{prelude}{}{}{}{}{tail}",
                render_types(feature),
                render_stub(feature)?,
                render_wire(feature),
                render_examples(feature)?
            )
        }
        Err(err) => return Err(format!("reading {}: {err}", path.display())),
    };

    let stripped = strip_lean_comments_and_literals(&source)?;
    let positions = regions(&source).ok_or_else(|| out_of_sync(&path))?;
    if !blocks_are_live(&source, &stripped, &positions)?
        || !blocks_in_namespace(&source, &stripped, &feature.module)
    {
        return Err(format!(
            "{} has generated regions inside a Lean comment, literal, or unexpected scope",
            path.display()
        ));
    }
    let decl_code = restore_escaped_idents(&source, &stripped);
    let (theorems, _) = extract_theorems_and_examples(&decl_code)?;
    let mut check = format!("import Specs.{}\n\n", feature.module);
    for theorem in theorems {
        let _ = writeln!(check, "#print axioms {theorem}");
    }
    let check_path = check_path(root, feature);
    // Preflight readability of any existing check file before returning planned writes.
    read_optional(&check_path)?;
    Ok([(path, source), (check_path, check)])
}

fn append_rules(feature: &FeatureSpec, tail: &str, existing: &str) -> Result<String, String> {
    let covered = bdd_theorem_rules(existing, &feature.module, &feature.rules)?;
    let mut stubs = String::new();
    for (index, title, name) in bdd_rules(&feature.rules) {
        if covered.contains(&index) {
            continue;
        }
        let _ = write!(stubs, "\n{}", placeholder::rule_stub(index, title, &name));
    }
    if stubs.is_empty() {
        return Ok(tail.to_owned());
    }
    let end = format!("end Specs.{}", feature.module);
    let pos = tail
        .match_indices(&end)
        .filter(|(index, _)| {
            (*index == 0 || tail.as_bytes()[index - 1] == b'\n')
                && tail[*index..]
                    .lines()
                    .next()
                    .is_some_and(|line| line.trim_end() == end)
        })
        .last()
        .map(|(index, _)| index)
        .ok_or_else(|| format!("missing closing namespace for Specs.{}", feature.module))?;
    // The stubs bring their own blank line, so reuse the one before the closing `end`.
    let before = &tail[..pos];
    let before = if before.ends_with("\n\n") {
        &before[..before.len() - 1]
    } else {
        before
    };
    Ok(format!("{before}{stubs}\n{}", &tail[pos..]))
}

fn plan_formal_scaffolding(root: &Path) -> Result<Vec<(PathBuf, String)>, String> {
    let mut files = Vec::new();
    for (name, value) in [
        ("lean-toolchain", DEFAULT_LEAN_TOOLCHAIN),
        ("lakefile.toml", LAKEFILE_TEMPLATE),
        ("Specs/OracleWire.lean", ORACLE_WIRE_TEMPLATE),
    ] {
        let path = root.join("formal").join(name);
        match read_optional(&path)? {
            None => files.push((path, value.into())),
            Some(existing) if name != "lean-toolchain" && existing != value => {
                files.push((path, value.into()));
            }
            Some(_) => {}
        }
    }
    let manifest = root.join("formal/lake-manifest.json");
    match read_optional(&manifest)? {
        None => files.push((manifest, EMPTY_LAKE_MANIFEST.into())),
        Some(source) if !source.ends_with('\n') => files.push((manifest, format!("{source}\n"))),
        Some(_) => {}
    }
    Ok(files)
}

fn plan_specs_entry_file(
    formal_dir: &Path,
    specs_root: &Path,
    features: &[FeatureSpec],
    active_specs: &BTreeSet<String>,
) -> Result<(PathBuf, String), String> {
    let entry = formal_dir.join("Specs.lean");
    let existing_specs = read_optional(&entry)?.unwrap_or_default();
    let stripped_specs = strip_lean_comments_and_literals(&existing_specs)?;
    let (_, existing_spec_imports, _) = parse_header(&existing_specs, &stripped_specs);
    let mut specs = String::from("import Specs.OracleWire\n");
    for imp in existing_spec_imports {
        if let Some(ref spec) = imp.spec
            && (spec.fs_stem == "OracleWire"
                || active_specs.contains(&spec.fs_stem)
                || spec_module_exists(specs_root, &spec.fs_stem))
        {
            specs = add_import(&specs, &imp.render_plain())?;
        }
    }
    for feature in features {
        let module = &feature.module;
        specs = add_import(&specs, &format!("import Specs.{module}"))?;
        specs = add_import(&specs, &format!("import Specs.{module}Check"))?;
    }
    Ok((entry, specs))
}

const MIGRATION_DECL_KEYWORDS: [&str; 9] = [
    "def",
    "abbrev",
    "opaque",
    "theorem",
    "lemma",
    "structure",
    "inductive",
    "class",
    "axiom",
];

/// Canonical `Specs.<...>.<decl>` name an identifier refers to. Any reachable spec file may
/// declare it, because a namespace need not match the file that opens it.
fn spec_symbol_ref(ident: &str) -> Option<String> {
    let parts = split_lean_dots(ident)?;
    let first = parts.first().copied()?;
    let tail = if parse_lean_ident_segment(first) == Some("_root_") {
        &parts[1..]
    } else {
        parts.as_slice()
    };
    if tail.len() < 3 || parse_spec_module_segment(tail[0]) != Some("Specs") {
        return None;
    }
    canonical_lean_name(&tail.join("."))
}

fn find_blocking_import_all(
    imports: &[HeaderImport],
    specs_entry: Option<&SpecsEntry>,
    spec_stem: &str,
) -> String {
    imports
        .iter()
        .find(|imp| imp.has_all && imp.spec.as_ref().is_some_and(|s| s.fs_stem == spec_stem))
        .or_else(|| {
            specs_entry.and_then(|entry| {
                entry.imports.iter().find(|imp| {
                    imp.has_all && imp.spec.as_ref().is_some_and(|s| s.fs_stem == spec_stem)
                })
            })
        })
        .or_else(|| imports.iter().find(|imp| imp.has_all))
        .map_or_else(|| String::from("import all"), HeaderImport::render)
}

fn symbol_accessible_with_reach(spec: &SpecSource, reachable: &ReachableSpecs, decl: &str) -> bool {
    if !reachable.visible.contains(&spec.fs_stem) {
        return false;
    }
    let access = if reachable.import_all.contains(&spec.fs_stem) {
        EvalWireAccess::ImportAll
    } else {
        EvalWireAccess::NormalImport {
            target_has_module: spec.has_module,
        }
    };
    file_declares_symbol(
        &spec.source,
        &spec.stripped,
        decl,
        &MIGRATION_DECL_KEYWORDS,
        true,
        access,
    )
}

fn check_module_import_all_migration(
    main_path: &Path,
    pruned: &str,
    specs_entry: Option<&SpecsEntry>,
    spec_sources: &[SpecSource],
    active_modules: &BTreeSet<String>,
) -> Result<(), String> {
    let stripped = strip_lean_comments_and_literals(pruned)?;
    let comments = strip_comments_keep_idents(pruned)?;
    let (preamble, imports, _) = parse_header(pruned, &stripped);
    if !preamble.has_module {
        return Ok(());
    }
    let reachable_with_all =
        collect_pruning_reachability(true, &imports, specs_entry, spec_sources)?;
    if reachable_with_all.import_all.is_empty() {
        return Ok(());
    }
    let plain_imports: Vec<HeaderImport> = imports
        .iter()
        .map(|imp| HeaderImport {
            modifiers: Vec::new(),
            has_all: false,
            ..imp.clone()
        })
        .collect();
    let reachable_after =
        collect_pruning_reachability(false, &plain_imports, specs_entry, spec_sources)?;
    let Some((arms, _)) = parse_dispatch_arms(pruned, &stripped, &comments) else {
        return Ok(());
    };
    let candidates: Vec<&SpecSource> = spec_sources
        .iter()
        .filter(|spec| {
            reachable_with_all.visible.contains(&spec.fs_stem)
                && spec.fs_stem != "OracleWire"
                && !active_modules.contains(&spec.fs_stem.to_ascii_lowercase())
        })
        .collect();
    for arm in arms {
        for tok in code_subtokens(&arm.rhs_code, 0) {
            let CodeTokKind::Word(w) = tok.kind else {
                continue;
            };
            // An unqualified name can be a root-namespace declaration that only `import all`
            // makes visible, so it is checked as well.
            for decl in lean_ident_segments(w).into_iter().filter_map(|ident| {
                spec_symbol_ref(ident).or_else(|| match lean_name_parts(ident).as_slice() {
                    [only] if !is_lean_keyword(only) => Some(only.clone()),
                    _ => None,
                })
            }) {
                let Some(spec) = candidates.iter().find(|spec| {
                    symbol_accessible_with_reach(spec, &reachable_with_all, &decl)
                        && !symbol_accessible_with_reach(spec, &reachable_after, &decl)
                }) else {
                    continue;
                };
                let blocking_import =
                    find_blocking_import_all(&imports, specs_entry, &spec.fs_stem);
                return Err(format!(
                    "cannot convert {} from Lean `module` mode while custom dispatch calls non-public {decl} unlocked by `{blocking_import}`; mark {decl} `public` first",
                    main_path.display()
                ));
            }
        }
    }
    Ok(())
}

fn plan_wire_project(
    root: &Path,
    features: &[FeatureSpec],
) -> Result<Vec<(PathBuf, String)>, String> {
    let mut files = plan_formal_scaffolding(root)?;
    let formal_dir = root.join("formal");
    let specs_root = formal_dir.join("Specs");
    let spec_sources = load_spec_sources(&specs_root)?;
    let specs_entry = load_specs_entry(&formal_dir)?;
    let active_stems: BTreeSet<String> = features
        .iter()
        .map(|feature| feature.module.to_ascii_lowercase())
        .collect();
    let mut plan_active_modules = active_stems.clone();
    plan_active_modules.insert(String::from("oraclewire"));
    let mut active_specs = BTreeSet::new();
    for feature in features {
        active_specs.insert(feature.module.clone());
        active_specs.insert(format!("{}Check", feature.module));
    }
    let (specs_entry_path, specs_entry_content) =
        plan_specs_entry_file(&formal_dir, &specs_root, features, &active_specs)?;
    let planned_specs_entry = parse_specs_entry(&specs_entry_content)?;
    files.push((specs_entry_path, specs_entry_content));
    let active_slugs: BTreeSet<&str> = features.iter().map(|f| f.slug.as_str()).collect();
    let active_routes = ActiveRoutes {
        features,
        retired_slugs: super::harness::scan_retired_harnesses(root, &active_slugs)?
            .into_iter()
            .map(|retired| retired.slug)
            .collect(),
    };
    let main = formal_dir.join("Main.lean");
    let mut source = read_optional(&main)?
        .map(|existing| {
            if !is_generated_bdd_main(&existing)? {
                return Ok::<_, String>(existing);
            }
            let pruned = prune_main_lean(
                &existing,
                &active_stems,
                &specs_root,
                specs_entry.as_ref(),
                &spec_sources,
                Some(&active_routes),
            )?;
            check_module_import_all_migration(
                &main,
                &pruned,
                specs_entry.as_ref(),
                &spec_sources,
                &plan_active_modules,
            )?;
            let downgraded = strip_module_mode_for_active_main(&pruned)?;
            let stripped = strip_lean_comments_and_literals(&downgraded)?;
            Ok(rewrite_dispatch_input_binder(&downgraded, &stripped, true))
        })
        .transpose()?;
    for feature in features {
        let arm = dispatch_arm(feature);
        source = Some(match source {
            Some(existing) => insert_dispatch(&existing, &arm, feature)?,
            None => render_main_lean_template(&arm, &feature.module),
        });
    }
    if let Some(source) = source {
        let mut dispatch = main_dispatch(
            &source,
            &spec_sources,
            Some(&planned_specs_entry),
            &plan_active_modules,
        )
        .filter(|dispatch| {
            features
                .iter()
                .all(|feature| dispatch.arms.iter().any(|arm| arm.matches_feature(feature)))
        })
        .ok_or_else(|| out_of_sync(&main))?;
        // Another feature may need the sign already, so it is never turned off here.
        dispatch.signed |= features.iter().any(FeatureSpec::uses_int);
        files.push((main, dispatch.render()));
    }
    Ok(files)
}

fn strip_module_mode_for_active_main(source: &str) -> Result<String, String> {
    let stripped = strip_lean_comments_and_literals(source)?;
    let (preamble, imports, _) = parse_header(source, &stripped);
    if !preamble.has_module && !preamble.has_prelude {
        return Ok(source.to_owned());
    }
    let mut edits: Vec<(Range<usize>, String)> = Vec::new();
    if preamble.span_end > 0 {
        edits.push((0..preamble.span_end, String::new()));
    }
    let tokens = lean_code_tokens_with_offsets(source, &stripped);
    for w in tokens.windows(3) {
        if w[0].2 == "public" && w[1].2 == "def" && w[2].2 == "main" {
            edits.push((w[0].0..w[1].0, String::new()));
            break;
        }
    }
    for imp in imports {
        if !imp.modifiers.is_empty() || imp.has_all {
            edits.push((imp.stmt_start..imp.mod_end, imp.render_plain()));
        }
    }
    edits.sort_by_key(|(r, _)| r.start);
    let mut out = String::with_capacity(source.len());
    let mut cursor = 0;
    for (range, rep) in edits {
        if range.start > cursor {
            out.push_str(&source[cursor..range.start]);
        }
        out.push_str(&rep);
        cursor = cursor.max(range.end);
    }
    if cursor < source.len() {
        out.push_str(&source[cursor..]);
    }
    Ok(out)
}

fn strip_byte_spans(source: &str, spans: &[Range<usize>]) -> String {
    let mut out = String::with_capacity(source.len());
    let mut cursor = 0;
    for span in spans {
        if span.start > cursor {
            out.push_str(&source[cursor..span.start]);
        }
        cursor = cursor.max(span.end);
    }
    if cursor < source.len() {
        out.push_str(&source[cursor..]);
    }
    out
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CodeTokKind<'a> {
    Open,
    Close,
    Semi,
    Comma,
    Colon,
    Assign,
    Arrow,
    Pipe,
    Op(&'a str),
    Word(&'a str),
}

#[derive(Clone, Copy)]
struct CodeTok<'a> {
    line: usize,
    col: usize,
    byte_offset: usize,
    kind: CodeTokKind<'a>,
}

fn is_word_start_char(ch: char) -> bool {
    ch == '«' || is_lean_id_first(ch) || ch.is_ascii_digit()
}

fn is_subtoken_delimiter(restored: &str, idx: usize) -> bool {
    let rest = &restored[idx..];
    let Some(ch) = rest.chars().next() else {
        return true;
    };
    ch.is_ascii_whitespace()
        || matches!(
            ch,
            '(' | ')' | '[' | ']' | '{' | '}' | '⟨' | '⟩' | ';' | ',' | ':' | '←'
        )
        || rest.starts_with("=>")
        || (ch == '|' && !rest.starts_with("||") && !rest.starts_with("|>"))
}

fn scan_subtoken_word<'a>(restored: &'a str, i: &mut usize) -> &'a str {
    let start = *i;
    while *i < restored.len() {
        let rest = &restored[*i..];
        let Some(ch) = rest.chars().next() else {
            break;
        };
        if ch == '«' {
            // Lean rejects an unclosed `«`, so it only becomes a word of its own here.
            match rest['«'.len_utf8()..].find('»') {
                Some(end) => *i += '«'.len_utf8() + end + '»'.len_utf8(),
                None if *i == start => {
                    *i += '«'.len_utf8();
                    break;
                }
                None => break,
            }
        } else if ch == '.' {
            let next = rest[1..].chars().next();
            if next.is_some_and(|c| c == '«' || is_lean_id_first(c) || c.is_ascii_digit()) {
                *i += 1;
            } else {
                break;
            }
        } else if is_lean_id_rest(ch) {
            *i += ch.len_utf8();
        } else {
            break;
        }
    }
    &restored[start..*i]
}

fn scan_subtoken_op<'a>(restored: &'a str, i: &mut usize) -> &'a str {
    let start = *i;
    while let Some(ch) = restored[*i..].chars().next() {
        if *i > start
            && (is_subtoken_delimiter(restored, *i)
                || is_word_start_char(ch)
                || ch == '"'
                || char_literal_len(&restored[*i..]).is_some())
        {
            break;
        }
        *i += ch.len_utf8();
        if ch == '.' {
            break;
        }
    }
    &restored[start..*i]
}

/// The length of the Lean character literal at the start of `rest`, such as `'a'` or `'\n'`.
fn char_literal_len(rest: &str) -> Option<usize> {
    let body = rest.strip_prefix('\'')?;
    let mut chars = body.char_indices();
    let (_, first) = chars.next()?;
    let close = match first {
        '\'' | '\n' => return None,
        '\\' => {
            chars
                .take(10)
                .take_while(|&(_, ch)| ch != '\n')
                .find(|&(at, ch)| ch == '\'' && at > 1)?
                .0
        }
        _ => chars.next().filter(|&(_, ch)| ch == '\'')?.0,
    };
    Some(1 + close + 1)
}

/// The length of the raw string literal `r"..."` or `r#"..."#` at the start of `rest`, up to the
/// end of `rest` when it never closes.
fn raw_string_len(rest: &str) -> Option<usize> {
    let after_r = rest.strip_prefix('r')?;
    let hashes = after_r.bytes().take_while(|&b| b == b'#').count();
    let body = after_r[hashes..].strip_prefix('"')?;
    let close = format!("\"{}", "#".repeat(hashes));
    let open = 2 + hashes;
    Some(
        body.find(&close)
            .map_or(rest.len(), |end| open + end + close.len()),
    )
}

/// The end of the string literal text that starts at `start`, just past an opening quote or past
/// the `}` that closes an interpolation hole, and whether it stops before the `{` of a hole. An
/// escape always takes the character after its backslash, and an unclosed literal runs to the end.
fn string_segment_end(src: &str, start: usize, interpolated: bool) -> (usize, bool) {
    let mut chars = src[start..].char_indices();
    while let Some((at, ch)) = chars.next() {
        match ch {
            '\\' => {
                chars.next();
            }
            '"' => return (start + at + 1, false),
            '{' if interpolated => return (start + at, true),
            _ => {}
        }
    }
    (src.len(), false)
}

fn advance_position(text: &str, line: &mut usize, line_col: &mut usize) {
    match text.rfind('\n') {
        Some(last) => {
            *line += text.matches('\n').count();
            *line_col = text[last + 1..].chars().count();
        }
        None => *line_col += text.chars().count(),
    }
}

/// The interpolation holes `code_subtokens` is inside.
#[derive(Default)]
struct InterpolationHoles {
    /// The brace depth inside each open hole, innermost last.
    depths: Vec<usize>,
    /// Set when string text stopped before a hole, so the next `{` opens it.
    opens_next: bool,
}

impl InterpolationHoles {
    fn open_brace(&mut self) {
        if std::mem::take(&mut self.opens_next) {
            self.depths.push(0);
        } else if let Some(depth) = self.depths.last_mut() {
            *depth += 1;
        }
    }

    /// Whether this `}` closes a hole, so that string text follows it.
    fn close_brace(&mut self) -> bool {
        match self.depths.last_mut() {
            Some(0) => {
                self.depths.pop();
                true
            }
            Some(depth) => {
                *depth -= 1;
                false
            }
            None => false,
        }
    }
}

/// Splits code into tokens. On code with its literals kept, each string or character literal is
/// one `Op` token, and the code in a hole of an interpolated string such as `s!"{x}"` is
/// tokenized as code between an `Open` and a `Close`, with the text around it as `Op` tokens.
/// Every step consumes input, so no source text can stall the scan.
fn code_subtokens(restored: &str, initial_col: usize) -> Vec<CodeTok<'_>> {
    let bytes = restored.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    let mut line = 0usize;
    let mut line_col = initial_col;
    let mut holes = InterpolationHoles::default();
    // Set when string text resumes after the `}` that closes a hole.
    let mut resume_string = false;
    while i < bytes.len() {
        if std::mem::take(&mut resume_string) {
            let (end, opens) = string_segment_end(restored, i, true);
            if end > i {
                let kind = CodeTokKind::Op(&restored[i..end]);
                out.push(CodeTok {
                    line,
                    col: line_col,
                    byte_offset: i,
                    kind,
                });
                advance_position(&restored[i..end], &mut line, &mut line_col);
                i = end;
            }
            holes.opens_next = opens;
            continue;
        }
        let ch = bytes[i];
        if ch == b'\n' {
            line += 1;
            i += 1;
            line_col = 0;
            continue;
        }
        if ch.is_ascii_whitespace() {
            line_col += 1;
            i += 1;
            continue;
        }
        let col = line_col;
        let byte_offset = i;
        let rest = &restored[i..];
        let mut kind = if ch == b'"' {
            // `s!"..."`, `m!"..."` and the like interpolate, a plain `"..."` does not.
            let interpolated = i > 0 && bytes[i - 1] == b'!';
            let (end, opens) = string_segment_end(restored, i + 1, interpolated);
            i = end;
            holes.opens_next = opens;
            CodeTokKind::Op(&restored[byte_offset..end])
        } else if rest.starts_with('⟨') || matches!(ch, b'(' | b'[' | b'{') {
            if ch == b'{' {
                holes.open_brace();
            }
            i += rest.chars().next().map_or(1, char::len_utf8);
            CodeTokKind::Open
        } else if rest.starts_with('⟩') || matches!(ch, b')' | b']' | b'}') {
            resume_string = ch == b'}' && holes.close_brace();
            i += rest.chars().next().map_or(1, char::len_utf8);
            CodeTokKind::Close
        } else if let Some(len) = raw_string_len(rest).or_else(|| char_literal_len(rest)) {
            i += len;
            CodeTokKind::Op(&restored[byte_offset..i])
        } else if ch == b';' {
            i += 1;
            CodeTokKind::Semi
        } else if ch == b',' {
            i += 1;
            CodeTokKind::Comma
        } else if rest.starts_with(":=") {
            i += 2;
            CodeTokKind::Assign
        } else if ch == b':' {
            i += 1;
            CodeTokKind::Colon
        } else if rest.starts_with("=>") {
            i += 2;
            CodeTokKind::Arrow
        } else if ch == b'|' && !rest.starts_with("||") && !rest.starts_with("|>") {
            i += 1;
            CodeTokKind::Pipe
        } else if rest.starts_with('←') {
            i += '←'.len_utf8();
            CodeTokKind::Assign
        } else if rest.starts_with('λ') {
            // `λ` is a binder keyword like `fun`, although it is not an identifier character.
            i += 'λ'.len_utf8();
            CodeTokKind::Word("λ")
        } else if rest.chars().next().is_some_and(is_word_start_char) {
            CodeTokKind::Word(scan_subtoken_word(restored, &mut i))
        } else {
            CodeTokKind::Op(scan_subtoken_op(restored, &mut i))
        };
        if i == byte_offset {
            i += rest.chars().next().map_or(1, char::len_utf8);
            kind = CodeTokKind::Op(&restored[byte_offset..i]);
        }
        advance_position(&restored[byte_offset..i], &mut line, &mut line_col);
        out.push(CodeTok {
            line,
            col,
            byte_offset,
            kind,
        });
    }
    out
}

#[derive(Clone, Copy)]
enum BindWait {
    Fun {
        frame_depth: usize,
        min_col: usize,
        shadows: bool,
        type_depth: Option<usize>,
    },
    Let {
        frame_depth: usize,
        col: usize,
        shadows: bool,
        in_rhs: bool,
        rhs_line: usize,
        type_depth: Option<usize>,
        is_if_let: bool,
    },
}

impl BindWait {
    fn frame_depth(self) -> usize {
        match self {
            Self::Fun { frame_depth, .. } | Self::Let { frame_depth, .. } => frame_depth,
        }
    }
}

#[derive(Clone, Copy)]
enum ScopeFrame {
    Root {
        shadowed: bool,
    },
    Delim {
        shadowed: bool,
    },
    Then {
        delim_depth: usize,
        shadowed: bool,
        else_shadowed: bool,
    },
    Else {
        delim_depth: usize,
        body_col: Option<usize>,
        shadowed: bool,
    },
    Fun {
        delim_depth: usize,
        min_col: usize,
        arrow_line: usize,
        shadowed: bool,
    },
    Do {
        delim_depth: usize,
        body_col: Option<usize>,
        shadowed: bool,
    },
    Match {
        delim_depth: usize,
        in_scrutinee: bool,
        pipe_col: Option<usize>,
        in_pattern: bool,
        entry_shadowed: bool,
        arm_shadowed: bool,
    },
}

impl ScopeFrame {
    fn is_delim(self) -> bool {
        matches!(self, Self::Delim { .. } | Self::Root { .. })
    }

    fn shadowed(self) -> bool {
        match self {
            Self::Root { shadowed }
            | Self::Delim { shadowed }
            | Self::Then { shadowed, .. }
            | Self::Else { shadowed, .. }
            | Self::Fun { shadowed, .. }
            | Self::Do { shadowed, .. } => shadowed,
            Self::Match { arm_shadowed, .. } => arm_shadowed,
        }
    }

    fn set_shadowed(&mut self, val: bool) {
        match self {
            Self::Root { shadowed }
            | Self::Delim { shadowed }
            | Self::Then { shadowed, .. }
            | Self::Else { shadowed, .. }
            | Self::Fun { shadowed, .. }
            | Self::Do { shadowed, .. } => *shadowed = val,
            Self::Match { arm_shadowed, .. } => *arm_shadowed = val,
        }
    }
}

fn word_uses_outer_input_json(word: &str) -> bool {
    let Some(parts) = split_lean_dots(word) else {
        return false;
    };
    parts
        .first()
        .and_then(|first| parse_lean_ident_segment(first))
        == Some("inputJson")
}

fn word_binds_input_json(word: &str) -> bool {
    parse_lean_ident_segment(word) == Some("inputJson")
}

struct InputJsonTracker {
    frames: Vec<ScopeFrame>,
    delim_depth: usize,
    binders: Vec<BindWait>,
    pending_ifs: Vec<(usize, bool)>,
    last_was_if: bool,
}

impl InputJsonTracker {
    fn new() -> Self {
        Self {
            frames: vec![ScopeFrame::Root { shadowed: false }],
            delim_depth: 0,
            binders: Vec::new(),
            pending_ifs: Vec::new(),
            last_was_if: false,
        }
    }

    fn cur_shadowed(&self) -> bool {
        self.frames.last().is_some_and(|f| f.shadowed())
    }

    fn apply_shadow(&mut self, shadows: bool) {
        if shadows && let Some(top) = self.frames.last_mut() {
            top.set_shadowed(true);
        }
    }

    fn prune_binders_above_frames(&mut self) {
        let len = self.frames.len();
        while self.binders.last().is_some_and(|b| b.frame_depth() > len) {
            self.binders.pop();
        }
    }

    fn finish_let_if_ended(&mut self, tok: &CodeTok<'_>) -> bool {
        let depth = self.frames.len();
        if let Some(BindWait::Let {
            frame_depth,
            col,
            shadows,
            in_rhs: true,
            rhs_line,
            ..
        }) = self.binders.last().copied()
            && depth == frame_depth
            && (matches!(
                tok.kind,
                CodeTokKind::Semi | CodeTokKind::Comma | CodeTokKind::Word("in" | "else")
            ) || (tok.line > rhs_line && tok.col <= col))
        {
            self.binders.pop();
            self.apply_shadow(shadows);
            return matches!(tok.kind, CodeTokKind::Semi | CodeTokKind::Word("in"));
        }
        false
    }

    fn pop_layout_frames(&mut self, tok: &CodeTok<'_>) {
        loop {
            match self.frames.last().copied() {
                Some(
                    ScopeFrame::Do {
                        delim_depth,
                        body_col: Some(c),
                        ..
                    }
                    | ScopeFrame::Else {
                        delim_depth,
                        body_col: Some(c),
                        ..
                    },
                ) if delim_depth == self.delim_depth && tok.col < c => {
                    self.frames.pop();
                    self.prune_binders_above_frames();
                }
                Some(ScopeFrame::Fun {
                    delim_depth,
                    min_col,
                    arrow_line,
                    ..
                }) if delim_depth == self.delim_depth
                    && (matches!(tok.kind, CodeTokKind::Comma | CodeTokKind::Semi)
                        || (tok.line > arrow_line && tok.col <= min_col)) =>
                {
                    self.frames.pop();
                    self.prune_binders_above_frames();
                }
                Some(ScopeFrame::Match {
                    delim_depth,
                    in_scrutinee: false,
                    pipe_col: Some(c),
                    ..
                }) if delim_depth == self.delim_depth
                    && !matches!(tok.kind, CodeTokKind::Pipe)
                    && tok.col < c =>
                {
                    self.frames.pop();
                    self.prune_binders_above_frames();
                }
                _ => break,
            }
        }
        if let Some(
            ScopeFrame::Do {
                delim_depth,
                body_col,
                ..
            }
            | ScopeFrame::Else {
                delim_depth,
                body_col,
                ..
            },
        ) = self.frames.last_mut()
            && *delim_depth == self.delim_depth
            && body_col.is_none()
        {
            *body_col = Some(tok.col);
        }
    }

    fn handle_close(&mut self) {
        while let Some(frame) = self.frames.pop() {
            if frame.is_delim() {
                break;
            }
        }
        if self.frames.is_empty() {
            self.frames.push(ScopeFrame::Root { shadowed: false });
        } else {
            self.delim_depth = self.delim_depth.saturating_sub(1);
        }
        self.prune_binders_above_frames();
        let depth = self.frames.len();
        for b in &mut self.binders {
            match b {
                BindWait::Fun { type_depth, .. } | BindWait::Let { type_depth, .. } => {
                    if type_depth.is_some_and(|td| td > depth) {
                        *type_depth = None;
                    }
                }
            }
        }
        while self
            .pending_ifs
            .last()
            .is_some_and(|&(d, _)| d > self.delim_depth)
        {
            self.pending_ifs.pop();
        }
    }

    fn handle_then(&mut self) {
        let base_shadowed = self.cur_shadowed();
        // Only an `if let` binding ends at `then`, and it scopes over the `then` branch alone.
        // A plain `let` whose initializer holds this `if` is not in scope until it ends.
        let mut if_let_shadow = false;
        if let Some(BindWait::Let {
            frame_depth,
            shadows,
            in_rhs: true,
            is_if_let: true,
            ..
        }) = self.binders.last().copied()
            && frame_depth == self.frames.len()
        {
            self.binders.pop();
            if_let_shadow = shadows;
        }
        let if_shadow = if self
            .pending_ifs
            .last()
            .is_some_and(|&(d, _)| d == self.delim_depth)
        {
            self.pending_ifs.pop().is_some_and(|(_, s)| s)
        } else {
            false
        };
        self.frames.push(ScopeFrame::Then {
            delim_depth: self.delim_depth,
            shadowed: base_shadowed || if_shadow || if_let_shadow,
            else_shadowed: base_shadowed || if_shadow,
        });
    }

    fn handle_else(&mut self) {
        let mut else_shadowed = None;
        while let Some(top) = self.frames.last().copied() {
            match top {
                ScopeFrame::Then {
                    delim_depth,
                    else_shadowed: es,
                    ..
                } if delim_depth == self.delim_depth => {
                    else_shadowed = Some(es);
                    self.frames.pop();
                    break;
                }
                f if !f.is_delim() => {
                    self.frames.pop();
                }
                _ => break,
            }
        }
        self.prune_binders_above_frames();
        let shadowed = else_shadowed.unwrap_or_else(|| self.cur_shadowed());
        self.frames.push(ScopeFrame::Else {
            delim_depth: self.delim_depth,
            body_col: None,
            shadowed,
        });
    }

    fn handle_word(&mut self, w: &str, tok: &CodeTok<'_>) -> bool {
        let depth = self.frames.len();
        match w {
            "fun" | "λ" => self.binders.push(BindWait::Fun {
                frame_depth: depth,
                min_col: tok.col,
                shadows: false,
                type_depth: None,
            }),
            "let" | "have" => self.binders.push(BindWait::Let {
                frame_depth: depth,
                col: tok.col,
                shadows: false,
                in_rhs: false,
                rhs_line: tok.line,
                type_depth: None,
                is_if_let: self.last_was_if,
            }),
            "do" => self.frames.push(ScopeFrame::Do {
                delim_depth: self.delim_depth,
                body_col: None,
                shadowed: self.cur_shadowed(),
            }),
            "if" => self.pending_ifs.push((self.delim_depth, false)),
            "then" => self.handle_then(),
            "else" => self.handle_else(),
            "match" => {
                let s = self.cur_shadowed();
                self.frames.push(ScopeFrame::Match {
                    delim_depth: self.delim_depth,
                    in_scrutinee: true,
                    pipe_col: None,
                    in_pattern: false,
                    entry_shadowed: s,
                    arm_shadowed: s,
                });
            }
            "with" => {
                if let Some(ScopeFrame::Match { in_scrutinee, .. }) = self.frames.last_mut() {
                    *in_scrutinee = false;
                }
            }
            _ => {
                if let Some(
                    BindWait::Fun {
                        shadows,
                        type_depth,
                        ..
                    }
                    | BindWait::Let {
                        in_rhs: false,
                        shadows,
                        type_depth,
                        ..
                    },
                ) = self.binders.last_mut()
                    && type_depth.is_none()
                {
                    if word_binds_input_json(w) {
                        *shadows = true;
                    }
                    return false;
                }
                if let Some(ScopeFrame::Match {
                    in_pattern: true,
                    arm_shadowed,
                    ..
                }) = self.frames.last_mut()
                {
                    if word_binds_input_json(w) {
                        *arm_shadowed = true;
                    }
                    return false;
                }
                if !self.cur_shadowed() && word_uses_outer_input_json(w) {
                    return true;
                }
            }
        }
        false
    }

    fn step(&mut self, tok: CodeTok<'_>) -> bool {
        let uses_outer = self.step_token(tok);
        self.last_was_if = matches!(tok.kind, CodeTokKind::Word("if"));
        uses_outer
    }

    fn step_token(&mut self, tok: CodeTok<'_>) -> bool {
        if self.finish_let_if_ended(&tok) {
            return false;
        }
        if !matches!(tok.kind, CodeTokKind::Close) {
            self.pop_layout_frames(&tok);
        }
        let depth = self.frames.len();
        match tok.kind {
            CodeTokKind::Open => {
                self.delim_depth += 1;
                self.frames.push(ScopeFrame::Delim {
                    shadowed: self.cur_shadowed(),
                });
            }
            CodeTokKind::Close => self.handle_close(),
            CodeTokKind::Semi | CodeTokKind::Comma | CodeTokKind::Op(_) => {}
            CodeTokKind::Colon => {
                if let Some(
                    BindWait::Fun { type_depth, .. }
                    | BindWait::Let {
                        in_rhs: false,
                        type_depth,
                        ..
                    },
                ) = self.binders.last_mut()
                {
                    type_depth.get_or_insert(depth);
                }
            }
            CodeTokKind::Assign => {
                if let Some(BindWait::Let {
                    frame_depth,
                    in_rhs,
                    rhs_line,
                    type_depth,
                    ..
                }) = self.binders.last_mut()
                    && *frame_depth == depth
                    && !*in_rhs
                {
                    *in_rhs = true;
                    *rhs_line = tok.line;
                    *type_depth = None;
                }
            }
            CodeTokKind::Pipe => {
                if let Some(ScopeFrame::Match {
                    delim_depth,
                    in_scrutinee: false,
                    pipe_col,
                    in_pattern,
                    entry_shadowed,
                    arm_shadowed,
                }) = self.frames.last_mut()
                    && *delim_depth == self.delim_depth
                {
                    pipe_col.get_or_insert(tok.col);
                    *arm_shadowed = *entry_shadowed;
                    *in_pattern = true;
                }
            }
            CodeTokKind::Arrow => {
                if let Some(BindWait::Fun {
                    frame_depth,
                    min_col,
                    shadows,
                    ..
                }) = self.binders.last().copied()
                    && frame_depth == depth
                {
                    self.binders.pop();
                    self.frames.push(ScopeFrame::Fun {
                        delim_depth: self.delim_depth,
                        min_col,
                        arrow_line: tok.line,
                        shadowed: self.cur_shadowed() || shadows,
                    });
                } else if let Some(ScopeFrame::Match { in_pattern, .. }) = self.frames.last_mut() {
                    *in_pattern = false;
                }
            }
            CodeTokKind::Word(w) => return self.handle_word(w, &tok),
        }
        false
    }
}

fn arm_uses_outer_input_json(rhs_code: &str, initial_col: usize) -> bool {
    let mut tracker = InputJsonTracker::new();
    let tokens = code_subtokens(rhs_code, initial_col);
    let mut i = 0;
    while i < tokens.len() {
        let tok = tokens[i];
        if let CodeTokKind::Word("fun" | "λ") = tok.kind
            && matches!(tokens.get(i + 1).map(|t| t.kind), Some(CodeTokKind::Pipe))
        {
            tracker.pop_layout_frames(&tok);
            let s = tracker.cur_shadowed();
            tracker.frames.push(ScopeFrame::Match {
                delim_depth: tracker.delim_depth,
                in_scrutinee: false,
                pipe_col: None,
                in_pattern: false,
                entry_shadowed: s,
                arm_shadowed: s,
            });
            i += 1;
            continue;
        }
        if let CodeTokKind::Word("if") = tok.kind
            && let Some(CodeTokKind::Word(binder)) = tokens.get(i + 1).map(|t| t.kind)
            && matches!(tokens.get(i + 2).map(|t| t.kind), Some(CodeTokKind::Colon))
            && let Some(ident) = parse_lean_ident_segment(binder)
            && !is_lean_keyword(ident)
        {
            tracker.pop_layout_frames(&tok);
            tracker
                .pending_ifs
                .push((tracker.delim_depth, word_binds_input_json(binder)));
            i += 3;
            continue;
        }
        if tracker.step(tok) {
            return true;
        }
        i += 1;
    }
    false
}

fn plan_empty_compile(
    root: &Path,
    active_slugs: &BTreeSet<&str>,
    opts: &CompileOptions,
) -> Result<PlannedCompile, String> {
    super::harness::check_no_orphan_harnesses(root, active_slugs)?;
    let formal_dir = root.join("formal");
    let specs_root = formal_dir.join("Specs");
    let spec_sources = load_spec_sources(&specs_root)?;
    let mut files = Vec::new();
    let mut root_imports = Vec::new();
    let mut root_specs_entry = None;

    let entry = formal_dir.join("Specs.lean");
    if let Some(existing) = read_optional(&entry)? {
        let pruned = prune_specs_imports(&existing, &specs_root)?;
        let stripped = strip_lean_comments_and_literals(&pruned)?;
        let (preamble, imports, _) = parse_header(&pruned, &stripped);
        root_specs_entry = Some(SpecsEntry {
            has_module: preamble.has_module,
            imports: imports.clone(),
        });
        for imp in imports {
            if let Some(spec) = imp.spec {
                root_imports.push(spec);
            }
        }
        if pruned != existing {
            files.push((entry, pruned));
        }
    }

    let main = formal_dir.join("Main.lean");
    if let Some(existing) = read_optional(&main)? {
        let main_next = if is_generated_bdd_main(&existing)? {
            let pruned = prune_main_lean(
                &existing,
                &BTreeSet::new(),
                &specs_root,
                root_specs_entry.as_ref(),
                &spec_sources,
                None,
            )?;
            settle_input_binder(&pruned)?
        } else {
            existing.clone()
        };
        let stripped = strip_lean_comments_and_literals(&main_next)?;
        let (_, imports, _) = parse_header(&main_next, &stripped);
        for imp in imports {
            if let Some(spec) = imp.spec {
                root_imports.push(spec);
            }
        }
        if main_next != existing {
            files.push((main, main_next));
        }
    }

    let reachable = reachable_for_pruning_specs(&root_imports, &spec_sources);
    let needs_oracle_wire = reachable.contains("OracleWire")
        || spec_sources.iter().any(|spec| {
            spec.imports
                .iter()
                .any(|imp| imp.spec.as_ref().is_some_and(|s| s.fs_stem == "OracleWire"))
        });
    let wire = specs_root.join("OracleWire.lean");
    if needs_oracle_wire && !wire.is_file() {
        files.push((wire, ORACLE_WIRE_TEMPLATE.into()));
    }
    let installation = (!opts.no_agents)
        .then(|| agents::plan_install(root))
        .transpose()?;
    Ok(PlannedCompile {
        files,
        removals: Vec::new(),
        installation,
        metadata_from: BTreeMap::new(),
    })
}

fn reachable_for_pruning_specs(
    roots: &[SpecImport],
    spec_sources: &[SpecSource],
) -> BTreeSet<String> {
    let mut seen = BTreeSet::new();
    let mut queue: std::collections::VecDeque<String> =
        roots.iter().map(|imp| imp.fs_stem.clone()).collect();
    while let Some(stem) = queue.pop_front() {
        if !seen.insert(stem.clone()) {
            continue;
        }
        if let Some(spec) = find_spec_source(spec_sources, &stem) {
            for imp in &spec.imports {
                if let Some(target) = &imp.spec
                    && !seen.contains(&target.fs_stem)
                {
                    queue.push_back(target.fs_stem.clone());
                }
            }
        }
    }
    seen
}

fn prune_specs_imports(existing: &str, specs_root: &Path) -> Result<String, String> {
    let stripped = strip_lean_comments_and_literals(existing)?;
    let (_, imports, _) = parse_header(existing, &stripped);
    let drop: Vec<_> = imports
        .into_iter()
        .filter(|imp| {
            imp.spec.as_ref().is_some_and(|spec| {
                spec.fs_stem != "OracleWire" && !spec_module_exists(specs_root, &spec.fs_stem)
            })
        })
        .map(|imp| imp.span)
        .collect();
    Ok(strip_byte_spans(existing, &drop))
}

fn empty_generated_main_lean() -> String {
    render_main_lean_template("__ARM__", "__MOD__")
        .replace("import Specs.__MOD__\n", "")
        .replace("(inputJson : Json)", "(_inputJson : Json)")
        .replace("  __ARM__\n", "")
}

fn empty_generated_main_body() -> Result<String, String> {
    let template = empty_generated_main_lean();
    let stripped = strip_lean_comments_and_literals(&template)?;
    let (_, _, after_imports) = parse_header(&template, &stripped);
    Ok(template[after_imports..].replace("(_inputJson : Json)", "(inputJson : Json)"))
}

fn is_generated_bdd_main(existing: &str) -> Result<bool, String> {
    let stripped_all = strip_lean_comments_and_literals(existing)?;
    let comments_only = strip_comments_keep_idents(existing)?;
    let (preamble, imports, _) = parse_header(existing, &stripped_all);
    let mut has_json = false;
    let mut has_wire = false;
    let mut has_root_specs = false;
    let mut drop_spans: Vec<Range<usize>> = Vec::new();
    if preamble.span_end > 0 {
        drop_spans.push(0..preamble.span_end);
    }
    for imp in imports {
        if imp.spec.is_some() {
            if imp.spec.as_ref().is_some_and(|s| s.fs_stem == "OracleWire") {
                has_wire = true;
            }
        } else if imp.module_path == "Lean.Data.Json" {
            has_json = true;
        } else if imp.is_root_specs {
            has_root_specs = true;
        } else {
            return Ok(false);
        }
        drop_spans.push(imp.span);
    }
    if !has_json || !(has_wire || has_root_specs) {
        return Ok(false);
    }
    if let Some((arms, _)) = parse_dispatch_arms(existing, &stripped_all, &comments_only) {
        drop_spans.extend(
            arms.into_iter()
                .filter(|a| !a.imps.is_empty())
                .map(|a| a.span),
        );
    }
    drop_spans.sort_by_key(|r| r.start);
    let remainder = strip_byte_spans(existing, &drop_spans);
    let rem_stripped = strip_lean_comments_and_literals(&remainder)?;
    let remainder_rewritten = rewrite_dispatch_input_binder(&remainder, &rem_stripped, true);
    let mut remainder_stripped = strip_comments_keep_idents(&remainder_rewritten)?;
    if preamble.has_module {
        remainder_stripped = remainder_stripped.replace("public def main", "def main");
    }
    let skeleton = empty_generated_main_body()?;
    Ok(significant_lines(&remainder_stripped)
        .map(str::trim)
        .map(|line| {
            if line == SIGNED_TOKENS.trim() {
                UNSIGNED_TOKENS.trim()
            } else {
                line
            }
        })
        .eq(significant_lines(&skeleton).map(str::trim)))
}

/// The active features and the slugs of the harnesses this compile retires.
struct ActiveRoutes<'a> {
    features: &'a [FeatureSpec],
    retired_slugs: BTreeSet<String>,
}

impl ActiveRoutes<'_> {
    fn owns(&self, route: &str) -> bool {
        self.features
            .iter()
            .any(|f| f.slug == route || strip_numeric_prefix(&f.slug) == route)
    }

    /// A generated arm for an active feature's module is replaced only when every route it
    /// serves stays served or belonged to a retired harness. A renumbered alias someone kept on
    /// purpose is never dropped.
    fn replaces(&self, arm: &DispatchArm) -> bool {
        !self.features.iter().any(|f| arm.matches_feature(f))
            && self.features.iter().any(|f| {
                arm.has_generated_route_shape(f)
                    && arm.routes.iter().all(|route| {
                        *route == f.slug
                            || route == strip_numeric_prefix(&f.slug)
                            || self.retired_slugs.contains(route)
                    })
            })
    }
}

fn prune_main_lean(
    existing: &str,
    keep_stems: &BTreeSet<String>,
    specs_root: &Path,
    specs_entry: Option<&SpecsEntry>,
    spec_sources: &[SpecSource],
    active: Option<&ActiveRoutes<'_>>,
) -> Result<String, String> {
    let stripped = strip_lean_comments_and_literals(existing)?;
    let comments_only = strip_comments_keep_idents(existing)?;
    let (preamble, header_imports, _) = parse_header(existing, &stripped);
    let mut drop_spans = Vec::new();
    let mut kept_imports = Vec::new();
    for imp in header_imports {
        let should_drop = imp.spec.as_ref().is_some_and(|spec| {
            spec.fs_stem != "OracleWire"
                && !keep_stems.contains(&spec.fs_stem.to_ascii_lowercase())
                && !spec_module_exists(specs_root, &spec.fs_stem)
        });
        if should_drop {
            drop_spans.push(imp.span);
        } else {
            kept_imports.push(imp);
        }
    }
    let reachable = collect_pruning_reachability(
        preamble.has_module,
        &kept_imports,
        specs_entry,
        spec_sources,
    )?;
    if let Some((arms, _)) = parse_dispatch_arms(existing, &stripped, &comments_only) {
        for arm in arms {
            let drop_for_feature = active.is_some_and(|active| active.replaces(&arm));
            // Only a generated arm whose spec module is gone and whose routes no active feature
            // owns is retired. A custom arm is never pruned: its target may be reached through
            // imports this scan cannot follow.
            let retired = arm.imps.len() == 1
                && arm.is_canonical_for_module(&arm.imps[0].fs_stem)
                && !active.is_some_and(|active| arm.routes.iter().any(|r| active.owns(r)))
                && arm.imps.iter().all(|target| {
                    target.fs_stem != "OracleWire"
                        && !keep_stems.contains(&target.fs_stem.to_ascii_lowercase())
                        && !spec_module_exists(specs_root, &target.fs_stem)
                        && !declares_eval_wire_target(
                            spec_sources,
                            &reachable,
                            keep_stems,
                            target,
                            Some((existing, &stripped)),
                        )
                });
            if drop_for_feature || retired {
                drop_spans.push(arm.span);
            }
        }
    }
    drop_spans.sort_by_key(|r| r.start);
    Ok(strip_byte_spans(existing, &drop_spans))
}

fn dispatch_arm(feature: &FeatureSpec) -> String {
    render_dispatch_arm(
        &feature.slug,
        strip_numeric_prefix(&feature.slug),
        &feature.module,
    )
}

fn insert_dispatch(existing: &str, arm: &str, feature: &FeatureSpec) -> Result<String, String> {
    let module = &feature.module;
    let mut source = add_import(existing, &format!("import Specs.{module}"))?;
    let stripped_all = strip_lean_comments_and_literals(&source)?;
    let comments_only = strip_comments_keep_idents(&source)?;
    let (arms, other_offset) = parse_dispatch_arms(&source, &stripped_all, &comments_only)
        .ok_or_else(|| out_of_sync(Path::new("formal/Main.lean")))?;
    let want_routes = [feature.slug.as_str(), strip_numeric_prefix(&feature.slug)];
    for existing_arm in &arms {
        if existing_arm.matches_feature(feature) {
            return Ok(source);
        }
        if want_routes
            .iter()
            .any(|route| existing_arm.routes.iter().any(|r| r == route))
        {
            return Err(format!(
                "formal/Main.lean already uses a route for {:?}",
                feature.slug
            ));
        }
    }
    let insert_at = source[..other_offset].rfind('\n').map_or(0, |p| p + 1);
    source.insert_str(insert_at, &format!("  {arm}\n"));
    Ok(source)
}

fn add_import(source: &str, import: &str) -> Result<String, String> {
    let stripped = strip_lean_comments_and_literals(source)?;
    let (_, imports, after_imports) = parse_header(source, &stripped);
    let wanted = import
        .trim()
        .strip_prefix("import ")
        .and_then(parse_spec_module_path);
    if imports.iter().any(|imp| match (&imp.spec, &wanted) {
        (Some(a), Some(b)) => a.canonical_key == b.canonical_key,
        _ => imp.render() == import.trim(),
    }) {
        return Ok(source.to_owned());
    }
    let separator = if after_imports != 0 && !source[..after_imports].ends_with('\n') {
        "\n"
    } else {
        ""
    };
    Ok(format!(
        "{}{separator}{import}\n{}",
        &source[..after_imports],
        &source[after_imports..]
    ))
}

pub(crate) fn read_optional(path: &Path) -> Result<Option<String>, String> {
    match fs::read_to_string(path) {
        Ok(content) => Ok(Some(content)),
        Err(err) if err.kind() == ErrorKind::NotFound => Ok(None),
        Err(err) => Err(format!("reading {}: {err}", path.display())),
    }
}

pub(crate) fn write_if_changed(path: &Path, source: &str) -> Result<(), String> {
    if read_optional(path)?.as_deref() == Some(source) {
        return Ok(());
    }
    create_dir_all_for(path)?;
    fs::write(path, source).map_err(|err| format!("writing {}: {err}", path.display()))
}

fn lean_string(value: &str) -> String {
    let mut text = String::from("\"");
    for ch in value.chars() {
        match ch {
            '"' | '\\' => {
                text.push('\\');
                text.push(ch);
            }
            '\n' => text.push_str("\\n"),
            '\r' => text.push_str("\\r"),
            '\t' => text.push_str("\\t"),
            c if u32::from(c) < 32 || c == '\u{7f}' => {
                let _ = write!(text, "\\x{:02x}", u32::from(c));
            }
            c => text.push(c),
        }
    }
    text.push('"');
    text
}

/// The type of a field in the summary `compile` prints.
pub(super) fn describe_type(ty: &KnownWireType) -> String {
    match ty {
        KnownWireType::Enum { variants, .. } => variants.join("|"),
        KnownWireType::Object { fields, .. } => format!("{{{}}}", describe_fields(fields)),
        KnownWireType::Array(element) => match &**element {
            KnownWireType::Enum { .. } => format!("List ({})", describe_type(element)),
            _ => format!("List {}", describe_type(element)),
        },
        KnownWireType::Option(inner) => match &**inner {
            KnownWireType::Enum { .. } => format!("({}) or null", describe_type(inner)),
            _ => format!("{} or null", describe_type(inner)),
        },
        _ => type_name(ty),
    }
}

fn describe_fields(fields: &Fields) -> String {
    let fields: Vec<_> = fields
        .iter()
        .map(|(name, ty)| format!("{name}: {}", describe_type(ty)))
        .collect();
    fields.join(", ")
}

pub(super) fn type_name(ty: &KnownWireType) -> String {
    match ty {
        KnownWireType::Nat => "Nat".into(),
        KnownWireType::Int => "Int".into(),
        KnownWireType::Bool => "Bool".into(),
        KnownWireType::String => "String".into(),
        KnownWireType::Enum { name, .. }
        | KnownWireType::Object {
            type_name: name, ..
        } => name.clone(),
        KnownWireType::Array(element) => format!("(List {})", type_name(element)),
        KnownWireType::Option(inner) => format!("(Option {})", type_name(inner)),
    }
}

fn render_declarations(out: &mut String, ty: &KnownWireType) {
    match ty {
        KnownWireType::Enum { name, variants } => {
            let _ = writeln!(out, "inductive {name} where");
            for variant in variants {
                let _ = writeln!(out, "  | «{variant}»");
            }
        }
        KnownWireType::Object {
            type_name: name,
            fields,
        } => {
            for field in fields.values() {
                render_declarations(out, field);
            }
            let _ = writeln!(out, "structure {name} where");
            for (field, ty) in fields {
                let field = lean_field_name(field);
                let _ = writeln!(out, "  {field} : {}", type_name(ty));
            }
        }
        KnownWireType::Array(element) | KnownWireType::Option(element) => {
            render_declarations(out, element);
            return;
        }
        _ => return,
    }
    out.push_str("  deriving Repr, DecidableEq, FromJson, ToJson\n\n");
}

pub(super) fn render_types(feature: &FeatureSpec) -> String {
    let mut out = format!("{TYPES_BEGIN}\n");
    for (name, fields) in [
        ("SpecInput", &feature.input),
        ("SpecOutput", &feature.output),
    ] {
        render_declarations(
            &mut out,
            &KnownWireType::Object {
                type_name: name.into(),
                fields: fields.clone(),
            },
        );
    }

    let _ = writeln!(out, "{TYPES_END}");
    out
}

fn render_wire(feature: &FeatureSpec) -> String {
    let mut out =
        format!("{WIRE_BEGIN}\n\ndef evalWireJson (j : Json) : Except String Json := do\n");
    validate_object(&mut out, &feature.input, "j", "payload", 4);
    let _ = writeln!(
        out,
        "    let input ← Lean.fromJson? (α := SpecInput) j\n    let encoded := Lean.toJson (_root_.Specs.{}.evaluate input)",
        feature.module
    );
    validate_object(&mut out, &feature.output, "encoded", "result", 4);
    let _ = write!(out, "    pure encoded\n\n{WIRE_END}\n");
    out
}

fn validate_object(out: &mut String, fields: &Fields, expr: &str, context: &str, spaces: usize) {
    let keys = fields
        .keys()
        .map(|key| lean_string(key))
        .collect::<Vec<_>>()
        .join(", ");
    let _ = writeln!(
        out,
        "{:spaces$}OracleWire.checkExactKeys \"{context}\" [{keys}] {expr}",
        ""
    );
    for (field, ty) in fields {
        if matches!(ty, KnownWireType::Enum { .. } | KnownWireType::String) {
            let _ = writeln!(
                out,
                "{:spaces$}OracleWire.requireStrField \"{context}\" \"{field}\" {expr}",
                ""
            );
        } else if !matches!(ty, KnownWireType::Bool) {
            let var = format!(
                "{}_{}",
                context.replace("[]", "_item").replace('.', "_"),
                field
            );
            let _ = writeln!(
                out,
                "{:spaces$}let {var} ← OracleWire.getObjField \"{context}\" \"{field}\" {expr}",
                ""
            );
            validate_node(out, ty, &var, &format!("{context}.{field}"), spaces);
        }
    }
}

fn validate_node(out: &mut String, ty: &KnownWireType, expr: &str, context: &str, spaces: usize) {
    match ty {
        KnownWireType::Object { fields, .. } => validate_object(out, fields, expr, context, spaces),
        KnownWireType::Array(element) => {
            let name = format!("item{spaces}");
            let _ = writeln!(
                out,
                "{:spaces$}for {name} in (← OracleWire.getArrElems \"{context}\" {expr}) do",
                ""
            );
            validate_node(out, element, &name, &format!("{context}[]"), spaces + 2);
        }
        KnownWireType::Nat => {
            let _ = writeln!(
                out,
                "{:spaces$}OracleWire.checkSafeNat \"{context}\" (← Lean.fromJson? (α := Nat) {expr})",
                ""
            );
        }
        KnownWireType::Int => {
            let _ = writeln!(
                out,
                "{:spaces$}OracleWire.checkSafeNat \"{context}\" (← Lean.fromJson? (α := Int) {expr}).natAbs",
                ""
            );
        }
        KnownWireType::Option(inner) => {
            let _ = writeln!(out, "{:spaces$}unless {expr}.isNull do", "");
            validate_node(out, inner, expr, context, spaces + 2);
        }
        KnownWireType::Enum { .. } | KnownWireType::String => {
            let _ = writeln!(out, "{:spaces$}let _ ← {expr}.getStr?", "");
        }
        KnownWireType::Bool => {
            let _ = writeln!(out, "{:spaces$}let _ ← {expr}.getBool?", "");
        }
    }
}

fn render_object(fields: &Fields, value: &super::Bindings, name: &str) -> Result<String, String> {
    if fields.is_empty() {
        return Ok(format!("{name}.mk"));
    }
    let assignments = fields
        .iter()
        .map(|(key, ty)| {
            let value = value
                .get(key)
                .ok_or_else(|| format!("missing field {key:?} in {name}"))?;
            Ok(format!(
                "{} := {}",
                lean_field_name(key),
                render_value(ty, value)?
            ))
        })
        .collect::<Result<Vec<_>, String>>()?
        .join(", ");
    Ok(format!("{{ {assignments} : {name} }}"))
}

fn render_value(ty: &KnownWireType, value: &Value) -> Result<String, String> {
    Ok(match (ty, value) {
        (KnownWireType::Nat | KnownWireType::Int | KnownWireType::Bool, _) => value.to_string(),
        (KnownWireType::Option(_), Value::Null) => "none".into(),
        (KnownWireType::Option(inner), _) => {
            let value = render_value(inner, value)?;
            if value.starts_with('-') {
                format!("(some ({value}))")
            } else {
                format!("(some {value})")
            }
        }
        (KnownWireType::String, Value::String(s)) => lean_string(s),
        (KnownWireType::Enum { name, .. }, Value::String(s)) => format!("{name}.«{s}»"),
        (KnownWireType::Object { type_name, fields }, Value::Object(object)) => {
            render_object(fields, object, type_name)?
        }
        (KnownWireType::Array(element), Value::Array(values)) => {
            let values = values
                .iter()
                .map(|value| render_value(element, value))
                .collect::<Result<Vec<_>, _>>()?
                .join(", ");
            format!("[{values}]")
        }
        _ => return Err(format!("cannot render {value} as {}", type_name(ty))),
    })
}

fn render_stub(feature: &FeatureSpec) -> Result<String, String> {
    let mut out = String::from("\n  def evaluate (input : SpecInput) : SpecOutput :=\n");
    let (fallback, cases) = feature
        .scenarios
        .split_last()
        .ok_or("feature has no scenarios")?;
    for scenario in cases {
        let input = render_object(&feature.input, &scenario.input, "SpecInput")?;
        let output = render_object(&feature.output, &scenario.output, "SpecOutput")?;
        let _ = writeln!(out, "    if input = ({input}) then {output} else");
    }
    let output = render_object(&feature.output, &fallback.output, "SpecOutput")?;
    if cases.is_empty() {
        out = out.replace("(input :", "(_input :");
    }
    let _ = writeln!(out, "    {output}\n\n");
    Ok(out)
}

pub(super) fn render_examples(feature: &FeatureSpec) -> Result<String, String> {
    let mut out = format!("{EXAMPLES_BEGIN}\n");
    for scenario in &feature.scenarios {
        let input = render_object(&feature.input, &scenario.input, "SpecInput")?;
        let output = render_object(&feature.output, &scenario.output, "SpecOutput")?;
        let _ = write!(
            out,
            "-- Scenario: {}\nexample : evaluate ({input}) = {output} := by\n  first | decide | (simp [evaluate]; done) | rfl\n\n",
            scenario.title
        );
    }
    let _ = writeln!(out, "{EXAMPLES_END}");
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A name is refused in the feature or gives a module that the forbidden scan accepts.
    #[test]
    fn names_the_scan_looks_for_are_quoted_or_refused() {
        let dir = tempfile::tempdir().expect("formal directory");
        let mut accepted = 0;
        for name in crate::lean_audit::scanned_words() {
            let field = format!(
                "Feature: F\n  Rule: R\n    Scenario: S\n      Given {name} is 1\n      When run\n      Then ok is true\n"
            );
            let variant = format!(
                "@enum(kind: {name}, other)\nFeature: F\n  Rule: R\n    Scenario: S\n      Given kind is {name}\n      When run\n      Then ok is true\n"
            );
            for source in [field, variant] {
                let Ok(feature) = crate::gherkin::parse_feature(Some("01-names"), &source) else {
                    continue;
                };
                accepted += 1;
                let module = render_types(&feature)
                    + &render_wire(&feature)
                    + &render_examples(&feature).expect("examples");
                fs::write(dir.path().join("Names.lean"), module).expect("write module");
                crate::lean_audit::scan_forbidden_tokens_with_main(
                    dir.path(),
                    &dir.path().join("Main.lean"),
                )
                .unwrap_or_else(|err| panic!("{name}: {err}"));
            }
        }
        assert!(accepted > 50, "{accepted}");
    }

    #[test]
    fn unchanged_files_do_not_count_toward_the_size_preflight() {
        let dir = tempfile::tempdir().expect("size dir");
        let same = dir.path().join("same");
        let changed = dir.path().join("changed");
        fs::write(&same, "x".repeat(9_000)).expect("same");
        fs::write(&changed, "y".repeat(10)).expect("changed");
        let planned = PlannedCompile {
            files: vec![(same, "x".repeat(9_000)), (changed, "z".repeat(20))],
            removals: Vec::new(),
            installation: None,
            metadata_from: BTreeMap::new(),
        };
        assert_eq!(planned_write_size(&planned, std::iter::empty()), 20);
    }

    #[test]
    fn a_migrated_harness_source_counts_toward_the_size_preflight() {
        let dir = tempfile::tempdir().expect("size dir");
        let retired = dir.path().join("01_example_oracle.rs");
        let renumbered = dir.path().join("02_example_oracle.rs");
        fs::write(&retired, "x".repeat(9_000)).expect("retired");
        let planned = PlannedCompile {
            files: vec![(renumbered.clone(), "z".repeat(20))],
            removals: vec![retired.clone()],
            installation: None,
            metadata_from: BTreeMap::from([(renumbered, retired)]),
        };
        assert_eq!(planned_write_size(&planned, std::iter::empty()), 9_000);
    }

    #[cfg(unix)]
    #[test]
    fn an_acl_that_cannot_be_read_refuses_the_write() {
        let dir = tempfile::tempdir().expect("acl dir");
        let err = refuse_acl(&dir.path().join("missing")).expect_err("unknown ACL is refused");
        assert!(err.contains("cannot tell"), "{err}");
    }

    #[cfg(unix)]
    #[test]
    fn staging_never_writes_through_a_symlink_at_the_staged_name() {
        let dir = tempfile::tempdir().expect("stage dir");
        let original = dir.path().join("harness");
        let victim = dir.path().join("victim");
        fs::write(&original, "old").expect("harness");
        fs::write(&victim, "victim").expect("victim");
        let planted = dir
            .path()
            .join(format!(".bluffproof-tx-{}-0", std::process::id()));
        std::os::unix::fs::symlink(&victim, &planted).expect("plant symlink");
        let meta = fs::metadata(&original).expect("meta");
        let staged = stage_replacement(&original, &original, &mut 0, "new", &meta).expect("staged");
        assert_ne!(staged, planted);
        assert_eq!(fs::read_to_string(&staged).expect("staged"), "new");
        assert_eq!(fs::read_to_string(&victim).expect("victim"), "victim");
        assert!(
            fs::symlink_metadata(&planted)
                .expect("planted")
                .file_type()
                .is_symlink()
        );
    }

    #[cfg(unix)]
    #[test]
    fn filling_a_replacement_refuses_a_staged_path_swapped_for_a_symlink() {
        let dir = tempfile::tempdir().expect("swap dir");
        let original = dir.path().join("harness");
        let victim = dir.path().join("victim");
        fs::write(&original, "old").expect("harness");
        fs::write(&victim, "victim").expect("victim");
        let (staged, file) = create_staged_file(&original, &mut 0).expect("staged");
        fs::remove_file(&staged).expect("unlink staged");
        std::os::unix::fs::symlink(&victim, &staged).expect("plant symlink");
        let meta = fs::metadata(&original).expect("meta");
        let err = fill_replacement(&original, &staged, file, "new", &meta, || {})
            .expect_err("a swapped staged path is refused");
        assert_eq!(err.kind(), ErrorKind::Other, "{err}");
        assert!(err.to_string().contains("was replaced"), "{err}");
        assert_eq!(fs::read_to_string(&victim).expect("victim"), "victim");
    }

    #[cfg(unix)]
    #[test]
    fn filling_a_replacement_never_follows_a_symlink_swapped_in_after_creation() {
        let dir = tempfile::tempdir().expect("swap dir");
        let original = dir.path().join("harness");
        let victim = dir.path().join("victim");
        fs::write(&original, "old").expect("harness");
        fs::write(&victim, "victim").expect("victim");
        let (staged, file) = create_staged_file(&original, &mut 0).expect("staged");
        let meta = fs::metadata(&original).expect("meta");
        let err = fill_replacement(&original, &staged, file, "new", &meta, || {
            fs::remove_file(&staged).expect("unlink staged");
            std::os::unix::fs::symlink(&victim, &staged).expect("plant symlink");
        })
        .expect_err("a swapped staged path is refused");
        assert_eq!(fs::read_to_string(&victim).expect("victim"), "victim");
        assert_eq!(err.kind(), ErrorKind::Other, "{err}");
        assert!(err.to_string().contains("was replaced"), "{err}");
    }

    #[cfg(windows)]
    #[test]
    fn the_staged_name_cannot_be_moved_or_removed_while_it_is_filled() {
        let dir = tempfile::tempdir().expect("swap dir");
        let original = dir.path().join("harness");
        fs::write(&original, "old").expect("harness");
        let (staged, file) = create_staged_file(&original, &mut 0).expect("staged");
        let meta = fs::metadata(&original).expect("meta");
        let mut swapped = Vec::new();
        fill_replacement(&original, &staged, file, "new", &meta, || {
            swapped.push(fs::rename(&staged, dir.path().join("moved")).is_ok());
            swapped.push(fs::remove_file(&staged).is_ok());
        })
        .expect("filled");
        assert_eq!(swapped, [false, false]);
        assert_eq!(fs::read_to_string(&staged).expect("staged"), "new");
    }

    #[cfg(windows)]
    #[test]
    #[expect(
        clippy::permissions_set_readonly_false,
        reason = "Windows only, clears the attribute so the temp dir can be removed"
    )]
    fn filling_a_replacement_carries_the_read_only_attribute_through_the_handle() {
        let dir = tempfile::tempdir().expect("readonly dir");
        let original = dir.path().join("harness");
        fs::write(&original, "old").expect("harness");
        let mut readonly = fs::metadata(&original).expect("meta").permissions();
        readonly.set_readonly(true);
        fs::set_permissions(&original, readonly).expect("set read-only");
        let meta = fs::metadata(&original).expect("meta");
        let staged = stage_replacement(&original, &original, &mut 0, "new", &meta).expect("staged");
        let staged_perms = fs::metadata(&staged).expect("staged meta").permissions();
        assert!(staged_perms.readonly());
        assert_eq!(fs::read_to_string(&staged).expect("staged"), "new");
        for path in [&original, &staged] {
            let mut writable = fs::metadata(path).expect("meta").permissions();
            writable.set_readonly(false);
            fs::set_permissions(path, writable).expect("clear read-only");
        }
    }

    #[cfg(windows)]
    #[test]
    fn filling_a_replacement_refuses_a_staged_name_that_is_no_longer_a_file() {
        let dir = tempfile::tempdir().expect("swap dir");
        let staged = dir.path().join("staged");
        fs::create_dir(&staged).expect("directory at the staged name");
        let other = fs::File::create(dir.path().join("other")).expect("other");
        let err = ensure_staged_identity(&staged, &other).expect_err("a directory is refused");
        assert_eq!(err.kind(), ErrorKind::Other, "{err}");
        assert!(err.to_string().contains("was replaced"), "{err}");
    }

    fn no_hard_links(_: &Path, _: &Path) -> std::io::Result<()> {
        Err(std::io::Error::new(ErrorKind::Unsupported, "no hard links"))
    }

    #[test]
    fn a_backup_without_hard_links_never_replaces_a_file_put_at_its_name() {
        let dir = tempfile::tempdir().expect("nolink race dir");
        let target = dir.path().join("harness");
        fs::write(&target, "old").expect("harness");
        let taken = std::cell::RefCell::new(None);
        let mut tx = WriteTransaction::default();
        let (staged, hardlinked) = tx
            .backup_original_with(&target, no_hard_links, |from, to| {
                if taken.borrow().is_none() {
                    fs::write(to, "foreign")?;
                    *taken.borrow_mut() = Some(to.to_path_buf());
                }
                rename_no_replace(from, to)
            })
            .expect("backup");
        let taken = taken.into_inner().expect("the race ran");
        assert_eq!(fs::read_to_string(&taken).expect("foreign"), "foreign");
        assert!(!hardlinked);
        assert_ne!(staged, taken);
        assert_eq!(fs::read_to_string(&staged).expect("backup"), "old");
        assert!(!target.exists());
    }

    #[test]
    fn a_backup_without_hard_links_never_leaves_a_placeholder_behind() {
        let dir = tempfile::tempdir().expect("nolink fail dir");
        let target = dir.path().join("harness");
        fs::write(&target, "old").expect("harness");
        let mut tx = WriteTransaction::default();
        tx.backup_original_with(&target, no_hard_links, |_, _| {
            Err(std::io::Error::new(ErrorKind::Unsupported, "no rename"))
        })
        .expect_err("backup fails");
        assert_eq!(fs::read_to_string(&target).expect("kept"), "old");
        let names: Vec<_> = fs::read_dir(dir.path())
            .expect("list")
            .map(|entry| entry.expect("entry").file_name())
            .collect();
        assert_eq!(names, [target.file_name().expect("name")]);
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn a_file_system_without_a_no_replace_rename_fails_with_a_named_error() {
        use rustix::io::Errno;
        let from = Path::new("harness");
        for errno in [Errno::INVAL, Errno::NOTSUP, Errno::NOSYS] {
            let err = no_replace_rename_error(from, errno);
            assert_eq!(err.kind(), ErrorKind::Unsupported, "{err}");
            assert!(
                err.to_string()
                    .contains("no rename that refuses to replace an existing name"),
                "{err}"
            );
        }
        assert_eq!(
            no_replace_rename_error(from, Errno::EXIST).kind(),
            ErrorKind::AlreadyExists
        );
    }

    /// Plays another process that takes the first backup name between the pick and the link.
    fn racing_link(
        taken: &std::cell::RefCell<Option<PathBuf>>,
        from: &Path,
        to: &Path,
    ) -> std::io::Result<()> {
        if taken.borrow().is_none() {
            fs::write(to, "foreign")?;
            *taken.borrow_mut() = Some(to.to_path_buf());
        }
        fs::hard_link(from, to)
    }

    #[test]
    fn a_backup_name_another_process_takes_is_never_replaced() {
        let dir = tempfile::tempdir().expect("backup dir");
        let target = dir.path().join("harness");
        fs::write(&target, "old").expect("harness");
        let taken = std::cell::RefCell::new(None);
        let mut tx = WriteTransaction::default();
        let (staged, hardlinked) = tx
            .backup_original_with(
                &target,
                |from, to| racing_link(&taken, from, to),
                rename_no_replace,
            )
            .expect("backup");
        let taken = taken.into_inner().expect("the race ran");
        assert_ne!(staged, taken);
        assert_eq!(fs::read_to_string(&taken).expect("foreign"), "foreign");
        assert_eq!(fs::read_to_string(&staged).expect("backup"), "old");
        assert!(hardlinked);
        assert_eq!(fs::read_to_string(&target).expect("kept"), "old");
    }

    #[test]
    fn a_removed_file_comes_back_on_rollback_without_stray_staged_names() {
        let dir = tempfile::tempdir().expect("removal dir");
        let target = dir.path().join("01_example_oracle.rs");
        fs::write(&target, "old").expect("harness");
        let mut tx = WriteTransaction::default();
        tx.remove_file(&target).expect("remove");
        assert!(!target.exists());
        assert_eq!(tx.rollback(), Vec::<String>::new());
        assert_eq!(fs::read_to_string(&target).expect("restored"), "old");
        let names: Vec<_> = fs::read_dir(dir.path())
            .expect("list")
            .map(|entry| entry.expect("entry").file_name())
            .collect();
        assert_eq!(names, [target.file_name().expect("name")]);
    }

    #[test]
    fn a_backup_without_hard_links_claims_a_fresh_name_first() {
        let dir = tempfile::tempdir().expect("nolink dir");
        let target = dir.path().join("harness");
        fs::write(&target, "old").expect("harness");
        let planted = dir
            .path()
            .join(format!(".bluffproof-tx-{}-1", std::process::id()));
        let mut tx = WriteTransaction::default();
        let (staged, hardlinked) = tx
            .backup_original_with(
                &target,
                |_, _| {
                    if !exists_or_symlink(&planted) {
                        fs::write(&planted, "foreign")?;
                    }
                    Err(std::io::Error::new(ErrorKind::Unsupported, "no hard links"))
                },
                rename_no_replace,
            )
            .expect("backup");
        assert!(!hardlinked);
        assert_ne!(staged, planted);
        assert_eq!(fs::read_to_string(&planted).expect("foreign"), "foreign");
        assert_eq!(fs::read_to_string(&staged).expect("backup"), "old");
        assert!(!target.exists());
    }

    #[cfg(unix)]
    #[test]
    fn owned_temp_dirs_never_reuse_an_existing_path() {
        let first = create_owned_temp_dir("owned-test").expect("first");
        let second = create_owned_temp_dir("owned-test").expect("second");
        assert_ne!(first, second);
        fs::remove_dir(first).expect("rm first");
        fs::remove_dir(second).expect("rm second");
    }

    #[test]
    fn a_staged_backup_left_behind_fails_the_commit() {
        let dir = tempfile::tempdir().expect("commit dir");
        let target = dir.path().join("target");
        let staged = dir.path().join("staged");
        fs::write(&target, "new").expect("target");
        fs::create_dir(&staged).expect("staged dir cannot be removed as a file");
        let mut tx = WriteTransaction::default();
        tx.ops.push(RollbackOp::StagedReplace {
            target: target.clone(),
            staged: staged.clone(),
        });
        let err = tx.commit().expect_err("retained backup is an error");
        assert!(err.contains(&staged.display().to_string()), "{err}");
        assert_eq!(fs::read_to_string(target).expect("kept"), "new");
    }

    #[cfg(unix)]
    #[test]
    fn in_place_fallback_refuses_a_hard_linked_file() {
        let dir = tempfile::tempdir().expect("link dir");
        let file = dir.path().join("harness");
        let snapshot = dir.path().join("snapshot");
        fs::write(&file, "old").expect("harness");
        fs::hard_link(&file, &snapshot).expect("link");
        let meta = fs::metadata(&file).expect("meta");
        let mut tx = WriteTransaction::default();
        let err = tx
            .write_in_place_fallback(&file, "new", &meta)
            .expect_err("hard link refused");
        assert!(err.contains("hard links"), "{err}");
        assert_eq!(fs::read_to_string(snapshot).expect("snapshot"), "old");
    }

    #[test]
    fn a_write_probe_that_cannot_be_removed_is_reported_with_its_path() {
        let dir = tempfile::tempdir().expect("probe dir");
        let err = probe_writable(dir.path(), |_| Err(std::io::Error::other("busy")))
            .expect_err("a retained probe is an error");
        let probe = dir
            .path()
            .join(format!(".bluffproof-write-probe-{}-0", std::process::id()));
        assert!(err.contains(&probe.display().to_string()), "{err}");
        assert!(probe.is_file());
        probe_writable(dir.path(), |probe| fs::remove_file(probe)).expect("removable probe");
    }

    const HEADER: &str =
        "import Lean.Data.Json\nimport Specs.Alpha\nimport Specs.Beta\nopen Lean\n";
    const MAIN: &str = r#"def processPayload (j : Json) : Except String Json := do
  let specJson ← getObjField "envelope" "spec" j
  let slug ← specJson.getStr?
  let inputJson ← getObjField "envelope" "input" j
  dispatchSpec slug inputJson

private def processLine (line : String) : String :=
  let outcome : Except String Json := do
    let j ← Json.parse line
    processPayload j
  match outcome with
  | Except.ok out => out.compress
  | Except.error msg => (Json.mkObj [("error", toJson msg)]).compress

private partial def loop (stdin stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    pure ()
  else
    let trimmed := line.trimAscii.toString
    stdout.putStrLn (processLine trimmed)
    stdout.flush
    loop stdin stdout

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  loop stdin stdout
"#;

    fn dispatcher(name: &str, arms: &str) -> String {
        format!(
            "private def {name} (slug : String) (inputJson : Json) : Except String Json :=\n  match slug with\n{arms}  | other => Except.error s!\"unknown '{{other}}'\"\n\n"
        )
    }

    fn project(entries: &[(&str, &str)]) -> tempfile::TempDir {
        let dir = tempfile::tempdir().expect("route project");
        let specs = dir.path().join("formal/Specs");
        fs::create_dir_all(&specs).expect("create formal/Specs");
        for name in ["Alpha", "Beta"] {
            fs::write(
                specs.join(format!("{name}.lean")),
                format!("namespace Specs.{name}\ndef evalWireJson (j : Lean.Json) : Except String Lean.Json := .ok j\nend Specs.{name}\n"),
            )
            .expect("write spec");
        }
        for (path, source) in entries {
            fs::write(dir.path().join(path), source).expect("write entry");
        }
        dir
    }

    fn route(map: &MainRouteMap, slug: &str) -> Option<String> {
        map.routes.get(slug).cloned().flatten()
    }

    #[test]
    fn routes_come_from_the_dispatcher_main_reaches() {
        let legacy = dispatcher(
            "dispatchLegacy",
            "  | \"alpha\" => Specs.Beta.evalWireJson inputJson\n",
        );
        let current = dispatcher(
            "dispatchCurrent",
            "  | \"alpha\" => Specs.Alpha.evalWireJson inputJson\n",
        );
        let source = format!(
            "{HEADER}{legacy}{current}{}",
            MAIN.replace("dispatchSpec", "dispatchCurrent")
        );
        let dir = project(&[("formal/Main.lean", &source)]);
        let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
        assert_eq!(route(&map, "alpha").as_deref(), Some("Alpha"));

        let both = format!(
            "{HEADER}{legacy}{current}{}",
            MAIN.replace(
                "dispatchSpec slug inputJson",
                "let _ := dispatchLegacy slug inputJson\n  dispatchCurrent slug inputJson"
            )
        );
        fs::write(dir.path().join("formal/Main.lean"), both).expect("rewrite Main");
        let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
        assert!(map.routes.is_empty(), "{:?}", map.routes);
        assert!(
            map.unproven
                .as_deref()
                .is_some_and(|why| why.contains("several")),
            "{:?}",
            map.unproven
        );
    }

    #[test]
    fn a_transformed_request_slug_credits_no_route() {
        let arms = "  | \"Alpha\" => Specs.Alpha.evalWireJson inputJson\n  | \"alpha\" => Specs.Beta.evalWireJson inputJson\n";
        for call in [
            "dispatchSpec slug.toLower inputJson",
            "dispatchSpec (slug.drop 3) inputJson",
            "let s := slug.toLower\n  dispatchSpec s inputJson",
        ] {
            let source = format!(
                "{HEADER}{}{}",
                dispatcher("dispatchSpec", arms),
                MAIN.replace("dispatchSpec slug inputJson", call)
            );
            let dir = project(&[("formal/Main.lean", &source)]);
            let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
            assert!(map.routes.is_empty(), "{call}: {:?}", map.routes);
            assert!(map.unproven.is_some(), "{call}");
        }
        let transformed =
            dispatcher("dispatchSpec", arms).replace("match slug with", "match slug.toLower with");
        let dir = project(&[("formal/Main.lean", &format!("{HEADER}{transformed}{MAIN}"))]);
        let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
        assert!(map.unproven.is_some(), "{:?}", map.routes);
    }

    #[test]
    fn helpers_behind_an_open_or_a_local_binding_are_not_credited() {
        let helper = "namespace Old\ndef runModel (j : Json) : Except String Json := Specs.Alpha.evalWireJson j\nend Old\n\n";
        let opened = format!(
            "{HEADER}open Specs.Beta\n{helper}{}{MAIN}",
            dispatcher("dispatchSpec", "  | \"alpha\" => runModel inputJson\n")
        );
        let dir = project(&[("formal/Main.lean", &opened)]);
        let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
        assert_not_a_route(&map);

        let alpha = "def helper (j : Json) := Specs.Alpha.evalWireJson j\n\n";
        let shadowed = format!(
            "{HEADER}{alpha}{}{MAIN}",
            dispatcher(
                "dispatchSpec",
                "  | \"custom\" =>\n    let helper := Specs.Beta.evalWireJson\n    helper inputJson\n"
            )
        );
        fs::write(dir.path().join("formal/Main.lean"), shadowed).expect("rewrite Main");
        let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
        assert_not_a_route(&map);
    }

    #[test]
    fn escaped_route_literals_decode_like_lean() {
        assert_eq!(
            parse_route_literal("\"\\x72ate-limit\"").as_deref(),
            Some("rate-limit")
        );
        assert_eq!(
            parse_route_literal("\"r\\u0061te\"").as_deref(),
            Some("rate")
        );
        assert_eq!(parse_route_literal("\"rate\\q\""), None);
        assert_eq!(parse_route_literal("\"rate\\x7\""), None);
    }

    #[test]
    fn custom_helper_arms_are_not_credited() {
        let helper = "namespace Adapters\ndef alphaImpl (j : Json) : Except String Json := Specs.Alpha.evalWireJson j\nend Adapters\n\n";
        let arms = "  | \"01-alpha\" => Adapters.alphaImpl inputJson\n  | \"alpha\" => Specs.Beta.evalWireJson inputJson\n";
        let source = format!("{HEADER}{helper}{}{MAIN}", dispatcher("dispatchSpec", arms));
        let dir = project(&[("formal/Main.lean", &source)]);
        let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
        assert_not_a_route(&map);
    }

    fn assert_not_a_route(map: &MainRouteMap) {
        assert!(map.routes.is_empty(), "{:?}", map.routes);
        assert_eq!(
            map.unproven.as_deref(),
            Some(
                "dispatchSpec has a branch that is not a route to a spec evaluator or the unknown-route error, so parity cannot prove that each reply comes from the evaluator in formal/Main.lean"
            )
        );
    }

    #[test]
    fn every_branch_of_the_route_match_must_reach_an_evaluator_or_the_unknown_route_error() {
        let alpha = "  | \"alpha\" => Specs.Alpha.evalWireJson inputJson\n";
        let with_branches = |arms: &str, fallback: &str| {
            let table = dispatcher("dispatchSpec", arms).replace(
                "  | other => Except.error s!\"unknown '{other}'\"",
                fallback,
            );
            format!("{HEADER}{table}{MAIN}")
        };
        let generated = "  | other => Except.error s!\"unknown spec '{other}'\"";
        let dir = project(&[]);
        let main = dir.path().join("formal/Main.lean");
        for fallback in [
            generated,
            "  | _ => Except.error \"unknown\"",
            "  | other =>\n    Except.error s!\"no route {other} here\"",
        ] {
            fs::write(&main, with_branches(alpha, fallback)).expect("write Main");
            let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
            assert_eq!(map.unproven, None, "{fallback}");
            assert_eq!(route(&map, "alpha").as_deref(), Some("Alpha"), "{fallback}");
        }
        let next_header = with_branches(alpha, generated).replace(
            "\ndef processPayload",
            "\n@[inline]\nprivate def processPayload",
        );
        fs::write(&main, next_header).expect("write Main");
        let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
        assert_eq!(
            route(&map, "alpha").as_deref(),
            Some("Alpha"),
            "{:?}",
            map.unproven
        );
        let constant = "  | \"alpha\" => .ok (Json.mkObj [(\"result\", 5)])\n";
        for (arms, fallback) in [
            (&format!("{constant}{alpha}")[..], generated),
            (&format!("{alpha}  | \"x\" => .ok Json.null\n"), generated),
            (alpha, "  | _ => .ok (Json.mkObj [(\"result\", 5)])"),
            (alpha, "  | _ => Except.ok Json.null"),
            (
                alpha,
                "  | other => if other == \"beta\" then .ok Json.null else Except.error \"unknown\"",
            ),
            (
                alpha,
                "  | other => Except.error s!\"{other}\" <|> .ok Json.null",
            ),
            (
                alpha,
                "  | other => Except.error s!\"{(Json.null).compress}\"",
            ),
            (
                alpha,
                "  | other => Except.error \"x\"\n  where helper := 5",
            ),
            (alpha, "  | _ => Except.error \"x\"\n<|> .ok Json.null"),
        ] {
            fs::write(&main, with_branches(arms, fallback)).expect("write Main");
            let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
            assert_not_a_route(&map);
        }
        for arms in [
            format!("  | \"alpha\" | \"x\" => Specs.Beta.evalWireJson inputJson\n{alpha}"),
            format!("{alpha}  | \"\\x61lpha\" => Specs.Beta.evalWireJson inputJson\n"),
        ] {
            fs::write(&main, with_branches(&arms, generated)).expect("write Main");
            let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
            assert!(map.routes.is_empty(), "{arms}: {:?}", map.routes);
            assert_eq!(
                map.unproven.as_deref(),
                Some(
                    "dispatchSpec matches \"alpha\" in more than one branch, so parity cannot prove which branch replies in formal/Main.lean"
                ),
                "{arms}"
            );
        }
    }

    #[test]
    fn only_the_generated_envelope_binding_and_input_binder_are_credited() {
        let arms = "  | \"alpha\" => Specs.Alpha.evalWireJson inputJson\n";
        let generated = format!("{HEADER}{}{MAIN}", dispatcher("dispatchSpec", arms));
        let dir = project(&[("formal/Main.lean", &generated)]);
        let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
        assert_eq!(route(&map, "alpha").as_deref(), Some("Alpha"));
        let other_field = MAIN.replace("\"envelope\" \"spec\" j", "\"envelope\" \"kind\" j");
        let other_input = dispatcher(
            "dispatchSpec",
            "  | \"alpha\" => Specs.Alpha.evalWireJson slug.toJson\n",
        );
        let local_spec = "namespace Specs.Alpha\ndef evalWireJson (j : Json) : Except String Json := .ok j\nend Specs.Alpha\n\n";
        for source in [
            format!("{HEADER}{}{other_field}", dispatcher("dispatchSpec", arms)),
            format!(
                "{HEADER}{local_spec}{}{MAIN}",
                dispatcher("dispatchSpec", arms)
            ),
            format!("{HEADER}{other_input}{MAIN}"),
            format!(
                "{HEADER}namespace Inner\n{}end Inner\n{}",
                dispatcher("dispatchSpec", arms),
                MAIN.replace("dispatchSpec", "Inner.dispatchSpec")
            ),
        ] {
            fs::write(dir.path().join("formal/Main.lean"), &source).expect("rewrite Main");
            let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
            assert_eq!(route(&map, "alpha"), None, "{source}");
        }
    }

    #[test]
    fn only_the_envelope_bindings_passed_unchanged_are_credited() {
        let arms = "  | \"alpha\" => Specs.Alpha.evalWireJson inputJson\n";
        let with_call = |call: &str| {
            format!(
                "{HEADER}{}{}",
                dispatcher("dispatchSpec", arms),
                MAIN.replace("dispatchSpec slug inputJson", call)
            )
        };
        let dir = project(&[]);
        for call in [
            "dispatchSpec slug inputJson",
            "dispatchSpec (slug) (inputJson)",
            "dispatchSpec ((slug)) inputJson",
            "(dispatchSpec slug inputJson)",
            "dispatchSpec slug\n    inputJson",
        ] {
            fs::write(dir.path().join("formal/Main.lean"), with_call(call)).expect("write Main");
            let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
            assert_eq!(
                route(&map, "alpha").as_deref(),
                Some("Alpha"),
                "{call}: {:?}",
                map.unproven
            );
        }
        let spec = "`spec` string";
        let input = "`input` value";
        for (call, blamed) in [
            ("dispatchSpec (slug).flipped inputJson", spec),
            ("dispatchSpec (slug) |>.flipped inputJson", spec),
            ("dispatchSpec (slug)[0] inputJson", spec),
            ("dispatchSpec inputJson slug", spec),
            ("dispatchSpec slug (inputJson).flipped", input),
            ("dispatchSpec slug inputJson |>.map id", input),
            ("dispatchSpec slug inputJson >>= pure", input),
            ("(dispatchSpec slug inputJson).map id", input),
            ("dispatchSpec slug Json.null", input),
            ("dispatchSpec slug (Json.num 0)", input),
            ("dispatchSpec slug j", input),
            (
                "let other ← getObjField \"envelope\" \"kind\" j\n  dispatchSpec slug other",
                input,
            ),
            (
                "let inputJson := Json.null\n  dispatchSpec slug inputJson",
                input,
            ),
        ] {
            fs::write(dir.path().join("formal/Main.lean"), with_call(call)).expect("write Main");
            let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
            assert_eq!(route(&map, "alpha"), None, "{call}: {:?}", map.routes);
            let why = map.unproven.unwrap_or_default();
            assert!(why.contains(blamed), "{call}: {why}");
        }
    }

    #[test]
    fn only_the_spec_module_that_owns_an_evaluator_answers_for_it() {
        let arms = "  | \"alpha\" => Specs.Alpha.evalWireJson inputJson\n";
        let source = |header: &str| format!("{header}{}{MAIN}", dispatcher("dispatchSpec", arms));
        let dir = project(&[]);
        let specs = dir.path().join("formal/Specs");
        let alpha_in_beta = "namespace Specs.Alpha\ndef evalWireJson (j : Lean.Json) : Except String Lean.Json := .ok j\nend Specs.Alpha\n";
        fs::write(specs.join("Beta.lean"), alpha_in_beta).expect("write Beta");
        let beta_only = "import Lean.Data.Json\nimport Specs.Beta\nopen Lean\n";
        fs::write(dir.path().join("formal/Main.lean"), source(beta_only)).expect("write Main");
        let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
        assert_eq!(route(&map, "alpha"), None, "{:?}", map.routes);
        assert!(map.unproven.is_some(), "{:?}", map.routes);

        fs::write(
            specs.join("Alpha.lean"),
            "namespace Specs.Alpha\nprivate def evalWireJson (j : Lean.Json) : Except String Lean.Json := .ok j\nend Specs.Alpha\n",
        )
        .expect("write private Alpha");
        fs::write(dir.path().join("formal/Main.lean"), source(HEADER)).expect("write Main");
        let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
        assert_eq!(route(&map, "alpha"), None, "{:?}", map.routes);
    }

    #[test]
    fn routes_are_credited_only_when_main_prints_the_compressed_dispatcher_result() {
        let source = |main: &str| {
            format!(
                "{HEADER}{}{main}",
                dispatcher(
                    "dispatchSpec",
                    "  | \"alpha\" => Specs.Alpha.evalWireJson inputJson\n"
                )
            )
        };
        let dir = project(&[("formal/Main.lean", &source(MAIN))]);
        let read = |main: &str| {
            fs::write(dir.path().join("formal/Main.lean"), source(main)).expect("write Main");
            main_route_stems(dir.path(), Path::new("formal/Main.lean"))
        };
        for credited in [
            MAIN.to_owned(),
            MAIN.replace("Except.ok out", ".ok out")
                .replace("Except.error msg", ".error msg"),
        ] {
            let map = read(&credited);
            assert_eq!(
                route(&map, "alpha").as_deref(),
                Some("Alpha"),
                "{:?}",
                map.unproven
            );
        }
        let no_reply = "processLine does not reply with the compressed result of processPayload, so parity cannot prove";
        let no_print = "loop does not print the result of processLine to standard output, so parity cannot prove";
        for (from, to, why) in [
            (
                "  | Except.ok out => out.compress",
                "  | Except.ok _ => Json.null.compress",
                no_reply,
            ),
            (
                "  | Except.ok out => out.compress",
                "  | Except.ok out => (Json.arr #[out]).compress",
                no_reply,
            ),
            (
                "    processPayload j\n",
                "    if line.isEmpty then return Json.null\n    processPayload j\n",
                no_reply,
            ),
            (
                "    let j ← Json.parse line\n",
                "    let processPayload := fun (_ : Json) => (pure Json.null : Except String Json)\n    let j ← Json.parse line\n",
                no_reply,
            ),
            (
                "    processPayload j\n",
                "    pure Json.null <*\n    processPayload j\n",
                no_reply,
            ),
            (
                "    processPayload j\n",
                "    if line.isEmpty then pure Json.null else\n    processPayload j\n",
                no_reply,
            ),
            (
                "private def processLine",
                "namespace Shadow\ndef processPayload (_ : Json) : Except String Json := .ok Json.null\nend Shadow\n\nopen Shadow in\nprivate def processLine",
                no_reply,
            ),
            (
                "    processPayload j\n  match outcome with\n  | Except.ok out => out.compress\n  | Except.error msg => (Json.mkObj [(\"error\", toJson msg)]).compress\n",
                "    Json.parse line\n  match outcome >>= processPayload with\n  | Except.ok out => out.compress\n  | Except.error msg => (Json.mkObj [(\"error\", toJson msg)]).compress\n",
                no_reply,
            ),
            (
                "  let stdin ← IO.getStdin\n",
                "  let _ := processPayload Json.null\n  let stdin ← IO.getStdin\n",
                "main does not reply with the compressed result of processPayload",
            ),
            (
                "    stdout.putStrLn (processLine trimmed)\n",
                "    let _ := processLine trimmed\n    stdout.putStrLn \"{}\"\n",
                no_print,
            ),
            (
                "  let stdout ← IO.getStdout\n",
                "  let stdout ← IO.getStderr\n",
                no_print,
            ),
            (
                "    loop stdin stdout\n\ndef",
                "    loop stdin stdin\n\ndef",
                no_print,
            ),
        ] {
            assert!(MAIN.contains(from), "{from}");
            let map = read(&MAIN.replacen(from, to, 1));
            assert!(map.routes.is_empty(), "{to}: {:?}", map.routes);
            let reason = map.unproven.unwrap_or_default();
            assert!(reason.contains(why), "{to}: {reason}");
        }
    }

    const PLAIN_PRINT: &str = "    let trimmed := line.trimAscii.toString\n    stdout.putStrLn (processLine trimmed)\n    stdout.flush\n";
    const GUARDED_PRINT: &str = "    let trimmed := line.trimAscii.toString\n    if trimmed.isEmpty then\n      stdout.putStrLn (Json.mkObj [(\"error\", toJson \"empty request line\")]).compress\n      stdout.flush\n    else\n      stdout.putStrLn (processLine trimmed)\n      stdout.flush\n";

    fn alpha_entry(main: &str) -> String {
        format!(
            "{HEADER}{}{main}",
            dispatcher(
                "dispatchSpec",
                "  | \"alpha\" => Specs.Alpha.evalWireJson inputJson\n"
            )
        )
    }

    fn alpha_routes(dir: &tempfile::TempDir, main: &str) -> MainRouteMap {
        fs::write(dir.path().join("formal/Main.lean"), alpha_entry(main)).expect("write Main");
        main_route_stems(dir.path(), Path::new("formal/Main.lean"))
    }

    #[test]
    fn routes_stay_credited_for_the_generated_read_loop() {
        let dir = project(&[("formal/Main.lean", &alpha_entry(MAIN))]);
        assert!(MAIN.contains(PLAIN_PRINT));
        let split = MAIN.find("private partial def loop").expect("loop");
        let (head, tail) = MAIN.split_at(split);
        let renamed = format!(
            "{head}{}",
            tail.replacen(PLAIN_PRINT, GUARDED_PRINT, 1)
                .replace("stdin", "input")
                .replace("stdout", "output")
                .replace("line", "raw")
                .replace("empty request raw", "empty request line")
                .replace("trimmed", "request")
                .replace("loop", "serve")
        );
        let mut wide = head.to_owned();
        for line in tail.lines() {
            let indent = line.len() - line.trim_start().len();
            writeln!(wide, "{}{}", " ".repeat(indent * 2), line.trim_start()).expect("indent");
        }
        for credited in [
            MAIN.to_owned(),
            MAIN.replacen(PLAIN_PRINT, GUARDED_PRINT, 1),
            renamed,
            MAIN.replace("private partial def loop", "partial def loop"),
            MAIN.replace("  loop stdin stdout\n", "  loop stdin stdout -- serve\n"),
            wide,
        ] {
            let map = alpha_routes(&dir, &credited);
            assert_eq!(
                route(&map, "alpha").as_deref(),
                Some("Alpha"),
                "{credited}\n{:?}",
                map.unproven
            );
        }
    }

    #[test]
    fn routes_are_credited_only_when_every_request_line_reaches_the_print() {
        let dir = project(&[("formal/Main.lean", &alpha_entry(MAIN))]);
        let guarded = MAIN.replacen(PLAIN_PRINT, GUARDED_PRINT, 1);
        let unreached = "loop does not print the result of processLine for every request line, so parity cannot prove that each reply is the evaluator's result unchanged";
        let print = "    stdout.putStrLn (processLine trimmed)\n";
        // A print that shares its line with a branch was already rejected by the statement check.
        assert_unproven(
            &dir,
            MAIN,
            print,
            "    if false then stdout.putStrLn (processLine trimmed) else stdout.putStrLn \"{}\"\n",
            "loop does not print the result of processLine to standard output, so parity cannot prove",
        );
        for (base, from, to, why) in [
            (
                MAIN,
                print,
                "    if false then\n      stdout.putStrLn (processLine trimmed)\n    else\n      stdout.putStrLn \"{}\"\n",
                unreached,
            ),
            (
                MAIN,
                print,
                "    match trimmed with\n    | \"\" => stdout.putStrLn \"{}\"\n    | _ =>\n      stdout.putStrLn (processLine trimmed)\n",
                unreached,
            ),
            (
                MAIN,
                print,
                "    when false do\n      stdout.putStrLn (processLine trimmed)\n    stdout.putStrLn \"{}\"\n",
                unreached,
            ),
            (
                MAIN,
                print,
                "    unless true do\n      stdout.putStrLn (processLine trimmed)\n    stdout.putStrLn \"{}\"\n",
                unreached,
            ),
            (
                MAIN,
                print,
                "    stdout.putStrLn \"{}\"\n    if true then return\n    stdout.putStrLn (processLine trimmed)\n",
                unreached,
            ),
            (
                MAIN,
                print,
                "    for _ in [0:1] do\n      continue\n      stdout.putStrLn (processLine trimmed)\n    stdout.putStrLn \"{}\"\n",
                unreached,
            ),
            (
                MAIN,
                "    stdout.putStrLn (processLine trimmed)\n    stdout.flush\n    loop stdin stdout\n",
                "    stdout.putStrLn \"{}\"\n    loop stdin stdout\n    stdout.putStrLn (processLine trimmed)\n",
                unreached,
            ),
            (
                MAIN,
                "  if line.isEmpty then\n",
                "  if line.isEmpty || true then\n",
                unreached,
            ),
            (
                MAIN,
                "    pure ()\n",
                "    pure ()\n  else if true then\n    stdout.putStrLn \"{}\"\n    loop stdin stdout\n",
                unreached,
            ),
            (
                MAIN,
                "    let trimmed := line.trimAscii.toString\n",
                "    let trimmed := \"{}\"\n",
                unreached,
            ),
            (
                MAIN,
                "    loop stdin stdout\n\ndef",
                "    loop stdin stdout\n    stdout.putStrLn \"{}\"\n\ndef",
                unreached,
            ),
            (
                guarded.as_str(),
                "    if trimmed.isEmpty then\n",
                "    if trimmed.length < 4096 then\n",
                unreached,
            ),
            (
                guarded.as_str(),
                "toJson \"empty request line\"",
                "toJson \"busy\"",
                unreached,
            ),
        ] {
            assert_unproven(&dir, base, from, to, why);
        }
    }

    #[test]
    fn routes_are_credited_only_when_main_runs_the_read_loop_alone() {
        let dir = project(&[("formal/Main.lean", &alpha_entry(MAIN))]);
        let bypassed = "main does not hand every request line to loop, so parity cannot prove that each reply is the evaluator's result unchanged";
        let call = "  let stdout ← IO.getStdout\n  loop stdin stdout\n";
        for (base, from, to, why) in [
            (
                MAIN,
                call,
                "  let stdout ← IO.getStdout\n  if false then\n    loop stdin stdout\n  else\n    stdout.putStrLn \"{}\"\n",
                bypassed,
            ),
            (
                MAIN,
                call,
                "  let stdout ← IO.getStdout\n  stdout.putStrLn \"{}\"\n  loop stdin stdout\n",
                bypassed,
            ),
            (
                MAIN,
                "def main : IO Unit := do\n  let stdin ← IO.getStdin\n  let stdout ← IO.getStdout\n  loop stdin stdout\n",
                "def serve (stdin stdout : IO.FS.Stream) : IO Unit := do\n  if false then loop stdin stdout\n\ndef main : IO Unit := do\n  let stdin ← IO.getStdin\n  let stdout ← IO.getStdout\n  serve stdin stdout\n",
                "does not hand every request line to loop",
            ),
        ] {
            assert_unproven(&dir, base, from, to, why);
        }
    }

    fn assert_unproven(dir: &tempfile::TempDir, base: &str, from: &str, to: &str, why: &str) {
        assert!(base.contains(from), "{from}");
        let map = alpha_routes(dir, &base.replacen(from, to, 1));
        assert!(map.routes.is_empty(), "{to}: {:?}", map.routes);
        let reason = map.unproven.unwrap_or_default();
        assert!(reason.contains(why), "{to}: {reason}");
    }

    /// Runs `read` on its own thread and aborts the test binary when it outlives `limit`: a
    /// scanner that stops advancing allocates tokens without bound, so a plain failed test would
    /// leave it running.
    fn finishes_within<T: Send + 'static>(
        limit: std::time::Duration,
        read: impl FnOnce() -> T + Send + 'static,
    ) -> T {
        let (sender, receiver) = std::sync::mpsc::channel();
        std::thread::spawn(move || sender.send(read()));
        receiver.recv_timeout(limit).unwrap_or_else(|_| {
            eprintln!("route scanning did not finish within {limit:?}");
            std::process::abort()
        })
    }

    fn alpha_routes_in_time(dir: &tempfile::TempDir, entry: String) -> MainRouteMap {
        fs::write(dir.path().join("formal/Main.lean"), entry).expect("write Main");
        let root = dir.path().to_path_buf();
        finishes_within(std::time::Duration::from_secs(20), move || {
            main_route_stems(&root, Path::new("formal/Main.lean"))
        })
    }

    #[test]
    fn an_unclosed_guillemet_in_a_loop_string_is_rejected_by_name() {
        let dir = project(&[("formal/Main.lean", &alpha_entry(MAIN))]);
        let loop_string = MAIN.replacen(PLAIN_PRINT, GUARDED_PRINT, 1).replacen(
            "\"empty request line\"",
            "\"empty «request line\"",
            1,
        );
        let map = alpha_routes_in_time(&dir, alpha_entry(&loop_string));
        assert!(map.routes.is_empty(), "{:?}", map.routes);
        let reason = map.unproven.unwrap_or_default();
        assert!(
            reason.contains("loop does not print the result of processLine for every request line"),
            "{reason}"
        );
    }

    #[test]
    fn an_unclosed_guillemet_in_a_process_line_string_keeps_the_route() {
        let dir = project(&[("formal/Main.lean", &alpha_entry(MAIN))]);
        let reply = MAIN.replacen(
            "[(\"error\", toJson msg)]",
            "[(\"error «\", toJson msg)]",
            1,
        );
        let map = alpha_routes_in_time(&dir, alpha_entry(&reply));
        assert_eq!(
            route(&map, "alpha").as_deref(),
            Some("Alpha"),
            "{:?}",
            map.unproven
        );
    }

    #[test]
    fn an_unclosed_guillemet_in_a_dispatcher_string_keeps_the_route() {
        let dir = project(&[("formal/Main.lean", &alpha_entry(MAIN))]);
        let alpha = "  | \"alpha\" => Specs.Alpha.evalWireJson inputJson\n";
        for fallback in [
            "  | other => Except.error s!\"unknown «spec '{other}'\"\n\n",
            "  | _ => Except.error \"unknown «spec \\\"x\\\"\"\n\n",
        ] {
            let entry = format!(
                "{HEADER}private def dispatchSpec (slug : String) (inputJson : Json) : Except String Json :=\n  match slug with\n{alpha}{fallback}{MAIN}"
            );
            let map = alpha_routes_in_time(&dir, entry);
            assert_eq!(
                route(&map, "alpha").as_deref(),
                Some("Alpha"),
                "{fallback}: {:?}",
                map.unproven
            );
        }
    }

    #[test]
    fn an_unclosed_guillemet_in_a_route_pattern_or_arm_string_finishes() {
        let dir = project(&[("formal/Main.lean", &alpha_entry(MAIN))]);
        for arms in [
            "  | \"al«pha\" => Specs.Alpha.evalWireJson inputJson\n",
            "  | \"alpha\" => Specs.Alpha.evalWireJson (if \"«\" == \"\" then inputJson else inputJson)\n",
            "  | \"alpha\" => Specs.Alpha.evalWireJson inputJson\n  | \"beta\" => Except.error \"«\"\n",
        ] {
            let entry = format!("{HEADER}{}{MAIN}", dispatcher("dispatchSpec", arms));
            let map = alpha_routes_in_time(&dir, entry);
            assert!(
                map.unproven.is_some() == map.routes.is_empty(),
                "{arms}: {:?} {:?}",
                map.routes,
                map.unproven
            );
        }
    }

    #[test]
    fn string_literals_are_single_tokens_and_every_scan_step_advances() {
        let code = "f \"a\\\"«b\" s!\"n{g \"«\" 1}m{x}\" r#\"«\"# '\"' '«' «unclosed y";
        let tokens = finishes_within(std::time::Duration::from_secs(20), move || {
            code_subtokens(code, 0)
                .into_iter()
                .map(|tok| match tok.kind {
                    CodeTokKind::Word(text) | CodeTokKind::Op(text) => text.to_owned(),
                    CodeTokKind::Open => String::from("("),
                    CodeTokKind::Close => String::from(")"),
                    _ => String::from("?"),
                })
                .collect::<Vec<_>>()
        });
        assert_eq!(
            tokens,
            [
                "f",
                "\"a\\\"«b\"",
                "s!",
                "\"n",
                "(",
                "g",
                "\"«\"",
                "1",
                ")",
                "m",
                "(",
                "x",
                ")",
                "\"",
                "r#\"«\"#",
                "'\"'",
                "'«'",
                "«",
                "unclosed",
                "y",
            ]
        );
    }

    #[test]
    fn a_runtime_initializer_leaves_every_route_unproven() {
        let dir = project(&[("formal/Main.lean", &alpha_entry(MAIN))]);
        let at = "private partial def loop";
        for (before, kw) in [
            (
                "initialize do (← IO.getStdout).putStrLn \"{}\"\n\n",
                "initialize",
            ),
            (
                "builtin_initialize do (← IO.getStdout).putStrLn \"{}\"\n\n",
                "builtin_initialize",
            ),
            (
                "@[init] def canned : IO Unit := (← IO.getStdout).putStrLn \"{}\"\n\n",
                "@[init]",
            ),
            (
                "@[builtin_init canned] def cannedRef : IO Unit := pure ()\n\n",
                "@[builtin_init]",
            ),
        ] {
            let entry = MAIN.replacen(at, &format!("{before}{at}"), 1);
            let map = alpha_routes(&dir, &entry);
            assert!(map.routes.is_empty(), "{before}: {:?}", map.routes);
            assert_eq!(
                map.unproven.as_deref(),
                Some(
                    format!("formal/Main.lean declares `{kw}`, which runs before `main` and can print replies ahead of the evaluator's, so parity cannot prove that each reply is the evaluator's result unchanged").as_str()
                ),
                "{before}"
            );
        }
        fs::write(
            dir.path().join("formal/Specs/Alpha.lean"),
            "namespace Specs.Alpha\ninitialize do (← IO.getStdout).putStrLn \"{}\"\ndef evalWireJson (j : Lean.Json) : Except String Lean.Json := .ok j\nend Specs.Alpha\n",
        )
        .expect("write Alpha");
        let map = alpha_routes(&dir, MAIN);
        assert!(map.routes.is_empty(), "{:?}", map.routes);
        assert_eq!(
            map.unproven.as_deref(),
            Some(
                "formal/Specs/Alpha.lean declares `initialize`, which runs before `main` and can print replies ahead of the evaluator's, so parity cannot prove that each reply is the evaluator's result unchanged"
            ),
        );
    }

    #[test]
    fn an_initializer_ends_the_declaration_before_it() {
        let decls = top_level_decls(
            "def a : Nat := 1\ninitialize helper\ndef b : Nat := 2\nbuiltin_initialize other\n",
        );
        let regions: Vec<(&str, usize)> = decls
            .iter()
            .map(|decl| (decl.qualified.as_str(), decl.region.end))
            .collect();
        assert_eq!(regions, [("a", 17), ("b", 52)]);
        assert!(
            decls
                .iter()
                .all(|decl| !decl.callees.iter().any(|c| c == "helper" || c == "other"))
        );
    }

    #[test]
    fn a_read_loop_or_main_that_differs_outside_its_body_is_a_shape_mismatch() {
        let dir = project(&[("formal/Main.lean", &alpha_entry(MAIN))]);
        let loop_shape = "loop is not the read loop `bluffproof compile` generates, so parity cannot prove that each reply is the evaluator's result unchanged in formal/Main.lean";
        let main_shape = "main is not the entry point `bluffproof compile` generates, so parity cannot prove that each reply is the evaluator's result unchanged in formal/Main.lean";
        let header = "private partial def loop (stdin stdout : IO.FS.Stream) : IO Unit := do\n";
        let guarded = MAIN.replacen(PLAIN_PRINT, GUARDED_PRINT, 1);
        for (base, from, to, why) in [
            (
                MAIN,
                header,
                "private partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do\n",
                loop_shape,
            ),
            (
                guarded.as_str(),
                header,
                "private partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do\n",
                loop_shape,
            ),
            (
                MAIN,
                "    loop stdin stdout\n\ndef main",
                "    loop stdin stdout\nwhere\n  unused : Nat := 0\n\ndef main",
                loop_shape,
            ),
            (
                MAIN,
                "\ndef main",
                "\nset_option maxRecDepth 1000 in\ndef main",
                loop_shape,
            ),
            (
                MAIN,
                "def main : IO Unit := do\n",
                "def main : IO Unit :=\n do\n",
                main_shape,
            ),
        ] {
            assert!(base.contains(from), "{from}");
            let map = alpha_routes(&dir, &base.replacen(from, to, 1));
            assert!(map.routes.is_empty(), "{to}: {:?}", map.routes);
            assert_eq!(map.unproven.as_deref(), Some(why), "{to}");
        }
        let map = alpha_routes(&dir, &format!("{MAIN}where\n  unused : Nat := 0\n"));
        assert_eq!(map.unproven.as_deref(), Some(main_shape));
    }

    #[test]
    fn shipped_oracle_entries_credit_every_route() {
        let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        for root in [
            repo.clone(),
            repo.join("examples/bdd-rate-limit"),
            repo.join("examples/python-cidr-acl"),
            repo.join("examples/rust-semver"),
            repo.join("examples/typescript-lru-cache"),
        ] {
            let map = main_route_stems(&root, Path::new("formal/Main.lean"));
            assert_eq!(map.unproven, None, "{}", root.display());
            assert!(!map.routes.is_empty(), "{}", root.display());
            assert!(
                map.routes.values().all(Option::is_some),
                "{}: {:?}",
                root.display(),
                map.routes
            );
        }
    }

    #[test]
    fn shipped_oracle_entries_have_the_generated_read_loop() {
        let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let mut entries = vec![(
            "template".to_owned(),
            crate::verify::render_main_lean_template("| \"alpha\" => x", "Alpha"),
        )];
        for path in [
            "formal/Main.lean",
            "examples/bdd-rate-limit/formal/Main.lean",
            "examples/python-cidr-acl/formal/Main.lean",
            "examples/rust-semver/formal/Main.lean",
            "examples/typescript-lru-cache/formal/Main.lean",
        ] {
            let source = fs::read_to_string(repo.join(path)).expect("oracle entry");
            entries.push((path.to_owned(), source));
        }
        for (label, source) in entries {
            let code = strip_comments_keep_idents(&source).expect("strip comments");
            let loop_at = code.find("def loop").expect("loop");
            let main_at = code.find("def main").expect("main");
            let names = match_layout(
                &code[loop_at..main_at],
                GENERATED_LOOP,
                BTreeMap::from([("REPLY", "processLine")]),
            )
            .unwrap_or_else(|| panic!("{label}: loop"));
            assert_eq!(names.get("LOOP"), Some(&"loop"), "{label}");
            match_layout(
                &code[main_at..],
                GENERATED_MAIN,
                BTreeMap::from([("LOOP", "loop")]),
            )
            .unwrap_or_else(|| panic!("{label}: main"));
        }
    }

    #[test]
    fn routes_are_read_from_the_given_oracle_entry() {
        let to = |spec: &str| {
            format!(
                "{HEADER}{}{MAIN}",
                dispatcher(
                    "dispatchSpec",
                    &format!("  | \"alpha\" => Specs.{spec}.evalWireJson inputJson\n")
                )
            )
        };
        let dir = project(&[
            ("formal/Main.lean", &to("Beta")),
            ("formal/OracleEntry.lean", &to("Alpha")),
        ]);
        let map = main_route_stems(dir.path(), Path::new("formal/OracleEntry.lean"));
        assert_eq!(map.entry, "formal/OracleEntry.lean");
        assert_eq!(route(&map, "alpha").as_deref(), Some("Alpha"));
    }

    #[test]
    fn outer_input_binder_stays_live_through_let_initializers_and_if_let_else() {
        for rhs in [
            "let inputJson := if True then inputJson else Json.null; Specs.Custom.evalWireJson inputJson",
            "if let some inputJson := some Json.null then Specs.Custom.evalWireJson inputJson else Specs.Custom.evalWireJson inputJson",
        ] {
            assert!(arm_uses_outer_input_json(rhs, 0), "{rhs}");
        }
        for rhs in [
            "let inputJson := Json.null; Specs.Custom.evalWireJson inputJson",
            "if let some inputJson := some Json.null then Specs.Custom.evalWireJson inputJson else Specs.Custom.evalWireJson Json.null",
            "(λ | some inputJson => Specs.Custom.evalWireJson inputJson | none => Specs.Custom.evalWireJson Json.null) none",
        ] {
            assert!(!arm_uses_outer_input_json(rhs, 0), "{rhs}");
        }
    }
}
