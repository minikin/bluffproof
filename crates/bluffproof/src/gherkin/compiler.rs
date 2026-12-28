mod codegen;
mod discovery;
mod markers;
mod plan;
mod routes;
mod tx;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use super::outcome::Outcome;
use super::{FeatureSpec, placeholder};
use crate::agents;
use crate::diagnostics::{Code, CommandReport, Failure, Stage};
use crate::lean_audit::{bdd_theorem_rules, require_bdd_rule_coverage};
use crate::verify::InitLanguage;

#[cfg(test)]
pub(crate) use codegen::CONTRACT_WORDS;
pub(super) use codegen::{
    Place, describe_fields, describe_type, lean_string, render_declarations, render_examples,
    render_object, render_structure, render_types, validate_object,
};
#[cfg(test)]
pub(super) use codegen::{render_stub, type_name};
pub(crate) use discovery::{
    CheckedFeatures, SpecsDirState, classic_spec_stems, feature_index,
    has_matching_feature_for_lean, init_bdd, specs_dir_state, support_module_stems,
    unproved_features, verify_features,
};
pub(crate) use markers::{GeneratedBlocks, has_generated_markers, protected_blocks};
pub(super) use markers::{Marker, block_offsets, generated_markers, model_and_blocks, out_of_sync};
pub(crate) use plan::has_placeholder_model;
pub(super) use plan::spec_path;
pub(crate) use routes::{MainRouteMap, oracle_route_stems};
pub(crate) use tx::{apply_installation, exists_or_symlink, read_optional, replace_files};

#[cfg(all(test, target_os = "linux"))]
use tx::copy_xattrs;
#[cfg(all(test, unix))]
use tx::create_owned_temp_dir;
#[cfg(test)]
use {
    crate::project_fs::ProjectRoot,
    codegen::render_wire,
    routes::{
        CodeTokKind, GENERATED_LOOP, GENERATED_MAIN, arm_uses_outer_input_json, code_subtokens,
        main_route_stems, match_layout, parse_route_literal, strip_comments_keep_idents,
        top_level_decls,
    },
    std::fmt::Write as _,
    std::fs,
    std::io::ErrorKind,
    tx::{
        FileBackup, RollbackOp, WriteTransaction, acl_verdict, create_staged_file,
        fill_replacement, no_replace_rename_error, planned_write_size, probe_writable,
        rename_no_replace, rollback_single_op, stage_replacement,
    },
};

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

pub(super) struct PlannedCompile {
    pub(super) files: Vec<(PathBuf, String)>,
    pub(super) removals: Vec<PathBuf>,
    pub(super) installation: Option<agents::Installation>,
    /// Retired harness a renumbered destination takes its mode, attributes and ACL from.
    metadata_from: BTreeMap<PathBuf, PathBuf>,
}

/// The error of a stage of `compile`.
pub(super) fn failed(code: Code) -> impl Fn(String) -> Failure {
    Failure::at(Stage::Compile, code)
}

/// The features to compile, and those that only take up a name.
struct Loaded {
    features: Vec<FeatureSpec>,
    siblings: Vec<discovery::SiblingIdentity>,
    notes: Vec<String>,
}

impl Loaded {
    fn all(root: &Path) -> Result<Self, Failure> {
        let (mut features, project) = discovery::load_features(root, None)
            .map_err(|err| discovery::load_failure(root, None, Stage::Compile)(err))?;
        let notes = project.coverage.notes();
        let compiled = project.capabilities.into_iter();
        features.extend(compiled.map(|capability| capability.feature));
        Ok(Self {
            features,
            siblings: Vec::new(),
            notes,
        })
    }

    fn selected(root: &Path, paths: &[PathBuf]) -> Result<Self, String> {
        for path in paths {
            discovery::ensure_regular_feature(path)?;
            discovery::reject_openspec_path(path)?;
        }
        Ok(Self {
            features: paths
                .iter()
                .map(|path| discovery::read_feature(path))
                .collect::<Result<_, _>>()?,
            siblings: discovery::load_siblings(root, paths)?,
            notes: Vec::new(),
        })
    }

    fn identities(&self) -> impl Iterator<Item = discovery::FeatureIdentity<'_>> {
        let siblings = self
            .siblings
            .iter()
            .map(discovery::SiblingIdentity::identity);
        self.features
            .iter()
            .map(FeatureSpec::identity)
            .chain(siblings)
    }
}

fn compile(root: &Path, opts: &CompileOptions) -> Result<Outcome, Failure> {
    let loaded = if opts.features.is_empty() {
        Loaded::all(root)?
    } else {
        Loaded::selected(root, &opts.features).map_err(failed(Code::Feature))?
    };
    let languages =
        super::harness::compile_languages(root, opts.language).map_err(failed(Code::Config))?;
    discovery::validate_feature_set(root, loaded.identities(), &languages)
        .map_err(failed(Code::Feature))?;

    let modules: BTreeSet<String> = loaded
        .identities()
        .map(|identity| identity.module.to_ascii_lowercase())
        .collect();
    let slugs: BTreeSet<&str> = loaded.identities().map(|identity| identity.slug).collect();
    discovery::check_orphan_marker_files(root, &modules, &loaded.features)
        .map_err(|err| failed(Code::OutOfSync)(discovery::orphan_hint(root, err)))?;
    for note in &loaded.notes {
        eprintln!("note: {note}");
    }
    if opts.check {
        return check_compiled(root, &loaded.features, &modules, &slugs, opts.language);
    }

    if loaded.features.is_empty() {
        return compile_without_features(root, &slugs, opts);
    }
    write_compiled(root, &loaded, &languages, opts)
}

/// Removes what features that are gone left behind.
fn compile_without_features(
    root: &Path,
    slugs: &BTreeSet<&str>,
    opts: &CompileOptions,
) -> Result<Outcome, Failure> {
    let planned = plan::plan_empty_compile(root, slugs, opts).map_err(failed(Code::OutOfSync))?;
    // Without formal/ there is nothing to clean up, and agent files would be all it wrote.
    if !root.join("formal").is_dir() {
        return Ok(Outcome::no_feature());
    }
    let outcome = Outcome::planned(&planned, std::iter::empty());
    tx::apply_planned_compile(root, &planned).map_err(failed(Code::Internal))?;
    Ok(outcome)
}

/// Writes what the features compile to.
fn write_compiled(
    root: &Path,
    loaded: &Loaded,
    languages: &[InitLanguage],
    opts: &CompileOptions,
) -> Result<Outcome, Failure> {
    let Loaded {
        features,
        siblings,
        notes,
    } = loaded;
    let planned = plan::plan_compile_outputs(root, features, siblings, languages, opts)
        .map_err(failed(Code::OutOfSync))?;
    let mut outcome = Outcome::planned(&planned, std::iter::empty());
    outcome.notes = placeholder::kept_models(root, features).map_err(failed(Code::Internal))?;
    outcome.openspec_notes.clone_from(notes);
    tx::apply_planned_compile(root, &planned).map_err(failed(Code::Internal))?;
    outcome
        .finish(root, features)
        .map_err(failed(Code::Internal))?;
    Ok(outcome)
}

/// `compile --check`: whether the files on disk are what `compile` would write.
fn check_compiled(
    root: &Path,
    features: &[FeatureSpec],
    modules: &BTreeSet<String>,
    slugs: &BTreeSet<&str>,
    language: Option<InitLanguage>,
) -> Result<Outcome, Failure> {
    routes::check_entrypoint_imports(root, &root.join("formal/Specs"), modules)
        .map_err(failed(Code::OutOfSync))?;
    let sources = features
        .iter()
        .map(|feature| routes::check_generated(root, feature, None, language))
        .collect::<Result<Vec<_>, _>>()
        .map_err(failed(Code::OutOfSync))?;
    routes::check_entrypoints(root, features, modules).map_err(failed(Code::OutOfSync))?;
    for (feature, source) in features.iter().zip(sources) {
        bdd_theorem_rules(&source, &feature.module, &feature.rules)
            .and_then(|matched| require_bdd_rule_coverage(&feature.rules, &matched))
            .map_err(|error| format!("{}: {error}", spec_path(root, feature).display()))
            .map_err(failed(Code::RuleMissing))?;
    }
    super::harness::check_no_orphan_harnesses(root, slugs).map_err(failed(Code::OutOfSync))?;
    let stale = placeholder::stale_edits(root, features).map_err(failed(Code::Internal))?;
    if stale.is_empty() {
        Ok(Outcome::default())
    } else {
        Err(failed(Code::StaleEdit)(stale.join("\n")))
    }
}

#[cfg(test)]
mod tests;
