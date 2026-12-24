//! `bluffproof prove`: says which rules hold, tries to prove the ones without a proof, and looks
//! for an input on which a rule is false.
//!
//! It helps with the work before `verify` and decides nothing. It writes no stamp, and `verify`
//! treats a proof it wrote like any other. When nothing seems to be left, it runs the proof stages
//! of `verify` themselves, which keep a pass in the proof cache as they always do. It runs the project's Lean code, so
//! it makes the same checks of the toolchain and the sources first as `verify`.

mod program;
mod progress;
mod report;
mod write;

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use serde_json::{Map, Value};

use super::lean_tools::run_open_lake_build;
use super::native::Programs;
use super::{
    LeanCheck, LeanTools, TempDirGuard, build_output, lean_environment, missing_project,
    preflight_specs_dir, prepare_build, read_toolchain, resolve_oracle_target, source_check,
    specs_source_dir, suite_process, toolchain,
};
use crate::diagnostics::{Code, Failure, Stage};
use crate::gherkin::FeatureSpec;
use crate::gherkin::compiler::{
    CheckedFeatures, GeneratedBlocks, classic_spec_stems, has_placeholder_model, unproved_features,
};
use crate::gherkin::inputs::{Samples, samples};
use crate::lake_policy::{self, LakePackage};
use crate::lean_audit::{
    collect_lean_files, discover_specs, format_spec_module_name, nothing_discovered,
    public_theorems, scan_forbidden_tokens_with_main, strip_lean_comments,
    strip_lean_comments_and_literals, trivial_theorems,
};
use crate::project_fs::ProjectRoot;
use crate::proof_cache::CacheOptions;
use crate::report::VerifyReport;
use program::{Found, Record};
use progress::Progress;
use report::Outcome;
use write::is_new;

/// `prove` neither reads nor writes what `verify` keeps for later runs.
pub(super) const NO_CACHE: CacheOptions = CacheOptions {
    disabled: true,
    trusted: None,
};

#[derive(Debug, Default)]
pub(crate) struct ProveOptions {
    pub(crate) spec_filter: Option<String>,
    pub(crate) config_path: Option<PathBuf>,
    /// Report only, and write nothing.
    pub(crate) check: bool,
    pub(crate) json: bool,
}

/// One spec to look at.
#[derive(Debug, Default)]
struct Target {
    module: String,
    path: PathBuf,
    /// The path from the project root.
    file: String,
    source: String,
    feature: Option<FeatureSpec>,
    blocks: Option<GeneratedBlocks>,
    /// The title of the rule that a theorem states.
    titles: BTreeMap<String, String>,
    /// The public theorems with their lines.
    theorems: Vec<(String, usize)>,
    /// What `verify` asks for besides the proofs.
    missing: Vec<String>,
    /// The theorems whose conclusion says nothing.
    unstated: Vec<String>,
    /// Whether the model is the one `compile` wrote.
    unmodeled: bool,
    samples: Samples,
}

impl Target {
    /// Whether the model runs commands, as that of a `@stateful` feature does.
    fn is_machine(&self) -> bool {
        (self.feature.as_ref()).is_some_and(|feature| feature.machine.is_some())
    }
}

/// The project after every check that has to pass before its code runs.
struct Project {
    packages: Vec<LakePackage>,
    lakefile: toml::Table,
    path_env: OsString,
    elan_home: Option<PathBuf>,
    tools: LeanTools,
    /// Every Lean file with the text that was checked.
    sources: BTreeMap<PathBuf, String>,
    checked: CheckedFeatures,
    specs_root: PathBuf,
}

pub(crate) fn run_prove(repo_root: &Path, opts: &ProveOptions) -> i32 {
    let progress = Progress::new(!opts.json);
    if !opts.json && !progress.is_shown() {
        eprintln!("Reading the specs and building what they import...");
    }
    let ended = prove(repo_root, opts, &progress).map(|done| {
        let mut outcome = Outcome::new(&done);
        if outcome.looks_proved() {
            // Only `verify` knows everything that it asks for.
            progress.step("Running the proof stages of `verify`");
            let (code, report) = super::check_proofs(repo_root, opts.config_path.as_deref());
            outcome.judge(code, report);
        }
        outcome
    });
    drop(progress);
    match ended {
        Ok(outcome) => outcome.show(opts.json),
        Err(failure) => report::fail(repo_root, &failure, opts.json),
    }
}

/// What a run found out.
struct Done {
    targets: Vec<Target>,
    found: Vec<Found>,
    /// The names of the found proofs that Lean accepts in the whole file, by module.
    kept: BTreeMap<String, BTreeSet<String>>,
    written: Vec<String>,
}

fn prove(root: &Path, opts: &ProveOptions, progress: &Progress) -> Result<Done, Failure> {
    let internal = Failure::at::<String>(Stage::LakeBuild, Code::Internal);
    if let Some(failure) = missing_project(root) {
        return Err(failure);
    }
    suite_process::handle_termination().map_err(&internal)?;
    // `verify` writes its stamp there, and refuses a link in the way.
    (ProjectRoot::new(root).existing_parent(&root.join("formal/.lake/build")))
        .map_err(|err| internal(format!("cannot build in formal: {err}")))?;
    progress.step("Checking the Lean sources");
    let mut project = check_project(root, opts)?;
    let checked = std::mem::replace(&mut project.checked, no_features());
    let mut targets = targets(root, &project, checked, opts.spec_filter.as_deref())?;
    name_missing(root, &project, &mut targets, opts.spec_filter.as_deref());
    let mut found = build_imports(root, &project, &targets, progress)?;
    unchanged(&project).map_err(&internal)?;

    let options = lake_policy::lean_options(&project.lakefile);
    let ready: Vec<usize> = (0..targets.len())
        .filter(|&at| found[at].records.is_empty())
        .collect();
    let mut live = report::Live::new(&targets, opts.json, progress);
    if !ready.is_empty() {
        progress.step("Starting Lean");
        let selected: Vec<&Target> = ready.iter().map(|&at| &targets[at]).collect();
        let mut show = |record: &Record| live.show(record);
        let results = program::run(
            (&project.tools, &project.packages),
            &options,
            &selected,
            &mut show,
        )
        .map_err(&internal)?;
        for (at, result) in ready.into_iter().zip(results) {
            found[at] = result;
        }
    }
    let (kept, files) = keep(&project.tools, &options, (&targets, &found), progress);
    let written = if opts.check {
        Vec::new()
    } else {
        write::write(root, files).map_err(&internal)?
    };
    Ok(Done {
        targets,
        found,
        kept,
        written,
    })
}

/// Makes the checks with which `verify` finds the specs, and gives each target what it lacks.
fn name_missing(root: &Path, project: &Project, targets: &mut [Target], filter: Option<&str>) {
    for target in targets
        .iter_mut()
        .filter(|target| target.theorems.is_empty())
    {
        target.missing.push(format!(
            "{} has no public theorem. It needs at least one about its model.",
            target.file
        ));
    }
    let Err(gaps) = discover_specs(&root.join("formal"), &project.specs_root, filter) else {
        return;
    };
    let inside = format!("{}/", root.display());
    for gap in gaps.lines() {
        let gap = gap.replace(&inside, "");
        let own = targets.iter().position(|target| {
            let stem = target.file.trim_end_matches(".lean");
            [format!("{stem}.lean:"), format!("{stem}Check.lean:")]
                .iter()
                .any(|start| gap.starts_with(start))
        });
        // Something else that stops `verify` stands with the first spec.
        targets[own.unwrap_or(0)].missing.push(gap);
    }
}

fn no_features() -> CheckedFeatures {
    CheckedFeatures {
        features: Vec::new(),
        all_slugs: Vec::new(),
        all_modules: BTreeSet::new(),
        blocks: BTreeMap::new(),
        openspec: None,
    }
}

/// The names of the found proofs that Lean accepts in the whole file, by module, and the files
/// that hold them.
#[expect(clippy::type_complexity, reason = "both parts are used at once")]
fn keep<'t>(
    tools: &LeanTools,
    options: &Map<String, Value>,
    (targets, found): (&'t [Target], &[Found]),
    progress: &Progress,
) -> (
    BTreeMap<String, BTreeSet<String>>,
    Vec<(&'t Target, String)>,
) {
    let mut kept = BTreeMap::new();
    let mut files = Vec::new();
    for (target, found) in targets.iter().zip(found) {
        let theorems: Vec<_> = (found.records.iter())
            .filter_map(|record| match record {
                Record::Theorem(theorem) if is_new(theorem) => Some(&**theorem),
                _ => None,
            })
            .collect();
        if theorems.is_empty() {
            continue;
        }
        progress.step(format!("{}: checking the whole file", target.module));
        let warn = |text: &str| eprintln!("warning: {text}");
        match write::confirmed(tools, options, target, &theorems, &warn) {
            Ok((text, names)) if !names.is_empty() => {
                kept.insert(target.module.clone(), names.into_iter().collect());
                files.push((target, text));
            }
            Ok(_) => {}
            Err(err) => warn(&format!(
                "the proofs found for {} are not kept: {err}",
                target.file
            )),
        }
    }
    (kept, files)
}

/// Checks the toolchain, the Lake settings, the features and the text of every Lean file, in the
/// order of `verify`.
fn check_project(root: &Path, opts: &ProveOptions) -> Result<Project, Failure> {
    let mut environment = VerifyReport {
        toolchain: read_toolchain(root),
        ..VerifyReport::default()
    };
    let no_toolchain = Failure::at::<String>(Stage::Toolchain, Code::Toolchain);
    let (_, elan_home, path_env) = lean_environment(root, false, &mut environment)
        .map_err(|_| no_toolchain(environment.failure_excerpt.take().unwrap_or_default()))?;
    let setting = Failure::at::<String>(Stage::LakeBuild, Code::Build);
    let lakefile = lake_policy::load(root).map_err(&setting)?;
    let packages = lake_policy::packages(root).map_err(&setting)?;
    let formal_dir = root.join("formal");
    let specs_root = specs_source_dir(&formal_dir, &lakefile).map_err(&setting)?;
    let checked = unproved_features(
        root,
        &preflight_specs_dir(&formal_dir, Some(&lakefile)),
        opts.spec_filter.as_deref(),
        opts.config_path.as_deref(),
    )?;
    let entry = resolve_oracle_target(&formal_dir, &lakefile).map_or_else(
        |_| formal_dir.join("Main.lean"),
        |oracle| root.join(oracle.entry),
    );
    let forbidden = Failure::at::<String>(Stage::ForbiddenScan, Code::Forbidden);
    let check = LeanCheck {
        repo_root: root,
        packages: &packages,
        specs: &[],
        blocks: &checked.blocks,
        features: &checked.features,
        feature_modules: &checked.all_modules,
        entry: None,
        entry_path: &entry,
        lakefile: &lakefile,
        filtered: false,
        programs: Arc::new(Programs::new(&NO_CACHE, false, root)),
    };
    let tools = LeanTools::resolve(&check, &packages, &path_env, elan_home.as_deref())
        .map_err(&no_toolchain)?;
    // `prepare_build` asks again. Here the refusal gets the stage and the code that it has in `verify`.
    toolchain::refuse_tracked_builds(&packages, &lakefile).map_err(Failure::at::<String>(
        Stage::ForbiddenScan,
        Code::TrackedBuild,
    ))?;
    let sources = check_sources(&check, (&path_env, elan_home.as_deref())).map_err(&forbidden)?;
    Ok(Project {
        packages,
        lakefile,
        path_env,
        elan_home,
        tools,
        sources,
        checked,
        specs_root,
    })
}

/// Runs the scans of `verify` over a copy of the Lean files in which every `sorry` is another
/// proof, because a missing proof is what this command is for. Returns the text of each file.
fn check_sources(
    check: &LeanCheck<'_>,
    (path_env, elan_home): (&OsString, Option<&Path>),
) -> Result<BTreeMap<PathBuf, String>, String> {
    let copy = TempDirGuard::new("bluffproof-sources")?;
    let mut sources = BTreeMap::new();
    let mut packages = Vec::new();
    let mut entry_path = PathBuf::new();
    for (at, package) in check.packages.iter().enumerate() {
        let dir = copy.path().join(at.to_string());
        for path in collect_lean_files(&package.dir)? {
            let source = fs::read_to_string(&path)
                .map_err(|err| format!("failed to read {}: {err}", path.display()))?;
            let to = dir.join(path.strip_prefix(&package.dir).unwrap_or(&path));
            let copied =
                without_sorry(&source).map_err(|err| format!("{}: {err}", path.display()))?;
            super::create_dir_all_for(&to)?;
            fs::write(&to, copied)
                .map_err(|err| format!("failed writing {}: {err}", to.display()))?;
            if at == 0 && same_file(&path, check.entry_path) {
                entry_path = to;
            }
            sources.insert(path, source);
        }
        packages.push(LakePackage {
            dir,
            ..package.clone()
        });
    }
    let copied = LeanCheck {
        packages: &packages,
        entry_path: &entry_path,
        programs: Arc::clone(&check.programs),
        ..*check
    };
    scan(&copied, path_env, elan_home).map_err(|err| {
        (packages.iter().zip(check.packages)).fold(err, |err, (copied, package)| {
            err.replace(
                &copied.dir.display().to_string(),
                &package.dir.display().to_string(),
            )
        })
    })?;
    Ok(sources)
}

fn scan(
    check: &LeanCheck<'_>,
    path_env: &OsString,
    elan_home: Option<&Path>,
) -> Result<(), String> {
    for (at, package) in check.packages.iter().enumerate() {
        // A dependency has no oracle entry, so no file gets its `partial` exemption.
        let main = if at == 0 {
            check.entry_path
        } else {
            Path::new("")
        };
        scan_forbidden_tokens_with_main(&package.dir, main)?;
    }
    source_check::run(check, path_env, elan_home).map(|_| ())
}

fn same_file(one: &Path, other: &Path) -> bool {
    one == other || matches!((one.canonicalize(), other.canonicalize()), (Ok(a), Ok(b)) if a == b)
}

/// `source` with `rfl` for each `sorry` in its code. Every other byte keeps its place.
fn without_sorry(source: &str) -> Result<String, String> {
    let code = strip_lean_comments_and_literals(source)?;
    let in_name = |ch: char| ch.is_alphanumeric() || "_'.!?«»".contains(ch);
    let mut text = source.to_owned();
    for (at, word) in code.match_indices("sorry") {
        let end = at + word.len();
        if !code[..at].ends_with(in_name) && !code[end..].starts_with(in_name) {
            text.replace_range(at..end, "rfl  ");
        }
    }
    Ok(text)
}

/// Fails when a Lean file is not the one that was checked, because the build and the program read
/// what stands on the disk.
fn unchanged(project: &Project) -> Result<(), String> {
    let mut now = BTreeSet::new();
    for package in &project.packages {
        now.extend(collect_lean_files(&package.dir)?);
    }
    let same = now.iter().eq(project.sources.keys())
        && (project.sources.iter())
            .all(|(path, source)| fs::read_to_string(path).is_ok_and(|now| now == *source));
    if same {
        Ok(())
    } else {
        Err("a Lean file changed while `prove` ran. Run it again.".into())
    }
}

/// The selected specs: compiled features and hand-written ones.
fn targets(
    root: &Path,
    project: &Project,
    checked: CheckedFeatures,
    filter: Option<&str>,
) -> Result<Vec<Target>, Failure> {
    let failed = Failure::at::<String>(Stage::SpecDiscovery, Code::Feature);
    let needle = filter.map(str::to_lowercase);
    let mut found = Vec::new();
    for feature in checked.features {
        let module = format!("Specs.{}", feature.module);
        let path = root.join(format!("formal/Specs/{}.lean", feature.module));
        let blocks = checked.blocks.get(&module).cloned();
        found.push(target(root, project, (module, path), Some(feature), blocks).map_err(&failed)?);
    }
    for stem in classic_spec_stems(&project.specs_root, &checked.all_modules) {
        let module = format_spec_module_name(&stem);
        let selected =
            (needle.as_ref()).is_none_or(|needle| module.to_lowercase().contains(needle));
        if selected {
            let path = project.specs_root.join(format!("{stem}.lean"));
            found.push(target(root, project, (module, path), None, None).map_err(&failed)?);
        }
    }
    if found.is_empty() {
        let names = classic_spec_stems(&project.specs_root, &BTreeSet::new());
        let message = if names.is_empty() {
            "there is no spec to prove. Run `bluffproof init <slug> --bdd` to start one.".into()
        } else {
            nothing_discovered(filter, &names)
        };
        return Err(Failure::at::<String>(Stage::Config, Code::Config)(message));
    }
    Ok(found)
}

fn target(
    root: &Path,
    project: &Project,
    (module, path): (String, PathBuf),
    feature: Option<FeatureSpec>,
    blocks: Option<GeneratedBlocks>,
) -> Result<Target, String> {
    let source = (project.sources.iter())
        .find(|(checked, _)| same_file(checked, &path))
        .map(|(_, source)| source.clone())
        .ok_or_else(|| format!("{} is not a Lean file of the project", path.display()))?;
    let titles = (feature.iter().flat_map(|feature| &feature.rules))
        .zip(blocks.iter().flat_map(GeneratedBlocks::rules))
        .map(|(title, theorem)| (theorem.clone(), title.clone()))
        .collect();
    let code = strip_lean_comments(&source)?;
    // The generated blocks repeat the scenarios, whose values are inputs already.
    let own: Vec<&str> = (code.lines().enumerate())
        .filter(|(at, _)| !blocks.iter().any(|blocks| blocks.contains(at + 1)))
        .map(|(_, line)| line)
        .collect();
    let unmodeled = feature.is_some() && has_placeholder_model(&source);
    Ok(Target {
        file: path
            .strip_prefix(root)
            .unwrap_or(&path)
            .display()
            .to_string(),
        theorems: public_theorems(&source)?,
        missing: Vec::new(),
        unstated: trivial_theorems(&source).unwrap_or_default(),
        samples: samples(root, feature.as_ref(), &own.join("\n"))?,
        module,
        path,
        source,
        feature,
        blocks,
        titles,
        unmodeled,
    })
}

/// Builds what the specs import, and not the specs, which may hold a `sorry`. A spec whose
/// imports do not build gets a record that says so.
fn build_imports(
    root: &Path,
    project: &Project,
    targets: &[Target],
    progress: &Progress,
) -> Result<Vec<Found>, Failure> {
    let formal_dir = root.join("formal");
    let failed = Failure::at::<String>(Stage::LakeBuild, Code::Build);
    build_output::refuse_links(&project.packages).map_err(&failed)?;
    let lake = (project.packages.as_slice(), &project.lakefile);
    prepare_build(&formal_dir, lake, None, Some(&project.tools)).map_err(&failed)?;
    let build = |modules: &[&Target]| {
        let directories = (project.packages.iter()).map(|package| package.lib_dir.clone());
        progress.build("Building what the specs import", directories.collect());
        let wanted: Vec<String> = (modules.iter())
            .map(|target| format!("+{}:deps", target.module))
            .collect();
        run_open_lake_build(
            &formal_dir,
            &project.path_env,
            project.elan_home.as_deref(),
            &wanted,
        )
    };
    let mut found: Vec<Found> = targets.iter().map(|_| Found::default()).collect();
    if build(&targets.iter().collect::<Vec<_>>()).is_err() {
        for (target, found) in targets.iter().zip(&mut found) {
            if let Err(err) = build(&[target]) {
                found.records.push(Record::Broken(program::Message {
                    module: target.module.clone(),
                    line: 1,
                    text: format!("a module it imports does not build: {err}"),
                }));
            }
        }
    }
    project.tools.check_module_roots().map_err(&failed)?;
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_a_sorry_that_is_code_is_taken_out_of_the_copy() {
        let source = "theorem a : p := by sorry -- sorry\ndef s := \"sorry\"\ndef x := «sorry»\ndef y := m.sorry + sorryAx\ntheorem b : q := (sorry)\n";
        let copy = without_sorry(source).expect("copy");
        assert_eq!(copy.len(), source.len());
        assert_eq!(
            copy,
            "theorem a : p := by rfl   -- sorry\ndef s := \"sorry\"\ndef x := «sorry»\ndef y := m.sorry + sorryAx\ntheorem b : q := (rfl  )\n"
        );
    }
}
