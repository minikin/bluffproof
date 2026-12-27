//! Keeps the results of Lean programs that depend only on some compiled modules, so that a change
//! of one spec does not check the others again.
//!
//! Three results are kept. The kernel replays the declarations of one module on top of those it
//! imports, so its answer depends on that module, on everything the module imports, and on Lean.
//! The search for constants reads the modules it is given and what they import. The strength score
//! of a spec depends on the built modules, the oracle, the Lean sources and the inputs the suites
//! compared. The source check, the Axiom Audit and the meaning check compare modules with each
//! other, so they always run over the whole project.
//!
//! A result is found by the hash of all it depends on. The hashes are taken from the files that
//! are in the build directory now, so a result says as much as running the program again.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use super::{LeanTools, lake_name};
use crate::digest::{Algorithm, Digest};
use crate::lake_policy::LakePackage;
use crate::lean_audit::{AuditedModule, collect_lean_files};
use crate::proof_cache::{Build, BuiltFile, Store, checks_id};
use crate::strength::{SpecStrength, StrengthStatus, Undecided};

/// What the kernel check of one module depends on, as a hash, for each module this is known for.
pub(super) struct KernelResults<'a> {
    store: &'a Store,
    build: &'a Build,
    names: BTreeMap<&'a str, String>,
    passed: BTreeSet<&'a str>,
}

impl<'a> KernelResults<'a> {
    pub(super) fn find(
        store: &'a Store,
        build: &'a Build,
        modules: &'a [AuditedModule],
        tools: &LeanTools,
    ) -> Result<Self, String> {
        let shared = shared_inputs(tools)?;
        let names: BTreeMap<_, _> = modules
            .iter()
            .filter_map(|module| {
                let files = files_below(module, modules, &build.modules)?;
                // Whether `leanchecker` replays the imports too.
                let how = tools.has_submodules(&module.name).to_string();
                let name = named(&["kernel", &shared, &module.name, &how], &files);
                Some((module.name.as_str(), name))
            })
            .collect();
        let known = |name: &&String| store.program(name).is_some();
        let passed = (names.iter())
            .filter(|(_, name)| known(name))
            .map(|(module, _)| *module)
            .collect();
        Ok(Self {
            store,
            build,
            names,
            passed,
        })
    }

    /// The modules that passed before with the same files.
    pub(super) fn passed(&self) -> &BTreeSet<&'a str> {
        &self.passed
    }

    /// Records that `checked` passed too, if their files are still those that were hashed.
    pub(super) fn keep(&self, checked: &[&str]) -> Result<(), String> {
        self.build.unchanged()?;
        let names = checked.iter().filter_map(|module| self.names.get(module));
        self.store
            .keep_results(names.map(|name| (name.as_str(), &[][..])))
    }
}

/// The output of a program that reads `modules`, or a new one from `run`, which is kept.
pub(super) fn constants(
    store: &Store,
    packages: &[LakePackage],
    tools: &LeanTools,
    modules: &[String],
    run: impl FnOnce() -> Result<String, String>,
) -> Result<String, String> {
    let found = Build::read(packages, None).and_then(|build| {
        let mut parts = vec!["constants".to_owned(), shared_inputs(tools)?];
        parts.extend(modules.iter().cloned());
        let files: Vec<&BuiltFile> = build.modules.iter().collect();
        Ok((named(&parts, &files), build))
    });
    let Ok((name, build)) = found else {
        return run();
    };
    if let Some(text) = store
        .program(&name)
        .and_then(|kept| String::from_utf8(kept).ok())
    {
        return Ok(text);
    }
    let output = run()?;
    if build.unchanged().is_ok() {
        // Without it the next run reads the modules again.
        let _ = store.keep_results([(name.as_str(), output.as_bytes())].into_iter());
    }
    Ok(output)
}

/// The build of bluffproof, which holds the programs and says how they are run, and the
/// installation of Lean.
fn shared_inputs(tools: &LeanTools) -> Result<String, String> {
    Ok(named(&[checks_id()?, tools.installation()?], &[]))
}

/// The compiled files of `module` and of all modules it imports, or `None` when one of them cannot
/// be told for sure.
fn files_below<'a>(
    module: &AuditedModule,
    modules: &[AuditedModule],
    built: &'a [BuiltFile],
) -> Option<Vec<&'a BuiltFile>> {
    let known: BTreeMap<&str, &AuditedModule> = modules
        .iter()
        .map(|module| (module.name.as_str(), module))
        .collect();
    let mut seen = BTreeSet::new();
    let mut pending = vec![module.name.as_str()];
    let mut files = Vec::new();
    while let Some(name) = pending.pop() {
        if !seen.insert(name) {
            continue;
        }
        let module = known.get(name)?;
        pending.extend(module.imports.iter().map(String::as_str));
        let path = module_path(name)?;
        let own = built.iter().filter(|file| {
            (file.path.strip_prefix(&path)).is_some_and(|rest| rest.starts_with('.'))
        });
        let before = files.len();
        files.extend(own);
        let compiled = format!("{path}.olean");
        let found = files[before..].iter().filter(|file| file.path == compiled);
        if found.count() != 1 {
            return None;
        }
    }
    files.sort();
    files.dedup();
    Some(files)
}

/// The path of the files of a module, without an ending, or `None` when the name holds a path. Such
/// a name stands for files that Lean takes for another module, so nothing kept may count for it. The
/// Axiom Audit refuses it before.
fn module_path(name: &str) -> Option<String> {
    let parts = lake_name(name)?;
    let is_name = |part: &String| {
        let refused = |char: char| char.is_control() || "/\\:«»".contains(char);
        !matches!(part.as_str(), "." | "..") && !part.contains(refused)
    };
    parts.iter().all(is_name).then(|| parts.join("/"))
}

fn named(parts: &[impl AsRef<str>], files: &[&BuiltFile]) -> String {
    let mut digest = Digest::new(Algorithm::Sha256);
    let mut feed = |value: &str| {
        digest.update(&(value.len() as u64).to_be_bytes());
        digest.update(value.as_bytes());
    };
    feed("bluffproof result 1");
    feed(&parts.len().to_string());
    for part in parts {
        feed(part.as_ref());
    }
    for file in files {
        feed(&file.package.to_string());
        feed(&file.path);
        feed(&file.hash);
    }
    digest.hex()
}

/// Kept strength scores of specs, keyed by the built modules, the oracle, the Lean sources and
/// every input the suites compared.
pub(super) struct StrengthResults {
    store: Store,
    build: Build,
    sources: Vec<(String, String)>,
    base: String,
}

impl StrengthResults {
    pub(super) fn open(
        store: Store,
        packages: &[LakePackage],
        oracle: &Path,
        (root, sources_dir): (&Path, Option<&Path>),
        tools: &LeanTools,
    ) -> Option<Self> {
        let build = Build::read(packages, Some(oracle)).ok()?;
        let sources = read_sources(root, sources_dir).ok()?;
        let oracle = serde_json::to_string(&build.oracle).ok()?;
        let shared = shared_inputs(tools).ok()?;
        let base = strength_base(&shared, sources_dir.is_some(), &sources, &oracle);
        Some(Self {
            store,
            build,
            sources,
            base,
        })
    }

    pub(super) fn get(&self, job_key: &str) -> Option<SpecStrength> {
        let bytes = self.store.program(&self.name(job_key))?;
        serde_json::from_slice::<SpecStrength>(&bytes)
            .ok()?
            .counted()
            .ok()
    }

    pub(super) fn keep(
        &self,
        root: &Path,
        sources_dir: Option<&Path>,
        entries: &[(String, &SpecStrength)],
    ) {
        if entries.is_empty() || self.build.unchanged().is_err() {
            return;
        }
        if read_sources(root, sources_dir).ok().as_ref() != Some(&self.sources) {
            return;
        }
        let encoded: Vec<(String, Vec<u8>)> = entries
            .iter()
            .filter(|(_, spec)| is_cacheable_strength(spec))
            .filter_map(|(job_key, spec)| {
                Some((self.name(job_key), serde_json::to_vec(spec).ok()?))
            })
            .collect();
        if !encoded.is_empty() {
            let items = encoded
                .iter()
                .map(|(name, bytes)| (name.as_str(), bytes.as_slice()));
            let _ = self.store.keep_results(items);
        }
    }

    fn name(&self, job_key: &str) -> String {
        let files: Vec<&BuiltFile> = self.build.modules.iter().collect();
        named(&["strength", &self.base, job_key], &files)
    }
}

pub(super) fn is_cacheable_strength(spec: &SpecStrength) -> bool {
    if spec.status == StrengthStatus::Unavailable {
        return false;
    }
    let crashed = spec
        .faults
        .iter()
        .any(|fault| fault.reason == Some(Undecided::Crashed));
    let not_run = spec
        .faults
        .iter()
        .filter(|fault| fault.reason.is_some_and(Undecided::is_not_run))
        .count();
    let rules_clean = spec
        .rules
        .as_ref()
        .is_none_or(|rules| rules.reason.is_none() && rules.out_of_time == 0);
    !crashed && spec.not_run == not_run && rules_clean
}

fn strength_base(
    shared: &str,
    has_sources: bool,
    sources: &[(String, String)],
    oracle: &str,
) -> String {
    let mut digest = Digest::new(Algorithm::Sha256);
    let mut feed = |value: &str| {
        digest.update(&(value.len() as u64).to_be_bytes());
        digest.update(value.as_bytes());
    };
    feed("bluffproof strength result 1");
    feed(shared);
    feed(if has_sources { "1" } else { "0" });
    feed(&sources.len().to_string());
    for (path, content) in sources {
        feed(path);
        feed(content);
    }
    feed(oracle);
    digest.hex()
}

fn read_sources(root: &Path, sources_dir: Option<&Path>) -> Result<Vec<(String, String)>, String> {
    let Some(dir) = sources_dir else {
        return Ok(Vec::new());
    };
    if !dir.exists() {
        return Ok(Vec::new());
    }
    let mut files = Vec::new();
    for path in collect_lean_files(dir)? {
        let text = fs::read_to_string(&path)
            .map_err(|err| format!("cannot read {}: {err}", path.display()))?;
        let rel = path.strip_prefix(root).unwrap_or(&path);
        files.push((rel.to_string_lossy().into_owned(), text));
    }
    files.sort();
    Ok(files)
}

#[cfg(test)]
#[path = "results_tests.rs"]
mod tests;
