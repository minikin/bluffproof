//! Lets `verify` skip the build, the kernel check and the audits when they passed before for the
//! same files. The scan, the feature checks, the scenario replay and the suites always run.

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

use serde::{Deserialize, Serialize};

use super::parity::{ParityRequirements, SuiteObservations};
use super::results::{self, KernelResults};
use super::strength::RouteInputs;
use super::{
    LeanCheck, LeanTools, OracleTarget, Suite, SuitePlan, TempDirGuard, VerifyOptions, elapsed_ms,
};
use crate::agents::LakeOutputs;
use crate::config::Config;
use crate::digest::{Algorithm, Digest};
use crate::lake_policy::LakePackage;
use crate::lean_audit::AuditedModule;
use crate::proof_cache::{self, Build, Entry, Proven, ProvenSpec, Source, Store};
use crate::proof_key::{package_key, workspace_parity_digest};
use crate::report::{ProofCacheReport, SuiteReportEntry};
use crate::repository::Repository;

/// These replace a part of the toolchain, and neither the key nor `lean --version` names them.
const TOOL_OVERRIDES: [&str; 10] = [
    "LAKE",
    "LAKE_HOME",
    "LAKE_OVERRIDE_LEAN",
    "LEAN",
    "LEAN_AR",
    "LEAN_CC",
    "LEAN_GITHASH",
    "LEAN_PATH",
    "LEAN_SRC_PATH",
    "LEAN_SYSROOT",
];

/// These load a library into every program, Bluffproof included, so nothing vouches for what a run
/// with one of them finds. Other variables of the loader are kept from the tools of the toolchain.
pub(super) const PRELOADS: [&str; 3] = ["LD_PRELOAD", "LD_AUDIT", "DYLD_INSERT_LIBRARIES"];

pub(super) fn is_set(name: &&str) -> bool {
    env::var_os(name).is_some_and(|value| !value.is_empty())
}

/// The axioms each spec depends on, by module.
pub(super) type SpecAxioms = BTreeMap<String, Vec<String>>;

/// The proof cache during one run.
pub(super) struct ProofCache {
    /// Where to look, and to record a local result.
    store: Option<Store>,
    /// Where `--save-proofs` writes.
    save: Option<Store>,
    key: Option<String>,
    build: Option<Build>,
    /// Where the modules are that this run checked or found.
    packages: Vec<LakePackage>,
    pub(super) report: Option<ProofCacheReport>,
    /// The build output of a saved entry, which the suites still use.
    unpacked: Option<TempDirGuard>,
}

/// What the Lean stages would have returned.
pub(super) struct Hit {
    pub(super) axioms: SpecAxioms,
    pub(super) tools: LeanTools,
    pub(super) modules: Vec<AuditedModule>,
}

/// What the run proved for each spec.
fn proven_specs(check: &LeanCheck<'_>, axioms: &SpecAxioms) -> Vec<ProvenSpec> {
    let specs = check.specs.iter();
    specs
        .map(|spec| ProvenSpec {
            module: spec.module_name.clone(),
            theorems: spec.theorems.len(),
            examples: spec.example_count,
            axioms: axioms.get(&spec.module_name).cloned().unwrap_or_default(),
        })
        .collect()
}

impl ProofCache {
    /// Only a `--save-proofs` directory that cannot be used is an error. Without a cache the
    /// proofs are checked.
    pub(super) fn open(root: &Path, opts: &VerifyOptions) -> Result<Self, String> {
        let mut cache = Self {
            store: None,
            save: None,
            key: None,
            build: None,
            packages: Vec::new(),
            report: None,
            unpacked: None,
        };
        if let Some(dir) = &opts.save_proofs {
            // What is saved was proved by this run, so nothing is looked up.
            cache.save = Some(Store::to_save(dir, root)?);
            return Ok(cache);
        }
        match Store::choose(&opts.cache, opts.fresh, root) {
            Ok(Some(store)) => {
                cache.report = Some(ProofCacheReport::new(store.source));
                cache.store = Some(store);
            }
            Ok(None) => {}
            Err(reason) => cache.report = Some(ProofCacheReport::unusable(reason)),
        }
        Ok(cache)
    }

    fn note(&mut self, reason: String) {
        if let Some(report) = &mut self.report {
            report.note = Some(reason);
        }
    }

    /// Looks for the proofs of the files in `check.repo_root` as they are now. On a hit from a
    /// saved entry, `oracle` becomes the saved oracle.
    pub(super) fn find(
        &mut self,
        check: &LeanCheck<'_>,
        opts: &VerifyOptions,
        (path_env, elan_home): (&OsStr, Option<&Path>),
        oracle: &mut Result<OracleTarget, String>,
    ) -> Result<Option<Hit>, String> {
        if self.store.is_none() && self.save.is_none() {
            return Ok(None);
        }
        let key = match cacheable(check.repo_root, opts.suites.config_path.as_deref()) {
            Ok(key) => key,
            Err(reason) if self.save.is_some() => return Err(reason),
            Err(reason) => {
                self.note(reason);
                return Ok(None);
            }
        };
        if let Some(report) = &mut self.report {
            report.key = Some(key.clone());
        }
        self.key = Some(key.clone());
        let needs_oracle = !opts.proof_only || !check.blocks.is_empty();
        match self.look_up_both(&key, check, (path_env, elan_home), oracle, needs_oracle) {
            Ok(hit) => {
                if let (Some(_), Some(report)) = (&hit, &mut self.report) {
                    report.used = true;
                }
                Ok(hit)
            }
            Err(reason) => {
                self.note(reason);
                Ok(None)
            }
        }
    }

    /// Looks for the proofs of all specs, and for a run of `--spec` also for its own.
    fn look_up_both(
        &mut self,
        key: &str,
        check: &LeanCheck<'_>,
        tool_env: (&OsStr, Option<&Path>),
        oracle: &mut Result<OracleTarget, String>,
        needs_oracle: bool,
    ) -> Result<Option<Hit>, String> {
        let all = self.look_up(key, check, tool_env, oracle, needs_oracle);
        if !check.filtered || matches!(all, Ok(Some(_))) {
            return all;
        }
        let own = selection_key(key, check);
        match self.look_up(&own, check, tool_env, oracle, needs_oracle) {
            Ok(Some(hit)) => Ok(Some(hit)),
            _ => all,
        }
    }

    fn look_up(
        &mut self,
        key: &str,
        check: &LeanCheck<'_>,
        (path_env, elan_home): (&OsStr, Option<&Path>),
        oracle: &mut Result<OracleTarget, String>,
        needs_oracle: bool,
    ) -> Result<Option<Hit>, String> {
        let Some(store) = &self.store else {
            return Ok(None);
        };
        let Some(entry) = stored_entry(store, key, check.packages)? else {
            return Ok(None);
        };
        let axioms = proven_axioms(&entry, check)?;
        if entry.oracle.is_some() != oracle.is_ok() {
            return Err("the cached proofs were built with another set of Lake targets".into());
        }

        let mut packages = check.packages.to_vec();
        let mut unpacked = None;
        match (store.source, oracle.as_ref()) {
            (Source::Local, Ok(target)) if needs_oracle => {
                check_built_oracle(&entry, &target.binary)?;
            }
            (Source::Local, _) => {}
            (Source::Trusted, _) => unpacked = Some(unpack(store, &entry, &mut packages)?),
        }
        let tools = LeanTools::resolve(check, &packages, path_env, elan_home)?;
        check_same_lean(&entry, &tools)?;
        if let (Some(dir), Ok(target)) = (&unpacked, oracle) {
            target.binary = dir.path().join("oracle");
        }
        let modules = entry
            .module_imports
            .iter()
            .map(|(name, imports)| AuditedModule {
                name: name.clone(),
                proves: true,
                declarations: 1,
                imports: imports.clone(),
            })
            .collect();
        self.unpacked = unpacked;
        self.packages = packages;
        Ok(Some(Hit {
            axioms,
            tools,
            modules,
        }))
    }

    /// Notes what Lake just built, before it is checked. Also a run without a cache needs it, to
    /// know that nothing changed while the checks ran.
    pub(super) fn built(
        &mut self,
        packages: &[LakePackage],
        oracle: &Result<OracleTarget, String>,
    ) {
        let oracle = oracle.as_ref().ok().map(|target| target.binary.as_path());
        match Build::read(packages, oracle) {
            Ok(build) => {
                self.build = Some(build);
                self.packages = packages.to_vec();
            }
            Err(reason) => self.note(reason),
        }
    }

    /// Fails when a compiled module is not the one that Lake built and that the checks read.
    pub(super) fn build_unchanged(&self) -> Result<(), String> {
        let Some(build) = &self.build else {
            return Ok(());
        };
        build.modules_unchanged().map_err(|reason| {
            format!("{reason}, so nothing is proved. Something else wrote to the build directory, such as an editor that builds the project. Run `verify` again when it is done.")
        })
    }

    /// The directory for the results of single checks. There is none when this run has no key, as
    /// for a replaced tool, or when it reads only a trusted directory.
    fn results(&self) -> Option<Store> {
        self.key.as_ref()?;
        self.store.as_ref()?.results()
    }

    /// Replays the modules of the audit through the kernel, except those that passed before with the
    /// same files and, when `proofs_only`, those no selected proof imports.
    pub(super) fn check_kernel(
        &mut self,
        modules: &[AuditedModule],
        proofs_only: bool,
        tools: &LeanTools,
    ) -> Result<(), String> {
        let selected: Vec<&str> = modules
            .iter()
            .filter(|module| module.declarations > 0 && (!proofs_only || module.proves))
            .map(|module| module.name.as_str())
            .collect();
        let store = self.results();
        let known = (store.as_ref().zip(self.build.as_ref()))
            .and_then(|(store, build)| KernelResults::find(store, build, modules, tools).ok());
        let Some(known) = known else {
            return tools.check_kernel(&selected);
        };
        let (reused, pending): (Vec<&str>, Vec<&str>) =
            (selected.iter()).partition(|module| known.passed().contains(*module));
        tools.check_kernel(&pending)?;
        self.build_unchanged()?;
        let kept = known.keep(&pending);
        if let Some(report) = &mut self.report {
            report.modules_reused = reused.len();
        }
        if let Err(reason) = kept {
            self.note(format!("the kernel checks were not stored: {reason}"));
        }
        Ok(())
    }

    /// What the constant extractor prints about `modules`, from an earlier run or from `run`.
    pub(super) fn constants(
        &self,
        tools: &LeanTools,
        modules: &[String],
        run: impl FnOnce() -> Result<String, String>,
    ) -> Result<String, String> {
        match self.results() {
            Some(store) => results::constants(&store, &self.packages, tools, modules, run),
            None => run(),
        }
    }

    /// Records that every Lean stage and the scenario replay passed. What a run of `--spec` records
    /// counts only for the same specs again, and is never saved. The error is one of
    /// `--save-proofs`.
    pub(super) fn keep(
        &mut self,
        check: &LeanCheck<'_>,
        opts: &VerifyOptions,
        axioms: &SpecAxioms,
        tools: &LeanTools,
        modules: &[AuditedModule],
    ) -> Result<(), String> {
        if (check.filtered && self.save.is_some())
            || self.report.as_ref().is_some_and(|report| report.used)
        {
            return Ok(());
        }
        let kept = self.write(check, opts, axioms, tools, modules);
        match kept {
            Ok(written) => {
                if let Some(report) = &mut self.report {
                    report.stored = written;
                }
                if self.save.is_some() && !written {
                    return Err("the build output could not be read".into());
                }
                Ok(())
            }
            Err(reason) if self.save.is_some() => Err(reason),
            Err(reason) => {
                self.note(format!("the result was not stored: {reason}"));
                Ok(())
            }
        }
    }

    fn write(
        &self,
        check: &LeanCheck<'_>,
        opts: &VerifyOptions,
        axioms: &SpecAxioms,
        tools: &LeanTools,
        modules: &[AuditedModule],
    ) -> Result<bool, String> {
        let (Some(key), Some(build)) = (&self.key, &self.build) else {
            return Ok(false);
        };
        let local = self
            .store
            .as_ref()
            .filter(|store| store.source == Source::Local);
        if local.is_none() && self.save.is_none() {
            return Ok(false);
        }
        inputs_unchanged(key, build, check, opts)?;
        let lean = tools.version()?;
        let key = stored_key(key, check);
        let module_imports: BTreeMap<String, Vec<String>> = modules
            .iter()
            .map(|module| (module.name.clone(), module.imports.clone()))
            .collect();
        let proven = |toolchain| Proven {
            key: key.clone(),
            lean: lean.clone(),
            toolchain,
            specs: proven_specs(check, axioms),
            module_imports: module_imports.clone(),
        };
        if let Some(store) = local {
            let toolchain = Some(tools.installation()?);
            store.keep(&Entry::new(proven(toolchain), build)?)?;
        }
        if let Some(store) = &self.save {
            store.save(&Entry::new(proven(None), build)?, build)?;
        }
        Ok(true)
    }
}

#[cfg(test)]
impl ProofCache {
    /// A run that found nothing in `store` and has built `packages`.
    pub(super) fn after_build(store: Option<Store>, packages: &[LakePackage]) -> Self {
        let mut cache = Self {
            key: store.as_ref().map(|_| "key".to_owned()),
            store,
            save: None,
            build: None,
            packages: Vec::new(),
            report: None,
            unpacked: None,
        };
        cache.built(packages, &Err("no oracle".into()));
        cache
    }
}

/// Fails when the build or anything the key names changed since the run read it.
fn inputs_unchanged(
    key: &str,
    build: &Build,
    check: &LeanCheck<'_>,
    opts: &VerifyOptions,
) -> Result<(), String> {
    build.unchanged()?;
    if cacheable(check.repo_root, opts.suites.config_path.as_deref())? == key {
        Ok(())
    } else {
        Err("the proof inputs changed during the run. Lake writes formal/lake-manifest.json when it is missing: commit it, then run `verify` again".into())
    }
}

/// The key that the result of this run counts for.
fn stored_key(key: &str, check: &LeanCheck<'_>) -> String {
    if check.filtered {
        selection_key(key, check)
    } else {
        key.to_owned()
    }
}

/// The key for a run that checks only the selected specs. No other selection and no complete run
/// looks for it.
fn selection_key(key: &str, check: &LeanCheck<'_>) -> String {
    let mut digest = Digest::new(Algorithm::Sha256);
    let mut feed = |value: &str| {
        digest.update(&(value.len() as u64).to_be_bytes());
        digest.update(value.as_bytes());
    };
    feed("bluffproof selected specs 1");
    feed(key);
    for spec in check.specs {
        feed(&spec.module_name);
    }
    feed("");
    for feature in check.features {
        feed(&feature.module);
    }
    format!("sha256:{}", digest.hex())
}

/// The key of the project at `root`, or why its proofs cannot be cached.
fn cacheable(root: &Path, config_path: Option<&Path>) -> Result<String, String> {
    if let Some(name) = TOOL_OVERRIDES.into_iter().find(is_set) {
        return Err(format!("{name} is set, which can replace a part of Lean"));
    }
    if let Some(name) = PRELOADS.into_iter().find(is_set) {
        return Err(format!(
            "{name} is set, which puts other code into each program"
        ));
    }
    if config_path.is_some() {
        // The key reads the project's own file.
        let openspec = |path| -> Result<_, String> {
            Ok(Config::load(root, path)?.and_then(|(_, config)| config.openspec))
        };
        if openspec(config_path)? != openspec(None)? {
            return Err(
                "the [openspec] table of --config differs from the one in .bluffproof.toml".into(),
            );
        }
    }
    let top = root
        .canonicalize()
        .map_err(|err| format!("resolving {}: {err}", root.display()))?;
    package_key(&Repository { top }, b"")
}

fn stored_entry(
    store: &Store,
    key: &str,
    packages: &[LakePackage],
) -> Result<Option<Entry>, String> {
    match store.source {
        Source::Local => store.local(key, packages),
        Source::Trusted => store.saved(key),
    }
}

/// Fails when the oracle in the build directory is not the one the cached run built.
fn check_built_oracle(entry: &Entry, binary: &Path) -> Result<(), String> {
    let build = Build::read(&[], Some(binary));
    if build.is_ok_and(|build| build.oracle == entry.oracle) {
        return Ok(());
    }
    Err(
        "the oracle in the build directory is not the one that was built with the cached proofs"
            .into(),
    )
}

/// Unpacks the build output of a saved entry and makes the packages use it.
fn unpack(
    store: &Store,
    entry: &Entry,
    packages: &mut [LakePackage],
) -> Result<TempDirGuard, String> {
    let dir = TempDirGuard::new("bluffproof-proofs")?;
    let libs = store.unpack(entry, packages.len(), dir.path())?;
    for (package, lib) in packages.iter_mut().zip(libs) {
        package.lib_dir = lib;
    }
    Ok(dir)
}

/// Fails when the modules could not be read as the cached run did. A hit skips the build, and with it
/// the check of the module roots.
fn check_same_lean(entry: &Entry, tools: &LeanTools) -> Result<(), String> {
    tools.check_module_roots()?;
    if tools.version()? != entry.lean {
        return Err("the cached proofs were checked by another Lean".into());
    }
    if let Some(installation) = &entry.toolchain
        && *installation != tools.installation()?
    {
        return Err("the cached proofs were checked by another installation of Lean".into());
    }
    Ok(())
}

/// The axioms of the selected specs, when the entry covers exactly the specs there are.
fn proven_axioms(entry: &Entry, check: &LeanCheck<'_>) -> Result<SpecAxioms, String> {
    let known: BTreeMap<&str, &ProvenSpec> = entry
        .specs
        .iter()
        .map(|spec| (spec.module.as_str(), spec))
        .collect();
    let covered = check.specs.iter().all(|spec| {
        known.get(spec.module_name.as_str()).is_some_and(|proven| {
            proven.theorems == spec.theorems.len() && proven.examples == spec.example_count
        })
    });
    if !covered || (!check.filtered && known.len() != check.specs.len()) {
        return Err("the cached proofs are not those of the specs in the project".into());
    }
    Ok(check
        .specs
        .iter()
        .map(|spec| {
            let proven = known[spec.module_name.as_str()];
            (spec.module_name.clone(), proven.axioms.clone())
        })
        .collect())
}

// ---------------------------------------------------------------------------------------------
// Local passing-only parity suite cache

const PARITY_CACHE_FORMAT: u32 = 1;
const PARITY_ENV_VARS: [&str; 8] = [
    "PYTHONPATH",
    "NODE_PATH",
    "RUSTFLAGS",
    "GOFLAGS",
    "PROPTEST_CASES",
    "PYTEST_ADDOPTS",
    "BLUFFPROOF_PARITY_SEED",
    "CARGO_TARGET_DIR",
];

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct CachedSuite {
    format: u32,
    language: String,
    command: String,
    oracle_replies: Option<usize>,
    suite_reported_comparisons: Option<usize>,
    comparison_mode: Option<String>,
    tested: BTreeSet<(String, String)>,
    compared: BTreeMap<String, usize>,
    inputs: RouteInputs,
    seeds: BTreeMap<String, (u32, bool)>,
}

/// Safe local passing-only parity cache backed by `$XDG_CACHE_HOME/bluffproof/results`.
/// Disabled in CI, under `--fresh`/`--no-cache`/`--proof-cache`/`--save-proofs`, or when any
/// toolchain/oracle/loader override or unhashed symlink/external input is present.
pub(super) struct ParityCache {
    store: Store,
    root: PathBuf,
    excluded: Vec<PathBuf>,
    lake_outputs: Option<LakeOutputs>,
    extra_roots: Vec<PathBuf>,
    workspace_digest: String,
    oracle_hash: String,
    config_bytes: Option<Vec<u8>>,
}

impl ParityCache {
    pub(super) fn open(
        root: &Path,
        opts: &VerifyOptions,
        plan: &SuitePlan,
        lake_outputs: Option<&LakeOutputs>,
        oracle_binary: &Path,
        oracle_override_unmatched: bool,
    ) -> Option<Self> {
        if !parity_cache_allowed(opts, oracle_override_unmatched) {
            return None;
        }
        let store = Store::choose(&opts.cache, opts.fresh, root)
            .ok()??
            .results()?;
        let excluded: Vec<PathBuf> = opts
            .report_outputs()
            .map(|(_, path)| path.to_path_buf())
            .collect();
        let extra_roots: Vec<PathBuf> = plan.suites.iter().map(|suite| suite.cwd.clone()).collect();
        let workspace_digest =
            workspace_parity_digest(root, &excluded, lake_outputs, &extra_roots).ok()?;
        let oracle_build = Build::read(&[], Some(oracle_binary)).ok()?;
        let oracle_hash = serde_json::to_string(&oracle_build.oracle).ok()?;
        let config_bytes = plan.config_path.as_deref().map(fs::read).transpose().ok()?;
        Some(Self {
            store,
            root: root.to_path_buf(),
            excluded,
            lake_outputs: lake_outputs.cloned(),
            extra_roots,
            workspace_digest,
            oracle_hash,
            config_bytes,
        })
    }

    pub(super) fn suite_key(
        &self,
        plan: &SuitePlan,
        suite: &Suite,
        requirements: &ParityRequirements<'_>,
        path_env: &OsStr,
        elan_home: Option<&Path>,
    ) -> Result<String, String> {
        let mut digest = Digest::new(Algorithm::Sha256);
        let mut feed = |bytes: &[u8]| {
            digest.update(&(bytes.len() as u64).to_be_bytes());
            digest.update(bytes);
        };
        feed(b"bluffproof parity suite 1");
        feed(proof_cache::checks_id()?.as_bytes());
        feed(self.workspace_digest.as_bytes());
        feed(self.oracle_hash.as_bytes());
        feed_opt_bytes(&mut feed, self.config_bytes.as_deref());
        hash_plan_and_suite(&mut feed, plan, suite);
        hash_requirements(&mut feed, requirements);
        hash_suite_env(&mut feed, suite, path_env, elan_home);
        Ok(format!("parity-{}", digest.hex()))
    }

    pub(super) fn current_workspace_digest(&self) -> Result<String, String> {
        workspace_parity_digest(
            &self.root,
            &self.excluded,
            self.lake_outputs.as_ref(),
            &self.extra_roots,
        )
    }

    pub(super) fn get(
        &self,
        key: &str,
        suite: &Suite,
        requirements: &ParityRequirements<'_>,
        started: Instant,
    ) -> Option<(SuiteReportEntry, SuiteObservations)> {
        if has_pending_failed_seed(requirements) {
            return None;
        }
        let bytes = self.store.program(key)?;
        let cached: CachedSuite = serde_json::from_slice(&bytes).ok()?;
        restore_cached_suite(cached, suite, started)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "avoids cloning large RouteInputs"
    )]
    pub(super) fn keep_parts(
        &self,
        key: &str,
        entry: &SuiteReportEntry,
        tested: &BTreeSet<(String, String)>,
        compared: &BTreeMap<String, usize>,
        inputs: &RouteInputs,
        seeds: &BTreeMap<String, (u32, bool)>,
        oracle_binary: &Path,
    ) {
        if !entry.passed || !entry.detail.is_empty() || !seeds.values().all(|(_, agreed)| *agreed) {
            return;
        }
        if self.current_workspace_digest().ok().as_deref() != Some(self.workspace_digest.as_str()) {
            return;
        }
        let current_oracle = Build::read(&[], Some(oracle_binary))
            .ok()
            .and_then(|build| serde_json::to_string(&build.oracle).ok());
        if current_oracle.as_deref() != Some(self.oracle_hash.as_str()) {
            return;
        }
        let cached = CachedSuite {
            format: PARITY_CACHE_FORMAT,
            language: entry.language.clone(),
            command: entry.command.clone(),
            oracle_replies: entry.oracle_replies,
            suite_reported_comparisons: entry.suite_reported_comparisons,
            comparison_mode: entry.comparison_mode.map(str::to_owned),
            tested: tested.clone(),
            compared: compared.clone(),
            inputs: inputs.clone(),
            seeds: seeds.clone(),
        };
        if let Ok(bytes) = serde_json::to_vec(&cached) {
            let _ = self
                .store
                .keep_results([(key, bytes.as_slice())].into_iter());
        }
    }
}

fn parity_cache_allowed(opts: &VerifyOptions, oracle_override_unmatched: bool) -> bool {
    let trusted_env = env::var_os("BLUFFPROOF_PROOF_CACHE").is_some_and(|v| !v.is_empty());
    let oracle_env = is_set(&"BLUFFPROOF_ORACLE_BIN") || is_set(&"LEAN_ORACLE_BIN");
    let tool_or_preload = TOOL_OVERRIDES.iter().any(is_set) || PRELOADS.iter().any(is_set);
    !opts.fresh
        && !opts.cache.disabled
        && opts.cache.trusted.is_none()
        && !trusted_env
        && !proof_cache::in_ci()
        && opts.save_proofs.is_none()
        && !oracle_env
        && !oracle_override_unmatched
        && !tool_or_preload
}

fn has_pending_failed_seed(requirements: &ParityRequirements<'_>) -> bool {
    requirements
        .targets
        .iter()
        .any(|feature| requirements.inputs.failed_seed(&feature.slug).is_some())
}

pub(super) fn is_cacheable_suite(entry: &SuiteReportEntry, observed: &SuiteObservations) -> bool {
    entry.passed
        && entry.detail.is_empty()
        && observed.exited_zero
        && observed.failing.is_empty()
        && observed.before.is_empty()
        && observed.problem.is_none()
        && observed.seeds.values().all(|(_, agreed)| *agreed)
}

fn restore_cached_suite(
    cached: CachedSuite,
    suite: &Suite,
    started: Instant,
) -> Option<(SuiteReportEntry, SuiteObservations)> {
    if cached.format != PARITY_CACHE_FORMAT
        || cached.language != suite.name
        || cached.command != suite.argv.join(" ")
        || !cached.seeds.values().all(|(_, agreed)| *agreed)
    {
        return None;
    }
    let comparison_mode = match cached.comparison_mode.as_deref() {
        None => None,
        Some("suite_reported") => Some("suite_reported"),
        Some("suite_assertions") => Some("suite_assertions"),
        Some("runner") => Some("runner"),
        Some(_) => return None,
    };
    let entry = SuiteReportEntry {
        language: cached.language,
        command: cached.command,
        passed: true,
        duration_ms: elapsed_ms(started),
        detail: String::new(),
        oracle_replies: cached.oracle_replies,
        suite_reported_comparisons: cached.suite_reported_comparisons,
        comparison_mode,
    };
    let observed = SuiteObservations {
        failing: Vec::new(),
        before: Vec::new(),
        seeds: cached.seeds,
        tested: cached.tested,
        compared: cached.compared,
        inputs: cached.inputs,
        exited_zero: true,
        problem: None,
    };
    Some((entry, observed))
}

fn feed_opt_bytes(feed: &mut impl FnMut(&[u8]), value: Option<&[u8]>) {
    match value {
        Some(bytes) => {
            feed(&[1]);
            feed(bytes);
        }
        None => feed(&[0]),
    }
}

fn hash_plan_and_suite(feed: &mut impl FnMut(&[u8]), plan: &SuitePlan, suite: &Suite) {
    feed(&[
        u8::from(plan.require_suites),
        u8::from(plan.filtered_by_name),
    ]);
    feed(&plan.left_out.len().to_be_bytes());
    for name in &plan.left_out {
        feed(name.as_bytes());
    }
    feed(suite.name.as_bytes());
    feed(suite.cwd.as_os_str().as_encoded_bytes());
    feed(&suite.argv.len().to_be_bytes());
    for arg in &suite.argv {
        feed(arg.as_bytes());
    }
    feed_opt_bytes(feed, suite.spec.as_deref().map(str::as_bytes));
    feed(&suite.env.len().to_be_bytes());
    for (key, val) in &suite.env {
        feed(key.as_bytes());
        feed(val.as_bytes());
    }
    feed(&suite.timeout.as_nanos().to_be_bytes());
}

fn hash_requirements(feed: &mut impl FnMut(&[u8]), requirements: &ParityRequirements<'_>) {
    feed(&requirements.min_valid_replies.to_be_bytes());
    feed(&requirements.min_distinct.to_be_bytes());
    feed(&[u8::from(requirements.unscoped)]);
    feed(&requirements.targets.len().to_be_bytes());
    for feature in &requirements.targets {
        feed(feature.slug.as_bytes());
        feed(feature.module.as_bytes());
        feed(&feature.scenarios.len().to_be_bytes());
    }
    feed(&requirements.route_groups.len().to_be_bytes());
    for (label, routes) in &requirements.route_groups {
        feed(label.as_bytes());
        feed(&routes.len().to_be_bytes());
        for route in routes {
            feed(route.as_bytes());
        }
    }
    feed(&requirements.aliases.len().to_be_bytes());
    for (alias, canonical) in requirements.aliases {
        feed(alias.as_bytes());
        feed(canonical.as_bytes());
    }
    feed(requirements.inputs.file().as_bytes());
    let code = serde_json::to_vec(&requirements.inputs.code).unwrap_or_default();
    feed(&code);
    for feature in &requirements.targets {
        let required = requirements.inputs.required(&feature.slug);
        feed(&required.len().to_be_bytes());
        for item in required {
            feed(item.as_bytes());
        }
    }
}

fn hash_suite_env(
    feed: &mut impl FnMut(&[u8]),
    suite: &Suite,
    path_env: &OsStr,
    elan_home: Option<&Path>,
) {
    feed(b"PATH");
    feed(suite.path_env(path_env).as_encoded_bytes());
    let spec_env = suite
        .spec
        .as_deref()
        .map(OsStr::new)
        .map(OsStr::to_os_string)
        .or_else(|| suite.env.get("BLUFFPROOF_SPEC").map(Into::into))
        .or_else(|| env::var_os("BLUFFPROOF_SPEC"));
    feed(b"BLUFFPROOF_SPEC");
    feed_opt_bytes(feed, spec_env.as_deref().map(OsStr::as_encoded_bytes));
    let elan = suite
        .env
        .get("ELAN_HOME")
        .map(Into::into)
        .or_else(|| elan_home.map(|p| p.as_os_str().to_os_string()));
    feed(b"ELAN_HOME");
    feed_opt_bytes(feed, elan.as_deref().map(OsStr::as_encoded_bytes));
    for var in PARITY_ENV_VARS {
        feed(var.as_bytes());
        let val = suite
            .env
            .get(var)
            .map(Into::into)
            .or_else(|| env::var_os(var));
        feed_opt_bytes(feed, val.as_deref().map(OsStr::as_encoded_bytes));
    }
}
