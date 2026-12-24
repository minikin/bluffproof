//! Lets `verify` skip the build, the kernel check and the audits when they passed before for the
//! same files. The scan, the feature checks, the scenario replay and the suites always run.

use std::collections::BTreeMap;
use std::env;
use std::ffi::OsStr;
use std::path::Path;

use super::results::{self, KernelResults};
use super::{LeanCheck, LeanTools, OracleTarget, TempDirGuard, VerifyOptions};
use crate::config::Config;
use crate::digest::{Algorithm, Digest};
use crate::lake_policy::LakePackage;
use crate::lean_audit::AuditedModule;
use crate::proof_cache::{Build, Entry, Proven, ProvenSpec, Source, Store};
use crate::proof_key::package_key;
use crate::report::ProofCacheReport;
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
        self.unpacked = unpacked;
        self.packages = packages;
        Ok(Some(Hit { axioms, tools }))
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
    ) -> Result<(), String> {
        if (check.filtered && self.save.is_some())
            || self.report.as_ref().is_some_and(|report| report.used)
        {
            return Ok(());
        }
        let kept = self.write(check, opts, axioms, tools);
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
        let proven = |toolchain| Proven {
            key: key.clone(),
            lean: lean.clone(),
            toolchain,
            specs: proven_specs(check, axioms),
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
