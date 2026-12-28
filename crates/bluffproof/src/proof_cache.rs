//! Stores the results of passing Lean stages outside the project, for `verify` and `plan`.
//!
//! A local entry vouches for build output that is still in the project: it names the hash of every
//! compiled module and of the oracle, and counts only while they are the same. So it is worth as
//! much as checking that build output again. A saved entry carries the build output with it. Only
//! `verify --fresh --save-proofs` makes one, because it is used where nothing was built.
//!
//! Neither is protected from someone who can write to the directory. The checks here notice
//! damage and accidents.

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::ffi::OsString;
use std::fs::{self, DirBuilder, File, Metadata, OpenOptions};
use std::io::{self, Read as _, Write as _};
use std::os::unix::fs::{DirBuilderExt as _, FileExt as _, MetadataExt as _, OpenOptionsExt as _};
use std::path::{Component, Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Mutex, OnceLock};
use std::thread;
use std::time::{Duration, SystemTime};

use rustix::fs::OFlags;
use serde::{Deserialize, Serialize};

use crate::digest::{Algorithm, Digest};
use crate::lake_policy::LakePackage;
use crate::repository::Repository;

/// Bump it as well when `verify` accepts less than before, so that older entries do not count.
const FORMAT: u32 = 6;
const TRUSTED_VAR: &str = "BLUFFPROOF_PROOF_CACHE";
const CHUNK: u64 = 4 << 20;
const MAX_ENTRY_BYTES: u64 = 16 << 20;
/// The oldest keys are removed above either limit.
const MAX_KEYS: usize = 256;
const MAX_BYTES: u64 = 4 << 30;
/// A compiled program of Bluffproof has less than 1 MB, and each toolchain in use needs its own.
const MAX_PROGRAM_BYTES: u64 = 64 << 20;
const MAX_PROGRAMS: usize = 24;
/// The result of a kernel check is empty, and that of the search for constants some lines.
const MAX_RESULTS: usize = 4096;
/// A SHA-256 in hexadecimal, in front of each program.
const HASH_BYTES: usize = 64;
/// A file no entry names may belong to a run that is still writing.
const ABANDONED: Duration = Duration::from_secs(60 * 60);

/// What the command line says about the cache.
#[derive(Debug, Default)]
pub(crate) struct CacheOptions {
    pub(crate) disabled: bool,
    pub(crate) trusted: Option<PathBuf>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) enum Source {
    /// The current user's cache directory.
    Local,
    /// The directory `--proof-cache` or `BLUFFPROOF_PROOF_CACHE` names, which is only read.
    Trusted,
}

#[derive(Debug)]
pub(crate) struct Store {
    dir: PathBuf,
    pub(crate) source: Source,
}

/// A file Lake built, with its path in the module directory of a Lake package.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct BuiltFile {
    /// The position in `lake_policy::packages`.
    pub(crate) package: usize,
    pub(crate) path: String,
    size: u64,
    pub(crate) hash: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct BuiltOracle {
    size: u64,
    hash: String,
}

/// What the Lean stages found in one spec.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct ProvenSpec {
    pub(crate) module: String,
    pub(crate) theorems: usize,
    pub(crate) examples: usize,
    pub(crate) axioms: Vec<String>,
}

/// What one passing run of the Lean stages showed, and for exactly which files.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Entry {
    format: u32,
    key: String,
    /// The version of bluffproof and the hash of its executable, so that a development build with
    /// other checks under the same version does not count.
    bluffproof: String,
    program: String,
    /// What `lean --version` printed, platform included.
    pub(crate) lean: String,
    /// The installation a local entry was checked with. A toolchain in one project is no evidence
    /// for another, and none for the one that replaces it.
    pub(crate) toolchain: Option<String>,
    pub(crate) modules: Vec<BuiltFile>,
    pub(crate) oracle: Option<BuiltOracle>,
    pub(crate) specs: Vec<ProvenSpec>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub(crate) module_imports: BTreeMap<String, Vec<String>>,
}

/// What a run showed, before it is known where it is stored.
pub(crate) struct Proven {
    pub(crate) key: String,
    pub(crate) lean: String,
    pub(crate) toolchain: Option<String>,
    pub(crate) specs: Vec<ProvenSpec>,
    pub(crate) module_imports: BTreeMap<String, Vec<String>>,
}

impl Entry {
    pub(crate) fn new(proven: Proven, build: &Build) -> Result<Self, String> {
        Ok(Self {
            format: FORMAT,
            key: proven.key,
            bluffproof: env!("CARGO_PKG_VERSION").into(),
            program: program_hash()?,
            lean: proven.lean,
            toolchain: proven.toolchain,
            modules: build.modules.clone(),
            oracle: build.oracle.clone(),
            specs: proven.specs,
            module_imports: proven.module_imports,
        })
    }

    /// Fails when the entry was not made for `key` by this build of bluffproof.
    fn check(&self, key: &str) -> Result<(), String> {
        if self.format != FORMAT || self.bluffproof != env!("CARGO_PKG_VERSION") {
            return Err("another version of bluffproof made it".into());
        }
        if self.key != key {
            return Err("it belongs to other proofs".into());
        }
        if self.program != program_hash()? {
            return Err("another build of bluffproof made it".into());
        }
        Ok(())
    }

    fn bundle_name(&self) -> String {
        format!(
            "{}-{}.bin",
            bare(&self.key),
            build_id(&self.modules, self.oracle.as_ref())
        )
    }

    /// Where each file starts in the bundle, the oracle last, and the size of the bundle.
    fn offsets(&self) -> Option<(Vec<u64>, u64)> {
        let mut offsets = Vec::new();
        let mut at = 0_u64;
        let oracle = self.oracle.as_ref().map(|oracle| oracle.size);
        for size in self.modules.iter().map(|file| file.size).chain(oracle) {
            offsets.push(at);
            at = at.checked_add(size)?;
        }
        Some((offsets, at))
    }
}

/// Names what decides which checks run and how: this build of bluffproof.
pub(crate) fn checks_id() -> Result<String, String> {
    let version = env!("CARGO_PKG_VERSION");
    Ok(format!("{FORMAT} {version} {}", program_hash()?))
}

fn bare(key: &str) -> &str {
    key.strip_prefix("sha256:").unwrap_or(key)
}

fn program_hash() -> Result<String, String> {
    static HASH: OnceLock<Result<String, String>> = OnceLock::new();
    HASH.get_or_init(read_program_hash).clone()
}

fn read_program_hash() -> Result<String, String> {
    let program =
        env::current_exe().map_err(|err| format!("cannot find the bluffproof program: {err}"))?;
    let size = fs::metadata(&program)
        .map_err(|err| format!("cannot read {}: {err}", program.display()))?
        .len();
    let hashes = transfer(&[(size, 0, 0)], &|_| File::open(&program), None)
        .map_err(|err| format!("cannot read {}: {err}", program.display()))?;
    Ok(hashes.concat())
}

/// Names a set of build output, so that one key can have an entry for each.
fn build_id(modules: &[BuiltFile], oracle: Option<&BuiltOracle>) -> String {
    let mut digest = Digest::new(Algorithm::Sha256);
    let mut feed = |value: &str| {
        digest.update(&(value.len() as u64).to_be_bytes());
        digest.update(value.as_bytes());
    };
    for file in modules {
        feed(&file.package.to_string());
        feed(&file.path);
        feed(&file.hash);
    }
    feed(oracle.map_or("", |oracle| &oracle.hash));
    digest.hex()
}

// ---------------------------------------------------------------------------------------------
// Build output

/// The build output of a project. The hashes were taken while the files had `stamps`.
pub(crate) struct Build {
    pub(crate) modules: Vec<BuiltFile>,
    pub(crate) oracle: Option<BuiltOracle>,
    /// The directories of the modules.
    dirs: Vec<PathBuf>,
    /// The files of the modules, then the oracle.
    paths: Vec<PathBuf>,
    stamps: Vec<Stamp>,
}

/// Changes when a file is written or replaced. The last change time cannot be set back.
type Stamp = [i64; 7];

fn stamp(meta: &Metadata) -> Stamp {
    [
        meta.dev().cast_signed(),
        meta.ino().cast_signed(),
        meta.size().cast_signed(),
        meta.mtime(),
        meta.mtime_nsec(),
        meta.ctime(),
        meta.ctime_nsec(),
    ]
}

impl Build {
    /// Hashes the compiled modules of `packages` and, when it is given, the oracle.
    pub(crate) fn read(packages: &[LakePackage], oracle: Option<&Path>) -> Result<Self, String> {
        let dirs: Vec<_> = (packages.iter())
            .map(|package| package.lib_dir.clone())
            .collect();
        let mut found: Vec<_> = (module_files(&dirs)?.into_iter())
            .map(|(index, path)| (dirs[index].join(&path), Some((index, path))))
            .collect();
        found.extend(oracle.map(|oracle| (oracle.to_path_buf(), None)));

        let stamps = stamps(found.iter().map(|(path, _)| path))?;
        let parts: Vec<_> = stamps
            .iter()
            .map(|stamp| (stamp[2].cast_unsigned(), 0, 0))
            .collect();
        let hashes = transfer(&parts, &|index| open_file(&found[index].0), None)
            .map_err(|err| format!("cannot read the build output: {err}"))?;

        let mut build = Self {
            modules: Vec::new(),
            oracle: None,
            dirs,
            paths: Vec::new(),
            stamps,
        };
        for (((path, module), part), hash) in found.into_iter().zip(parts).zip(hashes) {
            let size = part.0;
            match module {
                Some((package, path)) => build.modules.push(BuiltFile {
                    package,
                    path,
                    size,
                    hash,
                }),
                None => build.oracle = Some(BuiltOracle { size, hash }),
            }
            build.paths.push(path);
        }
        build.unchanged()?;
        Ok(build)
    }

    /// Fails when a file is no longer the one that was hashed, or when there are other modules.
    pub(crate) fn unchanged(&self) -> Result<(), String> {
        self.modules_unchanged()?;
        let oracle = self.modules.len()..;
        if stamps(self.paths[oracle.clone()].iter())? == self.stamps[oracle] {
            Ok(())
        } else {
            Err(BUILD_CHANGED.into())
        }
    }

    /// Like `unchanged` without the oracle, which another run links again with the same content.
    pub(crate) fn modules_unchanged(&self) -> Result<(), String> {
        let count = self.modules.len();
        let known = self.modules.iter().map(|file| (file.package, &file.path));
        let same = module_files(&self.dirs)?
            .iter()
            .map(|(package, path)| (*package, path))
            .eq(known)
            && stamps(self.paths[..count].iter())? == self.stamps[..count];
        if same {
            Ok(())
        } else {
            Err(BUILD_CHANGED.into())
        }
    }
}

pub(crate) const BUILD_CHANGED: &str = "the build output changed during the run";

/// Every file that Lean can load from `dirs`, with the index of its directory, in a fixed order.
fn module_files(dirs: &[PathBuf]) -> Result<Vec<(usize, String)>, String> {
    let mut found = Vec::new();
    for (index, dir) in dirs.iter().enumerate() {
        let mut files = Vec::new();
        built_files(dir, "", &mut files)?;
        files.sort();
        found.extend(files.into_iter().map(|path| (index, path)));
    }
    Ok(found)
}

fn stamps<'a>(paths: impl Iterator<Item = &'a PathBuf>) -> Result<Vec<Stamp>, String> {
    paths
        .map(|path| {
            let meta = fs::symlink_metadata(path)
                .map_err(|err| format!("cannot read {}: {err}", path.display()))?;
            if !meta.is_file() {
                return Err(format!("{} is not a regular file", path.display()));
            }
            Ok(stamp(&meta))
        })
        .collect()
}

/// Everything Lean can load from a module directory. The rest is for Lake and editors, and holds
/// paths and times that differ between equal builds.
fn built_files(dir: &Path, prefix: &str, files: &mut Vec<String>) -> Result<(), String> {
    let failed = |err: io::Error| format!("cannot read {}: {err}", dir.display());
    let entries = match fs::read_dir(dir) {
        Err(err) if err.kind() == io::ErrorKind::NotFound && prefix.is_empty() => return Ok(()),
        entries => entries.map_err(failed)?,
    };
    for entry in entries {
        let entry = entry.map_err(failed)?;
        let path = entry.path();
        let kind = entry.file_type().map_err(failed)?;
        let name = entry
            .file_name()
            .into_string()
            .map_err(|_| format!("the name of {} is not UTF-8", path.display()))?;
        let relative = format!("{prefix}{name}");
        if kind.is_dir() {
            built_files(&path, &format!("{relative}/"), files)?;
        } else if !kind.is_file() {
            return Err(format!("{} is not a regular file", path.display()));
        } else if !["ilean", "trace", "hash"]
            .iter()
            .any(|ext| path.extension().is_some_and(|found| found == *ext))
        {
            files.push(relative);
        }
    }
    Ok(())
}

fn flags() -> i32 {
    (OFlags::NOFOLLOW | OFlags::NONBLOCK).bits().cast_signed()
}

fn open_file(path: &Path) -> io::Result<File> {
    OpenOptions::new()
        .read(true)
        .custom_flags(flags())
        .open(path)
}

type OpenPart<'a> = &'a (dyn Fn(usize) -> io::Result<File> + Sync);

/// Hashes each part of `(size, offset to read at, offset to write at)` and, with `to`, copies it.
/// Large files are split between threads, so the result is not the SHA-256 of the file: it is that
/// of its size and the hashes of its chunks.
fn transfer(
    parts: &[(u64, u64, u64)],
    from: OpenPart<'_>,
    to: Option<OpenPart<'_>>,
) -> io::Result<Vec<String>> {
    let jobs: Vec<(usize, u64)> = parts
        .iter()
        .enumerate()
        .flat_map(|(part, (size, ..))| (0..size.div_ceil(CHUNK)).map(move |chunk| (part, chunk)))
        .collect();
    let run = |&(part, chunk): &(usize, u64), buffer: &mut Vec<u8>| -> io::Result<String> {
        let (size, read_at, write_at) = parts[part];
        let start = chunk * CHUNK;
        let length = usize::try_from(CHUNK.min(size - start)).map_err(io::Error::other)?;
        buffer.resize(length, 0);
        from(part)?.read_exact_at(buffer, read_at + start)?;
        if let Some(to) = to {
            to(part)?.write_all_at(buffer, write_at + start)?;
        }
        let mut digest = Digest::new(Algorithm::Sha256);
        digest.update(buffer);
        Ok(digest.hex())
    };
    let next = AtomicUsize::new(0);
    let done = Mutex::new(Vec::with_capacity(jobs.len()));
    let workers = thread::available_parallelism()
        .map_or(1, usize::from)
        .min(8)
        .min(jobs.len());
    thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                let mut buffer = Vec::new();
                while let Some(job) = jobs.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let hash = run(job, &mut buffer);
                    let failed = hash.is_err();
                    done.lock().expect("hash results").push((*job, hash));
                    if failed {
                        break;
                    }
                }
            });
        }
    });
    let mut done = done.into_inner().expect("hash results");
    done.sort_by_key(|(job, _)| *job);
    let mut digests: Vec<Digest> = parts
        .iter()
        .map(|(size, ..)| {
            let mut digest = Digest::new(Algorithm::Sha256);
            digest.update(&size.to_be_bytes());
            digest
        })
        .collect();
    for ((part, _), hash) in done {
        digests[part].update(hash?.as_bytes());
    }
    Ok(digests.into_iter().map(Digest::hex).collect())
}

// ---------------------------------------------------------------------------------------------
// The directory

pub(crate) fn in_ci() -> bool {
    env::var_os("CI").is_some_and(|value| !value.is_empty() && value != "false" && value != "0")
}

fn default_dir() -> Option<PathBuf> {
    let absolute = |name: &str| {
        env::var_os(name)
            .map(PathBuf::from)
            .filter(|path| path.is_absolute())
    };
    absolute("XDG_CACHE_HOME")
        .or_else(|| absolute("HOME").map(|home| home.join(".cache")))
        .map(|dir| dir.join("bluffproof/proofs"))
}

/// Why `dir` cannot be a cache for the project at `root`, if it is in the project's repository.
/// Whoever is checked could write there.
fn outside_project(dir: &Path, root: &Path) -> Result<(), String> {
    let resolve = |path: &Path| {
        // The directory may not exist yet, but a link above it does.
        let mut missing = Vec::new();
        for above in path.ancestors() {
            if let Ok(mut found) = above.canonicalize() {
                found.extend(missing.iter().rev());
                return found;
            }
            missing.extend(above.file_name().map(OsString::from));
        }
        path.to_path_buf()
    };
    let top = Repository::find(root).map_or_else(|_| resolve(root), |(found, _)| found.top);
    if resolve(dir).starts_with(&top) {
        return Err(format!(
            "{} is inside the project, where the code under test can be changed too",
            dir.display()
        ));
    }
    Ok(())
}

/// Bluffproof's compiled programs and the results of single checks.
impl Store {
    /// `None` where the user's cache is not used: in CI, with `--fresh` and with `--no-cache`.
    pub(crate) fn programs(options: &CacheOptions, fresh: bool, root: &Path) -> Option<Self> {
        Self::programs_in(options.disabled || fresh || in_ci(), default_dir(), root)
    }

    fn programs_in(unused: bool, proofs: Option<PathBuf>, root: &Path) -> Option<Self> {
        let dir = proofs.filter(|_| !unused)?.with_file_name("programs");
        outside_project(&dir, root).ok()?;
        Some(Self {
            dir,
            source: Source::Local,
        })
    }

    #[cfg(test)]
    pub(crate) fn at(dir: &Path) -> Self {
        Self {
            dir: dir.to_path_buf(),
            source: Source::Local,
        }
    }

    /// The program that was kept as `name`, unless it is damaged or another user can write to it.
    pub(crate) fn program(&self, name: &str) -> Option<Vec<u8>> {
        let mut file = self.open(&format!("{name}.program")).ok()??;
        let mut bytes = Vec::new();
        (&mut file)
            .take(MAX_PROGRAM_BYTES)
            .read_to_end(&mut bytes)
            .ok()?;
        let program = bytes.split_off(bytes.len().min(HASH_BYTES));
        if bytes != checksum(&program).as_bytes() {
            return None;
        }
        // Recently used programs are kept longest.
        let _ = file.set_modified(SystemTime::now());
        Some(program)
    }

    /// Creates the directory. Fails when another user can write to it.
    pub(crate) fn create(&self) -> Result<(), String> {
        create(&self.dir)?;
        self.owner().map(|_| ())
    }

    /// The results of single checks, next to the proofs in the user's cache directory.
    pub(crate) fn results(&self) -> Option<Self> {
        (self.source == Source::Local).then(|| Self {
            dir: self.dir.with_file_name("results"),
            source: self.source,
        })
    }

    pub(crate) fn keep_program(&self, name: &str, program: &[u8]) -> Result<(), String> {
        self.create()?;
        self.put(name, program)?;
        self.prune_programs(MAX_PROGRAMS);
        Ok(())
    }

    pub(crate) fn keep_results<'a>(
        &self,
        results: impl Iterator<Item = (&'a str, &'a [u8])>,
    ) -> Result<(), String> {
        self.create()?;
        for (name, result) in results {
            self.put(name, result)?;
        }
        self.prune_programs(MAX_RESULTS);
        Ok(())
    }

    /// Writes a file that `program` reads.
    fn put(&self, name: &str, program: &[u8]) -> Result<(), String> {
        self.write(&format!("{name}.program"), |mut file| {
            file.write_all(checksum(program).as_bytes())
                .and_then(|()| file.write_all(program))
                .map_err(|err| format!("cannot write to {}: {err}", self.dir.display()))
        })
    }

    fn prune_programs(&self, max: usize) {
        let mut programs = Vec::new();
        for entry in fs::read_dir(&self.dir).into_iter().flatten().flatten() {
            let time = entry.metadata().and_then(|meta| meta.modified());
            let time = time.unwrap_or(SystemTime::UNIX_EPOCH);
            let path = entry.path();
            let unfinished = entry.file_name().to_string_lossy().starts_with(".tmp-");
            if unfinished && time.elapsed().is_ok_and(|age| age > ABANDONED) {
                let _ = fs::remove_file(path);
            } else if path.extension().is_some_and(|kind| kind == "program") {
                programs.push((time, path));
            }
        }
        programs.sort();
        for (_, path) in programs.iter().rev().skip(max) {
            let _ = fs::remove_file(path);
        }
    }
}

impl Store {
    /// The cache to read for the project at `root`: the trusted one if it is named, else the
    /// user's own, except in CI and with `--fresh`.
    pub(crate) fn choose(
        options: &CacheOptions,
        fresh: bool,
        root: &Path,
    ) -> Result<Option<Self>, String> {
        if options.disabled {
            return Ok(None);
        }
        let named = options.trusted.clone().or_else(|| {
            env::var_os(TRUSTED_VAR)
                .filter(|dir| !dir.is_empty())
                .map(PathBuf::from)
        });
        Self::choose_in(named, fresh || in_ci(), default_dir(), root)
    }

    fn choose_in(
        named: Option<PathBuf>,
        only_named: bool,
        default_dir: Option<PathBuf>,
        root: &Path,
    ) -> Result<Option<Self>, String> {
        let (dir, source) = if let Some(dir) = named {
            let dir = std::path::absolute(&dir)
                .map_err(|err| format!("cannot resolve {}: {err}", dir.display()))?;
            // Only the last part must not be a link when it is opened, so a link to a trusted
            // directory is followed here once.
            let dir = dir
                .canonicalize()
                .map_err(|err| format!("cannot open {}: {err}", dir.display()))?;
            (dir, Source::Trusted)
        } else if let Some(dir) = default_dir.filter(|_| !only_named) {
            (dir, Source::Local)
        } else {
            return Ok(None);
        };
        outside_project(&dir, root)?;
        Ok(Some(Self { dir, source }))
    }

    /// The directory `--save-proofs` names. It is created when it does not exist.
    pub(crate) fn to_save(dir: &Path, root: &Path) -> Result<Self, String> {
        let dir = std::path::absolute(dir)
            .map_err(|err| format!("cannot resolve {}: {err}", dir.display()))?;
        outside_project(&dir, root)?;
        create(&dir)?;
        let dir = dir
            .canonicalize()
            .map_err(|err| format!("cannot open {}: {err}", dir.display()))?;
        Ok(Self {
            dir,
            source: Source::Trusted,
        })
    }

    /// The owner every file must have, or `None` when there is no directory yet.
    fn owner(&self) -> Result<Option<u32>, String> {
        let meta = match fs::symlink_metadata(&self.dir) {
            Err(err) if err.kind() == io::ErrorKind::NotFound => return Ok(None),
            meta => meta.map_err(|err| format!("cannot read {}: {err}", self.dir.display()))?,
        };
        let shown = self.dir.display();
        if !meta.is_dir() {
            return Err(format!("{shown} is not a directory"));
        }
        // Naming a directory says that its owner is trusted.
        if self.source == Source::Local && meta.uid() != rustix::process::geteuid().as_raw() {
            return Err(format!("{shown} belongs to another user"));
        }
        private(&meta, &self.dir)?;
        Ok(Some(meta.uid()))
    }

    fn open(&self, name: &str) -> Result<Option<File>, String> {
        let Some(owner) = self.owner()? else {
            return Ok(None);
        };
        let path = self.dir.join(name);
        let shown = path.display();
        let file = match open_file(&path) {
            Ok(file) => file,
            Err(err) if err.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(err) => return Err(format!("cannot open {shown}, or it is a link: {err}")),
        };
        let meta = file
            .metadata()
            .map_err(|err| format!("cannot read {shown}: {err}"))?;
        if !meta.is_file() {
            return Err(format!("{shown} is not a regular file"));
        }
        if meta.uid() != owner {
            return Err(format!("{shown} belongs to another user"));
        }
        private(&meta, &path)?;
        Ok(Some(file))
    }

    fn read(&self, name: &str, key: &str) -> Result<Option<Entry>, String> {
        let Some(mut file) = self.open(name)? else {
            return Ok(None);
        };
        let ignored = |reason: &str| format!("ignored {}: {reason}", self.dir.join(name).display());
        let mut text = String::new();
        (&mut file)
            .take(MAX_ENTRY_BYTES)
            .read_to_string(&mut text)
            .map_err(|err| ignored(&err.to_string()))?;
        let entry = text
            .split_once('\n')
            .filter(|(sum, body)| *sum == checksum(body))
            .and_then(|(_, body)| serde_json::from_str::<Entry>(body).ok())
            .ok_or_else(|| ignored("it is damaged, or another version of bluffproof made it"))?;
        entry.check(key).map_err(|reason| ignored(&reason))?;
        if self.source == Source::Local {
            // Recently used entries are kept longest.
            let _ = file.set_modified(SystemTime::now());
        }
        Ok(Some(entry))
    }

    /// The local entry for the compiled modules that `packages` hold now.
    pub(crate) fn local(
        &self,
        key: &str,
        packages: &[LakePackage],
    ) -> Result<Option<Entry>, String> {
        let prefix = format!("{}-", bare(key));
        let known = fs::read_dir(&self.dir).is_ok_and(|entries| {
            entries
                .flatten()
                .any(|entry| entry.file_name().to_string_lossy().starts_with(&prefix))
        });
        if !known {
            return Ok(None);
        }
        let build = Build::read(packages, None)?;
        let name = format!("{prefix}{}.json", build_id(&build.modules, None));
        let entry = self.read(&name, key)?;
        Ok(entry.filter(|entry| entry.modules == build.modules))
    }

    pub(crate) fn saved(&self, key: &str) -> Result<Option<Entry>, String> {
        self.read(&format!("{}.json", bare(key)), key)
    }

    /// Whether `verify` can be expected to find the proofs of the package at `root`.
    pub(crate) fn has(&self, key: &str, packages: &[LakePackage]) -> bool {
        match self.source {
            Source::Local => matches!(self.local(key, packages), Ok(Some(_))),
            Source::Trusted => {
                matches!(self.saved(key), Ok(Some(entry)) if self.bundle(&entry).is_ok())
            }
        }
    }

    fn bundle(&self, entry: &Entry) -> Result<(File, Vec<u64>), String> {
        let name = entry.bundle_name();
        let shown = self.dir.join(&name);
        let file = self
            .open(&name)?
            .ok_or_else(|| format!("{} is missing", shown.display()))?;
        let size = file.metadata().map_err(|err| err.to_string())?.len();
        match entry.offsets() {
            Some((offsets, total)) if total == size => Ok((file, offsets)),
            _ => Err(format!("{} is damaged", shown.display())),
        }
    }

    /// Writes the build output of a saved entry below `dir`, the oracle to `dir/oracle`, and
    /// checks it. Returns the module directories.
    pub(crate) fn unpack(
        &self,
        entry: &Entry,
        packages: usize,
        dir: &Path,
    ) -> Result<Vec<PathBuf>, String> {
        let (bundle, offsets) = self.bundle(entry)?;
        let failed = |err: io::Error| format!("cannot unpack the saved proofs: {err}");
        let libs: Vec<PathBuf> = (0..packages)
            .map(|index| dir.join("lib").join(index.to_string()))
            .collect();
        for lib in &libs {
            fs::create_dir_all(lib).map_err(failed)?;
        }
        let mut targets = Vec::new();
        for file in &entry.modules {
            let plain = Path::new(&file.path)
                .components()
                .all(|part| matches!(part, Component::Normal(_)));
            let lib = libs.get(file.package).filter(|_| plain);
            let target = lib
                .ok_or("the saved proofs name a file outside their directory")?
                .join(&file.path);
            fs::create_dir_all(target.parent().unwrap_or(dir)).map_err(failed)?;
            targets.push((target, file.size, &file.hash, 0o600));
        }
        if let Some(oracle) = &entry.oracle {
            targets.push((dir.join("oracle"), oracle.size, &oracle.hash, 0o700));
        }
        let mut parts = Vec::new();
        for ((target, size, _, mode), offset) in targets.iter().zip(offsets) {
            create_new(target, *mode).map_err(failed)?;
            parts.push((*size, offset, 0));
        }
        let hashes = transfer(
            &parts,
            &|_| bundle.try_clone(),
            Some(&|index| OpenOptions::new().write(true).open(&targets[index].0)),
        )
        .map_err(failed)?;
        if targets
            .iter()
            .zip(&hashes)
            .all(|((_, _, expected, _), hash)| hash == *expected)
        {
            Ok(libs)
        } else {
            Err(format!(
                "ignored {}: its content is not what was saved",
                self.dir.join(entry.bundle_name()).display()
            ))
        }
    }

    // -----------------------------------------------------------------------------------------
    // Writing

    /// Records that `build` passed, next to the build output that stays in the project.
    pub(crate) fn keep(&self, entry: &Entry) -> Result<(), String> {
        create(&self.dir)?;
        let name = format!(
            "{}-{}.json",
            bare(&entry.key),
            build_id(&entry.modules, None)
        );
        self.write_entry(&name, entry)
    }

    /// Saves `entry` together with the build output it is about.
    pub(crate) fn save(&self, entry: &Entry, build: &Build) -> Result<(), String> {
        let failed = |err: io::Error| format!("cannot write to {}: {err}", self.dir.display());
        let (offsets, _) = entry.offsets().ok_or("the build output is too large")?;
        let hashes = entry.modules.iter().map(|file| &file.hash);
        let hashes = hashes.chain(entry.oracle.as_ref().map(|oracle| &oracle.hash));
        let sizes = entry.modules.iter().map(|file| file.size);
        let sizes = sizes.chain(entry.oracle.as_ref().map(|oracle| oracle.size));
        let parts: Vec<_> = sizes
            .zip(offsets)
            .map(|(size, offset)| (size, 0, offset))
            .collect();
        self.owner()?;
        self.write(&entry.bundle_name(), |file| {
            let copied = transfer(
                &parts,
                &|index| open_file(&build.paths[index]),
                Some(&|_| file.try_clone()),
            )
            .map_err(failed)?;
            if copied.iter().ne(hashes) {
                return Err("the build output changed during the run".into());
            }
            file.sync_all().map_err(failed)
        })?;
        self.write_entry(&format!("{}.json", bare(&entry.key)), entry)
    }

    fn write_entry(&self, name: &str, entry: &Entry) -> Result<(), String> {
        self.owner()?;
        let body = serde_json::to_string(entry).map_err(|err| err.to_string())?;
        self.write(name, |mut file| {
            file.write_all(format!("{}\n{body}", checksum(&body)).as_bytes())
                .map_err(|err| format!("cannot write to {}: {err}", self.dir.display()))
        })?;
        self.prune(bare(&entry.key), MAX_KEYS, MAX_BYTES);
        Ok(())
    }

    /// Fills a new private file and gives it its name when it is complete, so no reader sees a
    /// part of it.
    fn write(
        &self,
        name: &str,
        write: impl FnOnce(&File) -> Result<(), String>,
    ) -> Result<(), String> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let nanos = SystemTime::now()
            .duration_since(SystemTime::UNIX_EPOCH)
            .map_or(0, |time| time.as_nanos());
        let temp = self.dir.join(format!(
            ".tmp-{}-{}-{nanos}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        let failed = |err: io::Error| format!("cannot write to {}: {err}", self.dir.display());
        let file = create_new(&temp, 0o600).map_err(failed)?;
        let result =
            write(&file).and_then(|()| fs::rename(&temp, self.dir.join(name)).map_err(failed));
        if result.is_err() {
            let _ = fs::remove_file(&temp);
        }
        result
    }

    /// Removes what no entry uses and then the oldest keys above the limits, but never `current`.
    /// Another run that loses a file to this checks its proofs again.
    fn prune(&self, current: &str, max_keys: usize, max_bytes: u64) {
        struct Kept {
            time: SystemTime,
            key: String,
            name: String,
            size: u64,
        }
        let mut entries = Vec::new();
        let mut bundles = Vec::new();
        for entry in fs::read_dir(&self.dir).into_iter().flatten().flatten() {
            let (Ok(name), Ok(meta)) = (entry.file_name().into_string(), entry.metadata()) else {
                continue;
            };
            let time = meta.modified().unwrap_or(SystemTime::UNIX_EPOCH);
            let old = SystemTime::now()
                .duration_since(time)
                .is_ok_and(|age| age > ABANDONED);
            if name.starts_with(".tmp-") {
                if old {
                    let _ = fs::remove_file(entry.path());
                }
                continue;
            }
            // Files that are not named like an entry are not ours to remove.
            let hex =
                |part: &str| part.len() == 64 && part.bytes().all(|byte| byte.is_ascii_hexdigit());
            let Some((stem, kind)) = name.rsplit_once('.') else {
                continue;
            };
            if !stem.split('-').all(hex) || stem.split('-').count() > 2 {
                continue;
            }
            let kept = Kept {
                time,
                key: stem[..64].to_owned(),
                size: meta.len(),
                name: name.clone(),
            };
            match kind {
                "json" => entries.push(kept),
                "bin" => bundles.push((kept, old)),
                _ => {}
            }
        }
        let remove = |name: &str| {
            let _ = fs::remove_file(self.dir.join(name));
        };
        let known: BTreeSet<String> = entries.iter().map(|entry| entry.key.clone()).collect();
        let current_bundle = self.saved_bundle_name(current).unwrap_or_default();
        bundles.retain(|(bundle, old)| {
            let replaced = bundle.key == current && bundle.name != current_bundle;
            let unused = *old && (replaced || !known.contains(&bundle.key));
            if unused {
                remove(&bundle.name);
            }
            !unused
        });
        entries.sort_by_key(|entry| std::cmp::Reverse(entry.time));
        let size_of = |entry: &Kept| {
            let own = bundles.iter().filter(|(bundle, _)| bundle.key == entry.key);
            entry.size + own.map(|(bundle, _)| bundle.size).sum::<u64>()
        };
        let (own, others): (Vec<_>, Vec<_>) =
            entries.iter().partition(|entry| entry.key == current);
        let mut total = 0_u64;
        for (index, entry) in own.into_iter().chain(others).enumerate() {
            total = total.saturating_add(size_of(entry));
            if entry.key == current || (index < max_keys && total <= max_bytes) {
                continue;
            }
            remove(&entry.name);
            for (bundle, _) in bundles.iter().filter(|(bundle, _)| bundle.key == entry.key) {
                remove(&bundle.name);
            }
        }
    }

    fn saved_bundle_name(&self, key: &str) -> Option<String> {
        let entry = self.saved(&format!("sha256:{key}")).ok()??;
        Some(entry.bundle_name())
    }
}

fn checksum(body: impl AsRef<[u8]>) -> String {
    let mut digest = Digest::new(Algorithm::Sha256);
    digest.update(body.as_ref());
    digest.hex()
}

fn private(meta: &Metadata, path: &Path) -> Result<(), String> {
    if meta.mode() & 0o022 == 0 {
        Ok(())
    } else {
        Err(format!(
            "other users can write to {}. Run `chmod go-w` on it",
            path.display()
        ))
    }
}

fn create(dir: &Path) -> Result<(), String> {
    DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(dir)
        .map_err(|err| format!("cannot create {}: {err}", dir.display()))
}

fn create_new(path: &Path, mode: u32) -> io::Result<File> {
    OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(mode)
        .open(path)
}

#[cfg(test)]
mod tests {
    use std::os::unix::fs::{PermissionsExt as _, symlink};

    use super::*;

    const KEY: &str = "sha256:00000000000000000000000000000000000000000000000000000000000000aa";

    struct Fixture {
        dir: tempfile::TempDir,
        packages: Vec<LakePackage>,
    }

    impl Fixture {
        fn new() -> Self {
            let dir = tempfile::tempdir().expect("temp dir");
            let package = dir.path().join("project/formal");
            let lib_dir = package.join(".lake/build/lib/lean");
            fs::create_dir_all(lib_dir.join("Specs")).expect("create lib");
            for (path, text) in [
                ("Specs.olean", "root"),
                ("Specs/A.olean", "a"),
                ("Specs/A.trace", "trace"),
                ("Specs/Empty.olean", ""),
            ] {
                fs::write(lib_dir.join(path), text).expect("write module");
            }
            // More than one chunk.
            let size = usize::try_from(CHUNK).expect("chunk") + 17;
            fs::write(package.join("oracle"), vec![7; size]).expect("write oracle");
            Self {
                dir,
                packages: vec![LakePackage {
                    dir: package,
                    ir_dir: lib_dir.clone(),
                    lib_dir,
                    config: toml::Table::new(),
                }],
            }
        }

        fn store(&self, source: Source) -> Store {
            let dir = self.dir.path().join("cache");
            create(&dir).expect("create cache");
            Store { dir, source }
        }

        fn oracle(&self) -> PathBuf {
            self.packages[0].dir.join("oracle")
        }

        fn build(&self) -> Build {
            Build::read(&self.packages, Some(&self.oracle())).expect("build output")
        }

        fn entry(&self, key: &str) -> Entry {
            let proven = Proven {
                key: key.into(),
                lean: "Lean".into(),
                toolchain: None,
                specs: Vec::new(),
                module_imports: BTreeMap::new(),
            };
            Entry::new(proven, &self.build()).expect("entry")
        }

        fn unpack(&self, store: &Store) -> Result<PathBuf, String> {
            let to = tempfile::tempdir_in(self.dir.path())
                .expect("target")
                .keep();
            let entry = store.saved(KEY)?.ok_or("no entry")?;
            store.unpack(&entry, 1, &to).map(|_| to)
        }
    }

    fn names(store: &Store) -> Vec<String> {
        let mut names: Vec<String> = fs::read_dir(&store.dir)
            .expect("read cache")
            .map(|entry| {
                entry
                    .expect("entry")
                    .file_name()
                    .into_string()
                    .expect("name")
            })
            .collect();
        names.sort();
        names
    }

    fn numbered(number: usize) -> String {
        format!("sha256:{number:064x}")
    }

    #[test]
    fn a_local_entry_counts_only_for_the_same_build_output() {
        let fixture = Fixture::new();
        let store = fixture.store(Source::Local);
        assert_eq!(store.local(KEY, &fixture.packages), Ok(None));
        let entry = fixture.entry(KEY);
        store.keep(&entry).expect("keep");
        assert!(store.has(KEY, &fixture.packages));
        assert_eq!(store.local(KEY, &fixture.packages), Ok(Some(entry)));
        assert_eq!(store.local(&numbered(1), &fixture.packages), Ok(None));

        let lib = &fixture.packages[0].lib_dir;
        fs::write(lib.join("Specs/A.trace"), "newer").expect("write trace");
        assert!(store.has(KEY, &fixture.packages), "a trace is not loaded");
        fs::write(lib.join("Specs/A.olean"), "b").expect("change");
        assert_eq!(store.local(KEY, &fixture.packages), Ok(None));
        fs::write(lib.join("Specs/A.olean"), "a").expect("restore");
        assert!(store.has(KEY, &fixture.packages));
        fs::write(lib.join("Extra.olean"), "").expect("add");
        assert_eq!(store.local(KEY, &fixture.packages), Ok(None));
        fs::remove_file(lib.join("Extra.olean")).expect("remove");
        fs::rename(lib.join("Specs/A.olean"), lib.join("Specs/B.olean")).expect("rename");
        assert_eq!(store.local(KEY, &fixture.packages), Ok(None));
        symlink("B.olean", lib.join("Specs/A.olean")).expect("link");
        let err = store.local(KEY, &fixture.packages).expect_err("a link");
        assert!(err.contains("not a regular file"), "{err}");
    }

    #[test]
    fn a_changed_build_output_is_noticed_before_it_is_stored() {
        let fixture = Fixture::new();
        let build = fixture.build();
        build.unchanged().expect("unchanged");
        let content = fs::read(fixture.oracle()).expect("read oracle");
        fs::write(fixture.oracle(), content).expect("write the same bytes");
        assert!(build.unchanged().is_err());

        let entry = fixture.entry(KEY);
        fs::write(fixture.oracle(), "planted").expect("replace");
        let store = fixture.store(Source::Trusted);
        store.save(&entry, &build).expect_err("another oracle");
        assert_eq!(names(&store), Vec::<String>::new());
    }

    #[test]
    fn a_saved_entry_returns_the_build_output_and_notices_tampering() {
        let fixture = Fixture::new();
        let store = fixture.store(Source::Trusted);
        let entry = fixture.entry(KEY);
        store.save(&entry, &fixture.build()).expect("save");
        assert!(store.has(KEY, &fixture.packages));
        let to = fixture.unpack(&store).expect("unpack");
        for (unpacked, original) in [
            ("oracle", fixture.oracle()),
            (
                "lib/0/Specs/A.olean",
                fixture.packages[0].lib_dir.join("Specs/A.olean"),
            ),
            (
                "lib/0/Specs/Empty.olean",
                fixture.packages[0].lib_dir.join("Specs/Empty.olean"),
            ),
        ] {
            let unpacked = fs::read(to.join(unpacked)).expect("unpacked");
            assert!(
                unpacked == fs::read(&original).expect("original"),
                "{original:?}"
            );
        }
        assert!(!to.join("lib/0/Specs/A.trace").exists());

        let bundle = store.dir.join(entry.bundle_name());
        let mut content = fs::read(&bundle).expect("bundle");
        *content.last_mut().expect("content") ^= 1;
        fs::write(&bundle, &content).expect("tamper");
        let err = fixture.unpack(&store).expect_err("tampered");
        assert!(err.contains("not what was saved"), "{err}");
        content.pop();
        fs::write(&bundle, &content).expect("truncate");
        assert!(
            fixture
                .unpack(&store)
                .expect_err("partial")
                .contains("damaged")
        );
        assert!(!store.has(KEY, &fixture.packages));
        fs::remove_file(&bundle).expect("remove");
        assert!(
            fixture
                .unpack(&store)
                .expect_err("partial")
                .contains("missing")
        );

        let mut outside = entry;
        outside.modules[0].path = "../../escape".into();
        store.save(&outside, &fixture.build()).expect("save");
        let err = fixture.unpack(&store).expect_err("outside");
        assert!(err.contains("outside their directory"), "{err}");
    }

    #[test]
    fn damaged_and_foreign_entries_are_ignored_with_a_reason() {
        let fixture = Fixture::new();
        let store = fixture.store(Source::Trusted);
        let path = store.dir.join(format!("{}.json", bare(KEY)));
        let ignored = |reason: &str| {
            let err = store.saved(KEY).expect_err(reason);
            assert!(err.contains(reason), "{reason}: {err}");
        };
        let write = |entry: &Entry| store.write_entry(&format!("{}.json", bare(KEY)), entry);
        let entry = fixture.entry(KEY);

        write(&entry).expect("write");
        let text = fs::read_to_string(&path).expect("read");
        fs::write(&path, &text[..text.len() - 9]).expect("truncate");
        ignored("damaged");
        fs::write(&path, text.replace("\"Lean\"", "\"Gone\"")).expect("edit");
        ignored("damaged");
        fs::write(&path, "").expect("empty");
        ignored("damaged");

        for (reason, change) in [
            (
                "another version",
                (|entry| entry.bluffproof = "0.0.1".into()) as fn(&mut Entry),
            ),
            ("another version", |entry| entry.format += 1),
            ("another build", |entry| entry.program = "0".into()),
            ("other proofs", |entry| entry.key = numbered(1)),
        ] {
            let mut other = entry.clone();
            change(&mut other);
            let name = format!("{}.json", bare(KEY));
            fs::remove_file(&path).expect("remove");
            store.write_entry(&name, &other).expect("write");
            ignored(reason);
        }

        write(&entry).expect("write");
        store.saved(KEY).expect("valid").expect("found");
        for mode in [0o620, 0o602] {
            fs::set_permissions(&path, fs::Permissions::from_mode(mode)).expect("chmod");
            ignored("other users can write");
        }
        fs::set_permissions(&path, fs::Permissions::from_mode(0o600)).expect("chmod");
        fs::set_permissions(&store.dir, fs::Permissions::from_mode(0o770)).expect("chmod");
        ignored("other users can write");
        fs::set_permissions(&store.dir, fs::Permissions::from_mode(0o700)).expect("chmod");
        let moved = fixture.dir.path().join("moved.json");
        fs::rename(&path, &moved).expect("move");
        symlink(&moved, &path).expect("link");
        ignored("is a link");
        fs::remove_file(&path).expect("remove");
        fs::create_dir(&path).expect("create");
        ignored("not a regular file");

        let linked = Store {
            dir: fixture.dir.path().join("linked"),
            source: Source::Local,
        };
        symlink(&store.dir, &linked.dir).expect("link");
        let err = linked.saved(KEY).expect_err("a link");
        assert!(err.contains("not a directory"), "{err}");
    }

    #[test]
    fn entries_of_another_user_are_ignored() {
        if !rustix::process::geteuid().is_root() {
            return; // Only root can give a file away.
        }
        let fixture = Fixture::new();
        let store = fixture.store(Source::Local);
        store.keep(&fixture.entry(KEY)).expect("keep");
        let entry = store.dir.join(&names(&store)[0]);
        std::os::unix::fs::chown(&entry, Some(12_345), None).expect("chown");
        let err = store
            .local(KEY, &fixture.packages)
            .expect_err("foreign entry");
        assert!(err.contains("belongs to another user"), "{err}");

        std::os::unix::fs::chown(&store.dir, Some(12_345), None).expect("chown");
        let err = store
            .local(KEY, &fixture.packages)
            .expect_err("foreign directory");
        assert!(err.contains("belongs to another user"), "{err}");
        // A named directory may belong to the user who filled it.
        let trusted = fixture.store(Source::Trusted);
        assert_eq!(trusted.owner(), Ok(Some(12_345)));
    }

    #[test]
    fn the_oldest_keys_are_removed_with_their_bundles() {
        let fixture = Fixture::new();
        let store = fixture.store(Source::Trusted);
        let build = fixture.build();
        for number in 0..4 {
            let entry = fixture.entry(&numbered(number));
            store.save(&entry, &build).expect("save");
            let age = Duration::from_secs(1000 - number as u64);
            let file = File::open(store.dir.join(format!("{number:064x}.json"))).expect("open");
            file.set_modified(SystemTime::now() - age).expect("age");
        }
        fs::write(store.dir.join("notes.txt"), "mine").expect("write");
        fs::write(store.dir.join(".tmp-1-1-1"), "").expect("write");
        assert_eq!(names(&store).len(), 10);

        // The current key stays even though it is the oldest.
        store.prune(bare(&numbered(0)), 2, u64::MAX);
        let left = names(&store);
        assert_eq!(left.len(), 6, "{left:?}");
        for number in [0, 3] {
            assert!(store.has(&numbered(number), &fixture.packages), "{number}");
        }
        store.prune(bare(&numbered(3)), 2, 1);
        assert_eq!(names(&store).len(), 4);
        assert!(store.has(&numbered(3), &fixture.packages));

        let old = SystemTime::now() - ABANDONED - Duration::from_secs(60);
        for name in names(&store) {
            let file = File::open(store.dir.join(name)).expect("open");
            file.set_modified(old).expect("age");
        }
        fs::remove_file(store.dir.join(format!("{:064x}.json", 3))).expect("remove");
        store.prune(bare(&numbered(9)), 2, u64::MAX);
        assert_eq!(names(&store), ["notes.txt"]);
    }

    #[test]
    fn concurrent_runs_leave_whole_entries() {
        let fixture = Fixture::new();
        let store = fixture.store(Source::Trusted);
        let build = fixture.build();
        let entry = fixture.entry(KEY);
        store.save(&entry, &build).expect("save");
        thread::scope(|scope| {
            for _ in 0..3 {
                scope.spawn(|| {
                    for _ in 0..5 {
                        store.save(&entry, &build).expect("save");
                    }
                });
                scope.spawn(|| {
                    for _ in 0..5 {
                        fixture.unpack(&store).expect("unpack");
                    }
                });
            }
        });
        assert_eq!(names(&store).len(), 2);
    }

    #[test]
    fn a_kept_program_is_used_only_while_it_is_whole() {
        let home = tempfile::tempdir().expect("home");
        let dir = home.path().join("programs");
        let store = Store::at(&dir);
        assert_eq!(store.program("a"), None);
        store.keep_program("a", b"program").expect("keep");
        assert_eq!(store.program("a").as_deref(), Some(b"program".as_slice()));
        assert_eq!(store.program("b"), None);

        let file = dir.join("a.program");
        let mode = |mode| fs::set_permissions(&file, fs::Permissions::from_mode(mode));
        mode(0o666).expect("open to others");
        assert_eq!(store.program("a"), None);
        mode(0o600).expect("private again");
        let mut bytes = fs::read(&file).expect("read");
        *bytes.last_mut().expect("a byte") ^= 1;
        fs::write(&file, &bytes).expect("damage");
        assert_eq!(store.program("a"), None);
        fs::write(&file, "short").expect("cut");
        assert_eq!(store.program("a"), None);
        fs::remove_file(&file).expect("remove");
        symlink(dir.join("elsewhere"), &file).expect("link");
        assert_eq!(store.program("a"), None);

        for index in 0..MAX_PROGRAMS + 3 {
            let name = format!("p{index}");
            store.keep_program(&name, b"program").expect("keep");
        }
        assert!(names(&store).len() <= MAX_PROGRAMS);
        let results = [("x", b"".as_slice()), ("y", b"1")];
        store.keep_results(results.into_iter()).expect("keep");
        assert_eq!(store.program("x").as_deref(), Some(b"".as_slice()));
        assert_eq!(store.program("y").as_deref(), Some(b"1".as_slice()));
    }

    /// CI, `--fresh` and `--no-cache` read and write nothing of the user's.
    #[test]
    fn the_users_directory_is_used_only_where_it_may_be() {
        let home = tempfile::tempdir().expect("home");
        let root = home.path().join("project");
        fs::create_dir(&root).expect("project");
        let proofs = home.path().join("cache/bluffproof/proofs");
        let programs = |unused, dir: Option<&PathBuf>| {
            Store::programs_in(unused, dir.cloned(), &root).map(|store| store.dir)
        };
        let expected = home.path().join("cache/bluffproof/programs");
        assert_eq!(programs(false, Some(&proofs)), Some(expected));
        assert_eq!(programs(true, Some(&proofs)), None);
        assert_eq!(programs(false, None), None);
        assert_eq!(programs(false, Some(&root.join("cache/proofs"))), None);

        let choose = |named: Option<&Path>, only_named, dir: Option<&PathBuf>| {
            let named = named.map(Path::to_path_buf);
            Store::choose_in(named, only_named, dir.cloned(), &root).expect("a usable directory")
        };
        let local = choose(None, false, Some(&proofs)).expect("local");
        assert_eq!((&local.dir, local.source), (&proofs, Source::Local));
        let results = local.results().expect("results");
        assert_eq!(results.dir, home.path().join("cache/bluffproof/results"));
        assert!(choose(None, true, Some(&proofs)).is_none());
        assert!(choose(None, false, None).is_none());
        let trusted = choose(Some(home.path()), true, Some(&proofs)).expect("trusted");
        assert_eq!(trusted.source, Source::Trusted);
        assert!(trusted.results().is_none(), "it is only read");
    }

    #[test]
    fn programs_are_kept_only_outside_the_project_and_not_for_a_fresh_run() {
        let home = tempfile::tempdir().expect("home");
        let project = tempfile::tempdir().expect("project");
        let kept = Store::programs_in(false, Some(home.path().join("proofs")), project.path());
        assert_eq!(kept.expect("a store").dir, home.path().join("programs"));
        let inside = project.path().join("cache/proofs");
        assert!(Store::programs_in(false, Some(inside), project.path()).is_none());

        let options = CacheOptions::default();
        assert!(Store::programs(&options, true, project.path()).is_none());
        let disabled = CacheOptions {
            disabled: true,
            ..options
        };
        assert!(Store::programs(&disabled, false, project.path()).is_none());
    }

    #[test]
    fn a_directory_in_the_project_is_refused() {
        let dir = tempfile::tempdir().expect("temp dir");
        let top = dir.path().canonicalize().expect("canonical");
        let project = top.join("repo/package");
        fs::create_dir_all(top.join("repo/.git")).expect("create");
        fs::create_dir_all(&project).expect("create");
        symlink(top.join("repo"), top.join("link")).expect("link");
        for inside in ["repo/cache", "repo/package/a/b", "link/cache"] {
            let err = outside_project(&top.join(inside), &project).expect_err(inside);
            assert!(err.contains("inside the project"), "{err}");
        }
        outside_project(&top.join("repo-cache"), &project).expect("outside");
    }
}
