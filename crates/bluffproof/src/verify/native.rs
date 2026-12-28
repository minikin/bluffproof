//! Compiles Bluffproof's own Lean programs, so that Lean does not read thousands of lines again in
//! every run. The compiled programs stay in the user's cache directory. A run without that cache,
//! in CI, with `--fresh` and with `--no-cache`, compiles only what it may start several times. For
//! one start, compiling takes longer than it saves.
//!
//! The compiler comes from the toolchain that checks the proofs. It runs in a private directory
//! without the environment of the caller, so nothing in the project and no variable takes part.
//! Where this does not work, Lean interprets the same text, which gives the same answer.

use std::collections::BTreeMap;
use std::env;
use std::ffi::{OsStr, OsString};
use std::fs;
use std::os::unix::ffi::OsStrExt as _;
use std::os::unix::fs::{MetadataExt as _, OpenOptionsExt as _};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::thread;

use super::cached::{PRELOADS, is_set};
use super::lean_tools::{CHECK_TIMEOUT, failure_text};
use super::{TempDirGuard, suite_process};
use crate::digest::{Algorithm, Digest};
use crate::proof_cache::{CacheOptions, Store};

/// A Lean program that is a part of Bluffproof. It imports only the toolchain.
#[derive(Debug)]
pub(super) struct Program {
    pub(super) name: &'static str,
    pub(super) text: &'static str,
    /// Whether one run starts it several times, so that compiling pays off without a cache too.
    pub(super) repeated: bool,
}

pub(super) const AUDIT: Program = Program {
    name: "audit",
    text: concat!(
        include_str!("../lean_audit/common.lean"),
        include_str!("../lean_audit/trivial.lean"),
        include_str!("../lean_audit/audit.lean")
    ),
    repeated: false,
};
pub(super) const SOURCE: Program = Program {
    name: "source",
    text: concat!(
        include_str!("../lean_audit/common.lean"),
        include_str!("../lean_audit/source.lean"),
        include_str!("../lean_audit/gate.lean")
    ),
    repeated: false,
};
pub(super) const MEANING: Program = Program {
    name: "meaning",
    text: concat!(
        include_str!("../lean_audit/common.lean"),
        include_str!("../lean_audit/source.lean"),
        include_str!("../lean_audit/vacuity.lean"),
        include_str!("../lean_audit/meaning.lean")
    ),
    repeated: false,
};
pub(super) const CONSTANTS: Program = Program {
    name: "constants",
    text: concat!(
        include_str!("../lean_audit/common.lean"),
        include_str!("../gherkin/model_constants.lean")
    ),
    repeated: false,
};

/// Runs copies of the model, once for each group of specs and again after a fault that ended it.
pub(super) const STRENGTH: Program = Program {
    name: "strength",
    text: concat!(
        include_str!("../lean_audit/common.lean"),
        include_str!("../lean_audit/strength_faults.lean"),
        include_str!("../lean_audit/strength.lean"),
        include_str!("../lean_audit/strength_rules.lean"),
        "\nunsafe def main := Strength.run\n"
    ),
    repeated: true,
};

/// `0` makes Lean interpret the programs in every run, and `1` compiles them in every run.
const SWITCH_VAR: &str = "BLUFFPROOF_COMPILE_CHECKS";

/// The work is in Lean's own library, which is optimized, so optimizing these programs takes
/// longer than it saves.
const COMPILER_FLAGS: [&str; 1] = ["-O0"];
/// What `lean` itself links, so that a program runs the same code as it does.
const LIBRARIES: [&str; 4] = ["leanshared", "leanshared_1", "leanshared_2", "Init_shared"];

/// Which programs a run compiles.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Compiled {
    None,
    /// Those that a later run can use again or that this run starts several times.
    WhereItPaysOff,
    All,
}

impl Compiled {
    fn from_switch(value: Option<&OsStr>) -> Self {
        match value.and_then(OsStr::to_str) {
            Some("0") => Self::None,
            Some("1") => Self::All,
            _ => Self::WhereItPaysOff,
        }
    }
}

/// The compiled programs of one run.
pub(super) struct Programs {
    compiled: Compiled,
    /// Where programs stay for later runs.
    store: Option<Store>,
    /// The toolchain directory resolved by `lean --print-prefix` for this run.
    prefix: OnceLock<(PathBuf, OsString, Option<PathBuf>, String, PathBuf)>,
    /// The toolchain that the first program was compiled with.
    sysroot: OnceLock<PathBuf>,
    /// The name of that toolchain, from before anything was compiled.
    installed: OnceLock<Result<String, String>>,
    dir: OnceLock<Result<TempDirGuard, String>>,
    /// Whether an empty program could be compiled and started.
    compiler: OnceLock<Result<(), String>>,
    ready: Mutex<BTreeMap<&'static str, Arc<OnceLock<Option<PathBuf>>>>>,
    told: AtomicBool,
    /// Set when no program is needed any more.
    stopped: AtomicBool,
}

impl Programs {
    pub(super) fn new(cache: &CacheOptions, fresh: bool, root: &Path) -> Self {
        let compiled = Compiled::from_switch(env::var_os(SWITCH_VAR).as_deref());
        let preloaded = PRELOADS.iter().any(is_set);
        Self::with(compiled, Store::programs(cache, fresh || preloaded, root))
    }

    fn with(compiled: Compiled, store: Option<Store>) -> Self {
        Self {
            compiled,
            store,
            prefix: OnceLock::new(),
            sysroot: OnceLock::new(),
            installed: OnceLock::new(),
            dir: OnceLock::new(),
            compiler: OnceLock::new(),
            ready: Mutex::default(),
            told: AtomicBool::new(false),
            stopped: AtomicBool::new(false),
        }
    }

    pub(super) fn cached_sysroot(
        &self,
        formal_dir: &Path,
        path_env: &OsStr,
        elan_home: Option<&Path>,
    ) -> Option<(String, PathBuf)> {
        let (dir, path, home, prefix, sysroot) = self.prefix.get()?;
        (dir == formal_dir && path == path_env && home.as_deref() == elan_home)
            .then(|| (prefix.clone(), sysroot.clone()))
    }

    pub(super) fn remember_sysroot(
        &self,
        (formal_dir, path_env, elan_home): (&Path, &OsStr, Option<&Path>),
        (prefix, sysroot): (&str, &Path),
    ) {
        let _ = self.prefix.set((
            formal_dir.to_path_buf(),
            path_env.to_os_string(),
            elan_home.map(Path::to_path_buf),
            prefix.to_owned(),
            sysroot.to_path_buf(),
        ));
    }

    fn compiles(&self, program: &Program) -> bool {
        match self.compiled {
            Compiled::None => false,
            Compiled::WhereItPaysOff => self.store.is_some() || program.repeated,
            Compiled::All => true,
        }
    }

    /// The compiled `program`, or `None` when Lean has to interpret it. Waits while another thread
    /// compiles it.
    pub(super) fn path(&self, sysroot: &Path, program: &Program) -> Option<PathBuf> {
        if self.compiled == Compiled::None {
            return None;
        }
        let same_sysroot = self.sysroot.get_or_init(|| sysroot.to_path_buf()) == sysroot;
        if !self.compiles(program) || !same_sysroot {
            return None;
        }
        let ready = {
            let mut ready = self.ready.lock().expect("compiled programs");
            Arc::clone(ready.entry(program.name).or_default())
        };
        ready
            .get_or_init(|| match self.prepare(sysroot, program) {
                Ok(path) => Some(path),
                Err(reason) => {
                    let what = "compiled, so Lean interprets them. The result is the same, but the run takes longer";
                    self.tell(what, &reason);
                    None
                }
            })
            .clone()
    }

    /// Says once in a run why it is slower than it could be.
    fn tell(&self, what: &str, reason: &str) {
        if !self.stopped.load(Ordering::Relaxed) && !self.told.swap(true, Ordering::Relaxed) {
            let reason = reason.lines().next().unwrap_or_default();
            eprintln!("note: Bluffproof's checks could not be {what}: {reason}");
        }
    }

    fn prepare(&self, sysroot: &Path, program: &Program) -> Result<PathBuf, String> {
        let private = || TempDirGuard::new("bluffproof-programs");
        let dir = self.dir.get_or_init(private).as_ref()?.path();
        let path = dir.join(program.name);
        let Some(store) = &self.store else {
            self.compile(sysroot, program, dir, &path)?;
            return Ok(path);
        };
        // A run that cannot keep the programs would compile them in vain.
        store.create()?;
        let installed = self.installed.get_or_init(|| installation(sysroot));
        let installed = installed.as_ref()?;
        let name = kept_name(installed, sysroot, program);
        if let Some(bytes) = store.program(&name) {
            write_program(&path, &bytes)
                .map_err(|err| format!("cannot write {}: {err}", path.display()))?;
            return Ok(path);
        }
        self.compile(sysroot, program, dir, &path)?;
        let bytes =
            fs::read(&path).map_err(|err| format!("cannot read {}: {err}", path.display()))?;
        let kept = if installation(sysroot).as_ref() == Ok(installed) {
            store.keep_program(&name, &bytes)
        } else {
            Err("the toolchain changed meanwhile".into())
        };
        if let Err(reason) = kept {
            self.tell("kept, so the next run compiles them again", &reason);
        }
        Ok(path)
    }

    fn compile(
        &self,
        sysroot: &Path,
        program: &Program,
        dir: &Path,
        to: &Path,
    ) -> Result<(), String> {
        // Where the C compiler does not work, nobody should wait for the long first step.
        self.compiler
            .get_or_init(|| self.check_compiler(sysroot, dir))
            .clone()?;
        let work = dir.join(format!("{}.build", program.name));
        fs::create_dir(&work).map_err(|err| format!("cannot create {}: {err}", work.display()))?;
        let source = work.join("program.lean");
        fs::write(&source, program.text)
            .map_err(|err| format!("cannot write {}: {err}", source.display()))?;
        let mut lean = isolated(sysroot, "lean", &work);
        lean.args(["-c", "program.c", "program.lean"]);
        self.finish(lean, "`lean -c`")?;
        self.link(sysroot, &work, "program.c", to)
    }

    /// Compiles and starts an empty program.
    fn check_compiler(&self, sysroot: &Path, dir: &Path) -> Result<(), String> {
        let work = dir.join("empty.build");
        fs::create_dir(&work).map_err(|err| format!("cannot create {}: {err}", work.display()))?;
        let source = work.join("empty.c");
        fs::write(&source, "int main(void) { return 0; }\n")
            .map_err(|err| format!("cannot write {}: {err}", source.display()))?;
        let empty = work.join("empty");
        self.link(sysroot, &work, "empty.c", &empty)?;
        self.finish(clean(&empty, &work), "a compiled program")
    }

    fn link(&self, sysroot: &Path, work: &Path, source: &str, to: &Path) -> Result<(), String> {
        let mut leanc = isolated(sysroot, "leanc", work);
        leanc.args(COMPILER_FLAGS).arg("-o").arg(to).arg(source);
        leanc.args(linker_flags(sysroot));
        self.finish(leanc, "`leanc`")
    }

    fn finish(&self, cmd: Command, what: &str) -> Result<(), String> {
        let output = suite_process::tool_output(cmd, CHECK_TIMEOUT, what, Some(&self.stopped))?;
        if output.status.success() {
            Ok(())
        } else {
            let text = failure_text(&output);
            Err(format!("{what} failed: {}", text.trim()))
        }
    }
}

type Queue = Arc<Mutex<Vec<&'static Program>>>;

/// Compiles programs while the run does something else. A run that stops early drops this, which
/// stops the compiler at once. What was finished until then stays in the cache.
pub(super) struct Preparation {
    programs: Arc<Programs>,
    queue: Queue,
    threads: Vec<thread::JoinHandle<()>>,
}

/// Lean needs about 1 GB of memory to compile a program.
const LOW_MEM_COMPILED_AT_ONCE: usize = 2;
const HIGH_MEM_COMPILED_AT_ONCE: usize = 4;
const HIGH_MEM_THRESHOLD: u64 = 16 * 1024 * 1024 * 1024;

fn compile_concurrency(memory: Option<u64>) -> usize {
    if memory.is_some_and(|bytes| bytes >= HIGH_MEM_THRESHOLD) {
        HIGH_MEM_COMPILED_AT_ONCE
    } else {
        LOW_MEM_COMPILED_AT_ONCE
    }
}

impl Preparation {
    /// Compiles `needed` with the toolchain of the first program. Does nothing when
    /// this run compiles nothing.
    pub(super) fn start(programs: &Arc<Programs>, needed: &[&'static Program]) -> Self {
        let mut threads = Vec::new();
        let queue = Arc::new(Mutex::new(needed.to_vec()));
        if let Some(sysroot) = programs.sysroot.get() {
            let workers = compile_concurrency(suite_process::available_memory());
            for _ in 0..workers {
                let (programs, queue) = (Arc::clone(programs), Arc::clone(&queue));
                let sysroot = sysroot.clone();
                threads.push(thread::spawn(move || {
                    while let Some(program) = next(&queue) {
                        programs.path(&sysroot, program);
                    }
                }));
            }
        }
        Self {
            programs: Arc::clone(programs),
            queue,
            threads,
        }
    }

    /// Waits for all programs, so that this run or the next one finds them.
    pub(super) fn finish(mut self) {
        self.join();
    }

    fn join(&mut self) {
        for thread in self.threads.drain(..) {
            let _ = thread.join();
        }
    }
}

impl Drop for Preparation {
    fn drop(&mut self) {
        if self.threads.is_empty() {
            return;
        }
        self.queue.lock().expect("programs to compile").clear();
        self.programs.stopped.store(true, Ordering::Relaxed);
        self.join();
    }
}

fn next(queue: &Mutex<Vec<&'static Program>>) -> Option<&'static Program> {
    let mut queue = queue.lock().expect("programs to compile");
    (!queue.is_empty()).then(|| queue.remove(0))
}

/// A command that gets no variable of the caller.
fn clean(program: &Path, dir: &Path) -> Command {
    let mut cmd = Command::new(program);
    cmd.env_clear().env("TMPDIR", dir).current_dir(dir);
    cmd
}

/// A tool of the toolchain that finds other tools only there.
fn isolated(sysroot: &Path, tool: &str, dir: &Path) -> Command {
    let bin = sysroot.join("bin");
    let mut cmd = clean(&bin.join(tool), dir);
    cmd.env("PATH", bin);
    cmd
}

fn linker_flags(sysroot: &Path) -> Vec<OsString> {
    let lib = sysroot.join("lib/lean");
    let shared = |name: &&&str| {
        ["so", "dylib"]
            .iter()
            .any(|kind| lib.join(format!("lib{name}.{kind}")).is_file())
    };
    let mut flags: Vec<OsString> = LIBRARIES
        .iter()
        .filter(shared)
        .map(|name| format!("-l{name}").into())
        .collect();
    let mut path = OsString::from("-Wl,-rpath,");
    path.push(lib);
    flags.push(path);
    if cfg!(target_os = "linux") {
        // An RPATH, unlike a RUNPATH, comes before LD_LIBRARY_PATH.
        flags.push("-Wl,--disable-new-dtags".into());
    }
    flags
}

/// Writes a program that only this user can read, change and run.
fn write_program(path: &Path, bytes: &[u8]) -> std::io::Result<()> {
    use std::io::Write as _;

    let mut file = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o700)
        .open(path)?;
    file.write_all(bytes)?;
    drop(file);
    // Fails on a file system that programs cannot start from.
    rustix::fs::access(path, rustix::fs::Access::EXEC_OK).map_err(Into::into)
}

/// Changes with everything a compiled program is made from.
fn kept_name(installed: &str, sysroot: &Path, program: &Program) -> String {
    let mut digest = Digest::new(Algorithm::Sha256);
    let mut feed = |value: &[u8]| {
        digest.update(&(value.len() as u64).to_be_bytes());
        digest.update(value);
    };
    feed(b"bluffproof compiled program 1");
    for part in [
        program.name,
        program.text,
        env::consts::OS,
        env::consts::ARCH,
    ] {
        feed(part.as_bytes());
    }
    for flag in COMPILER_FLAGS {
        feed(flag.as_bytes());
    }
    for flag in linker_flags(sysroot) {
        feed(flag.as_bytes());
    }
    feed(installed.as_bytes());
    digest.hex()
}

/// Names this installation of a toolchain on this computer: a hash of its path and of the
/// identity, size and last change of each of its files. The system sets the time of the last
/// change, and nobody can set it back. So a file that was replaced, also for a while, gives the
/// toolchain another name.
pub(super) fn installation(sysroot: &Path) -> Result<String, String> {
    let mut digest = Digest::new(Algorithm::Sha256);
    let mut feed = |value: &[u8]| {
        digest.update(&(value.len() as u64).to_be_bytes());
        digest.update(value);
    };
    feed(sysroot.as_os_str().as_bytes());
    let mut files = Vec::new();
    for part in ["bin", "lib", "include"] {
        toolchain_files(&sysroot.join(part), &mut files)?;
    }
    files.sort();
    for (path, stamp) in files {
        feed(path.as_os_str().as_bytes());
        for number in stamp {
            feed(&number.to_be_bytes());
        }
    }
    Ok(digest.hex())
}

type FileStamp = [u64; 5];

fn toolchain_files(dir: &Path, files: &mut Vec<(PathBuf, FileStamp)>) -> Result<(), String> {
    let failed =
        |path: &Path, err: std::io::Error| format!("cannot read {}: {err}", path.display());
    for entry in fs::read_dir(dir).map_err(|err| failed(dir, err))? {
        let entry = entry.map_err(|err| failed(dir, err))?;
        let path = entry.path();
        let kind = entry.file_type().map_err(|err| failed(&path, err))?;
        if kind.is_dir() {
            toolchain_files(&path, files)?;
            continue;
        }
        let link = fs::symlink_metadata(&path).map_err(|err| failed(&path, err))?;
        files.push((path.clone(), file_stamp(&link)));
        if kind.is_symlink() {
            let target = fs::metadata(&path).map_err(|err| failed(&path, err))?;
            if target.is_dir() {
                return Err(format!(
                    "{} is a link to a directory, so the toolchain cannot be told from another",
                    path.display()
                ));
            }
            files.push((path, file_stamp(&target)));
        }
    }
    Ok(())
}

fn file_stamp(meta: &fs::Metadata) -> FileStamp {
    [
        meta.dev(),
        meta.ino(),
        meta.size(),
        meta.ctime().cast_unsigned(),
        meta.ctime_nsec().cast_unsigned(),
    ]
}

#[cfg(test)]
mod concurrency_tests {
    use super::*;

    #[test]
    fn compile_concurrency_scales_at_16_gib() {
        assert_eq!(compile_concurrency(None), 2);
        assert_eq!(compile_concurrency(Some(8 * 1024 * 1024 * 1024)), 2);
        assert_eq!(compile_concurrency(Some(HIGH_MEM_THRESHOLD - 1)), 2);
        assert_eq!(compile_concurrency(Some(HIGH_MEM_THRESHOLD)), 4);
        assert_eq!(compile_concurrency(Some(32 * 1024 * 1024 * 1024)), 4);
    }
}

#[cfg(test)]
#[path = "native_tests.rs"]
mod tests;
