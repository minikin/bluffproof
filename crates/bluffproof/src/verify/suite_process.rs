use std::process::{Command, ExitStatus, Output};
use std::sync::atomic::AtomicBool;
use std::time::Duration;

/// When to stop a program that computes with a model somebody else wrote.
pub(super) struct Limits {
    /// The longest time between two records.
    pub(super) silence: Duration,
    /// The longest time for one unit of work.
    pub(super) unit: Duration,
    /// Bytes of memory of its own, without the files it maps.
    pub(super) memory: u64,
    /// About how much it maps, in bytes, for systems that only tell both together.
    pub(super) mapped: u64,
}

#[derive(Debug)]
pub(super) enum Ending {
    Exited(ExitStatus),
    Silent,
    UnitTooLong,
    TooMuchMemory,
}

#[cfg(unix)]
mod unix {
    use std::io::{self, ErrorKind, PipeReader, PipeWriter, Read};
    use std::os::unix::process::CommandExt;
    use std::process::{Child, Command, ExitStatus, Output, Stdio};
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::sync::{Mutex, OnceLock, PoisonError};
    use std::thread;
    use std::time::{Duration, Instant};

    use super::{Ending, Limits};
    use rustix::fs::{OFlags, fcntl_getfl, fcntl_setfl};
    use rustix::process::{Pid, Signal, kill_process, kill_process_group, test_kill_process_group};
    use signal_hook::consts::{SIGHUP, SIGINT, SIGTERM};
    use signal_hook::iterator::Signals;

    use crate::verify::temporary;

    static ACTIVE_GROUPS: Mutex<Vec<Pid>> = Mutex::new(Vec::new());
    /// Held while files of the project are replaced.
    static WRITING: Mutex<()> = Mutex::new(());
    static SIGNAL_HANDLER: OnceLock<io::Result<()>> = OnceLock::new();

    fn signal_is_trappable(name: &str) -> io::Result<bool> {
        // A non-interactive POSIX shell cannot trap signals it inherited as ignored.
        // Exec resets caught handlers, so this also distinguishes a catch from SIG_IGN.
        let status = Command::new("/bin/sh")
            .args([
                "-c",
                r#"trap 'exit 1' "$1" || exit 2; kill -s "$1" "$$" || exit 2; exit 0"#,
                "bluffproof-signals",
                name,
            ])
            .stdin(Stdio::null())
            .status()?;
        match status.code() {
            Some(0) => Ok(false),
            Some(1) => Ok(true),
            _ => Err(io::Error::other(format!(
                "cannot probe SIG{name}: {status}"
            ))),
        }
    }

    fn kill_suite(group: Pid) {
        let _ = kill_process_group(group, Signal::KILL);
        let _ = kill_process(group, Signal::KILL);
    }

    pub(super) fn handle_termination() -> Result<(), String> {
        SIGNAL_HANDLER
            .get_or_init(|| {
                let mut trappable = Vec::new();
                for (name, signal) in [("HUP", SIGHUP), ("INT", SIGINT), ("TERM", SIGTERM)] {
                    if signal_is_trappable(name)? {
                        trappable.push(signal);
                    }
                }
                if trappable.is_empty() {
                    return Ok(());
                }
                let mut signals = Signals::new(trappable)?;
                thread::Builder::new()
                    .name("bluffproof-signals".into())
                    .spawn(move || {
                        for signal in signals.forever() {
                            // Suites run outside the foreground group and do not receive Ctrl-C.
                            let groups = ACTIVE_GROUPS.lock().expect("suite process groups");
                            for &group in groups.iter() {
                                kill_suite(group);
                            }
                            let _writing = WRITING.lock().unwrap_or_else(PoisonError::into_inner);
                            let _directories = temporary::remove_all();
                            let _ = signal_hook::low_level::emulate_default_handler(signal);
                        }
                    })?;
                Ok(())
            })
            .as_ref()
            .map_err(|err| format!("cannot handle suite termination signals: {err}"))
            .copied()
    }

    /// Runs `write` to its end when a signal comes meanwhile. The signal ends the process then.
    pub(in crate::verify) fn uninterrupted<T>(write: impl FnOnce() -> T) -> T {
        let _writing = WRITING.lock().unwrap_or_else(PoisonError::into_inner);
        write()
    }

    struct RunningSuite(Option<Child>);

    /// A program that this process just wrote is busy while a child that another thread starts at
    /// the same time still holds the file.
    fn spawn(cmd: &mut Command) -> io::Result<Child> {
        for _ in 0..100 {
            match cmd.spawn() {
                Err(err) if err.kind() == ErrorKind::ExecutableFileBusy => {
                    thread::sleep(Duration::from_millis(10));
                }
                result => return result,
            }
        }
        cmd.spawn()
    }

    impl RunningSuite {
        fn spawn(mut cmd: Command) -> io::Result<Self> {
            let mut groups = ACTIVE_GROUPS.lock().expect("suite process groups");
            let child = spawn(&mut cmd)?;
            groups.push(Pid::from_child(&child));
            Ok(Self(Some(child)))
        }

        fn id(&self) -> u32 {
            self.0.as_ref().expect("unreaped suite").id()
        }

        fn try_reap(&mut self) -> io::Result<Option<ExitStatus>> {
            let mut groups = ACTIVE_GROUPS.lock().expect("suite process groups");
            let child = self.0.as_mut().expect("unreaped suite");
            let status = child.try_wait()?;
            if status.is_some() {
                let group = Pid::from_child(child);
                groups.retain(|&active| active != group);
                self.0 = None;
            }
            Ok(status)
        }
    }

    impl RunningSuite {
        /// Kills the group and returns its leader, which nobody waited for yet.
        fn kill(&mut self) -> Option<Child> {
            let child = self.0.take()?;
            let mut groups = ACTIVE_GROUPS.lock().expect("suite process groups");
            let group = Pid::from_child(&child);
            kill_suite(group);
            groups.retain(|&active| active != group);
            Some(child)
        }

        /// Kills the group and waits for a moment until it is gone, so that nothing writes to a
        /// directory that the caller deletes next.
        fn kill_and_wait(mut self) {
            let Some(mut child) = self.kill() else {
                return;
            };
            let group = Pid::from_child(&child);
            let start = Instant::now();
            while start.elapsed() < Duration::from_secs(1) {
                let reaped = !matches!(child.try_wait(), Ok(None));
                if reaped && test_kill_process_group(group).is_err() {
                    return;
                }
                thread::sleep(Duration::from_millis(5));
            }
        }
    }

    impl Drop for RunningSuite {
        fn drop(&mut self) {
            let Some(mut child) = self.kill() else {
                return;
            };
            if matches!(child.try_wait(), Ok(None)) {
                // Kernel teardown can outlast the suite deadline.
                let _ = thread::Builder::new()
                    .name("bluffproof-suite-reaper".into())
                    .spawn(move || {
                        let _ = child.wait();
                    });
            }
        }
    }

    #[derive(Default)]
    struct Stream {
        reader: Option<PipeReader>,
        bytes: Vec<u8>,
    }

    impl Stream {
        fn pipe() -> io::Result<(Self, PipeWriter)> {
            let (reader, writer) = io::pipe()?;
            fcntl_setfl(&reader, fcntl_getfl(&reader)? | OFlags::NONBLOCK)?;
            Ok((
                Self {
                    reader: Some(reader),
                    ..Self::default()
                },
                writer,
            ))
        }

        fn read_chunk(&mut self, buffer: &mut [u8]) -> io::Result<bool> {
            let Some(reader) = self.reader.as_mut() else {
                return Ok(false);
            };
            match reader.read(buffer) {
                Ok(0) => {
                    self.reader = None;
                    Ok(false)
                }
                Ok(count) => {
                    self.bytes.extend_from_slice(&buffer[..count]);
                    Ok(true)
                }
                Err(err) if err.kind() == ErrorKind::WouldBlock => Ok(false),
                Err(err) if err.kind() == ErrorKind::Interrupted => Ok(true),
                Err(err) => Err(err),
            }
        }
    }

    fn is_set(stop: Option<&AtomicBool>) -> bool {
        stop.is_some_and(|stop| stop.load(Ordering::Relaxed))
    }

    fn wait(
        child: &mut RunningSuite,
        stdout: &mut Stream,
        stderr: &mut Stream,
        timeout: Duration,
        what: &str,
        stop: Option<&AtomicBool>,
    ) -> io::Result<ExitStatus> {
        let start = Instant::now();
        let mut buffer = [0; 8192];
        let mut poll = Duration::from_micros(200);
        while let Some(remaining) = timeout.checked_sub(start.elapsed()) {
            if is_set(stop) {
                return Err(io::Error::other(format!("{what} was stopped")));
            }
            let stdout_progress = stdout.read_chunk(&mut buffer)?;
            let stderr_progress = stderr.read_chunk(&mut buffer)?;
            // Keep the leader unreaped while a descendant still holds an output pipe.
            if stdout.reader.is_none()
                && stderr.reader.is_none()
                && let Some(status) = child.try_reap()?
            {
                return Ok(status);
            }
            if stdout_progress || stderr_progress {
                poll = Duration::from_micros(200);
            } else {
                thread::sleep(remaining.min(poll));
                poll = (poll * 2).min(Duration::from_millis(10));
            }
        }
        Err(io::Error::new(
            ErrorKind::TimedOut,
            format!("{what} timed out ({}s limit)", timeout.as_secs()),
        ))
    }

    /// Runs a program that prints one record per line, and passes each to `record` as it arrives.
    /// `record` says whether a new unit of work begins with it. The process is killed at the first
    /// limit it reaches.
    pub(super) fn watched(
        cmd: Command,
        limits: &Limits,
        record: impl FnMut(&str) -> bool,
    ) -> Result<(Ending, String), String> {
        handle_termination()?;
        watch_process(cmd, limits, record).map_err(|err| format!("cannot run the program: {err}"))
    }

    fn start(mut cmd: Command) -> io::Result<(RunningSuite, Stream, Stream)> {
        let (stdout, stdout_writer) = Stream::pipe()?;
        let (stderr, stderr_writer) = Stream::pipe()?;
        cmd.process_group(0)
            .stdin(Stdio::null())
            .stdout(stdout_writer)
            .stderr(stderr_writer);
        Ok((RunningSuite::spawn(cmd)?, stdout, stderr))
    }

    fn watch_process(
        cmd: Command,
        limits: &Limits,
        mut record: impl FnMut(&str) -> bool,
    ) -> io::Result<(Ending, String)> {
        let (mut child, mut stdout, mut stderr) = start(cmd)?;
        let mut watch = Watch::new(child.id());
        let mut buffer = [0; 8192];
        let mut poll = Duration::from_micros(200);
        let ending = loop {
            let progress = read_both(&mut stdout, &mut stderr, &mut buffer)?;
            keep_last(&mut stderr.bytes, MAX_STDERR);
            for line in take_lines(&mut stdout.bytes) {
                watch.line(record(line.trim_end()));
            }
            let closed = stdout.reader.is_none() && stderr.reader.is_none();
            if closed && let Some(status) = child.try_reap()? {
                break Ending::Exited(status);
            }
            let too_long = stdout.bytes.len() > MAX_LINE;
            if let Some(ending) = watch.reached(limits, too_long) {
                break ending;
            }
            if progress {
                poll = Duration::from_micros(200);
            } else {
                thread::sleep(poll);
                poll = (poll * 2).min(Duration::from_millis(5));
            }
        };
        Ok((ending, String::from_utf8_lossy(&stderr.bytes).into_owned()))
    }

    /// A model can print as much as it likes. Only the end of it can explain a failure.
    const MAX_STDERR: usize = 8 * 1024;
    const MAX_LINE: usize = 16 * 1024 * 1024;
    const MEMORY_INTERVAL: Duration = Duration::from_millis(100);

    fn read_both(stdout: &mut Stream, stderr: &mut Stream, buffer: &mut [u8]) -> io::Result<bool> {
        let printed = stdout.read_chunk(buffer)?;
        Ok(stderr.read_chunk(buffer)? || printed)
    }

    /// Removes the complete lines from `bytes`.
    fn take_lines(bytes: &mut Vec<u8>) -> Vec<String> {
        let Some(end) = bytes.iter().rposition(|&byte| byte == b'\n') else {
            return Vec::new();
        };
        let rest = bytes.split_off(end + 1);
        let lines = std::mem::replace(bytes, rest);
        let lines = String::from_utf8_lossy(&lines);
        lines.lines().map(str::to_owned).collect()
    }

    fn keep_last(bytes: &mut Vec<u8>, count: usize) {
        if bytes.len() > 2 * count {
            bytes.drain(..bytes.len() - count);
        }
    }

    struct Watch {
        pid: u32,
        last_line: Instant,
        unit: Instant,
        memory: Instant,
    }

    impl Watch {
        fn new(pid: u32) -> Self {
            let now = Instant::now();
            Self {
                pid,
                last_line: now,
                unit: now,
                memory: now,
            }
        }

        fn line(&mut self, begins_unit: bool) {
            self.last_line = Instant::now();
            if begins_unit {
                self.unit = self.last_line;
            }
        }

        fn reached(&mut self, limits: &Limits, endless_line: bool) -> Option<Ending> {
            if endless_line || self.last_line.elapsed() > limits.silence {
                return Some(Ending::Silent);
            }
            if self.unit.elapsed() > limits.unit {
                return Some(Ending::UnitTooLong);
            }
            if self.memory.elapsed() < MEMORY_INTERVAL {
                return None;
            }
            self.memory = Instant::now();
            (resident_memory(self.pid, limits.mapped)? > limits.memory)
                .then_some(Ending::TooMuchMemory)
        }
    }

    /// The memory of a process without the files it maps, in bytes. Compiled modules are such
    /// files. macOS has no `/proc`, and its `ps` counts them as well.
    fn resident_memory(pid: u32, mapped: u64) -> Option<u64> {
        match std::fs::read_to_string(format!("/proc/{pid}/status")) {
            Ok(status) => kilobytes(&status, "RssAnon:"),
            Err(_) => Some(resident_by_ps(pid)?.saturating_sub(mapped)),
        }
    }

    fn resident_by_ps(pid: u32) -> Option<u64> {
        let pid = pid.to_string();
        let kilobytes = first_number(Command::new("ps").args(["-o", "rss=", "-p", &pid]))?;
        Some(kilobytes * 1024)
    }

    fn first_number(command: &mut Command) -> Option<u64> {
        let output = command.stdin(Stdio::null()).output().ok()?;
        String::from_utf8(output.stdout).ok()?.trim().parse().ok()
    }

    /// A line such as `MemAvailable:  123 kB`, in bytes.
    fn kilobytes(text: &str, name: &str) -> Option<u64> {
        let line = text.lines().find_map(|line| line.strip_prefix(name))?;
        let number = line.trim().strip_suffix("kB")?.trim();
        Some(number.parse::<u64>().ok()? * 1024)
    }

    /// The memory that new processes can use, in bytes. macOS does not say how much is free, so there
    /// it is all that the computer has.
    pub(super) fn available_memory() -> Option<u64> {
        let Ok(text) = std::fs::read_to_string("/proc/meminfo") else {
            return first_number(Command::new("/usr/sbin/sysctl").args(["-n", "hw.memsize"]));
        };
        let free = kilobytes(&text, "MemAvailable:")?;
        // A container may get less.
        let limit = std::fs::read_to_string("/sys/fs/cgroup/memory.max").ok();
        let limit = limit.and_then(|text| text.trim().parse().ok());
        Some(limit.map_or(free, |limit| free.min(limit)))
    }

    pub(super) fn output(
        mut cmd: Command,
        timeout: Duration,
        what: &str,
        stop: Option<&AtomicBool>,
    ) -> Result<Output, String> {
        let (mut stdout, stdout_writer) = Stream::pipe().map_err(|err| err.to_string())?;
        let (mut stderr, stderr_writer) = Stream::pipe().map_err(|err| err.to_string())?;
        handle_termination()?;
        cmd.process_group(0)
            .stdin(Stdio::null())
            .stdout(stdout_writer)
            .stderr(stderr_writer);
        let mut child =
            RunningSuite::spawn(cmd).map_err(|err| format!("failed spawning {what}: {err}"))?;

        match wait(&mut child, &mut stdout, &mut stderr, timeout, what, stop) {
            Ok(status) => Ok(Output {
                status,
                stdout: stdout.bytes,
                stderr: stderr.bytes,
            }),
            Err(err) => {
                drop(stdout.reader.take());
                drop(stderr.reader.take());
                if is_set(stop) {
                    child.kill_and_wait();
                } else {
                    drop(child);
                }
                let mut detail = err.to_string();
                for bytes in [&stdout.bytes, &stderr.bytes] {
                    if !bytes.is_empty() {
                        detail.push('\n');
                        detail.push_str(&String::from_utf8_lossy(bytes));
                    }
                }
                Err(detail)
            }
        }
    }

    #[cfg(test)]
    mod watched_tests {
        use super::*;

        fn watch(script: &str, limits: &Limits) -> (Ending, String, Vec<String>) {
            let mut command = Command::new("sh");
            command.args(["-c", script]);
            let mut lines = Vec::new();
            let (ending, errors) = watched(command, limits, |line| {
                lines.push(line.to_owned());
                line == "unit"
            })
            .expect("watch");
            (ending, errors, lines)
        }

        fn limits(silence: u64, unit: u64) -> Limits {
            Limits {
                silence: Duration::from_millis(silence),
                unit: Duration::from_millis(unit),
                memory: 200 << 20,
                mapped: 0,
            }
        }

        #[test]
        fn every_line_arrives_and_only_the_end_of_the_errors_is_kept() {
            let script = "echo one; seq 1 200000 >&2; echo two; exit 3";
            let (ending, errors, lines) = watch(script, &limits(20_000, 20_000));
            assert!(matches!(ending, Ending::Exited(status) if status.code() == Some(3)));
            assert_eq!(lines, ["one", "two"]);
            assert!(errors.len() <= 2 * MAX_STDERR && errors.ends_with("200000\n"));
        }

        #[test]
        fn a_process_is_killed_at_the_first_limit_it_reaches() {
            let start = Instant::now();
            let (ending, _, lines) = watch("echo one; sleep 60", &limits(300, 20_000));
            assert!(matches!(ending, Ending::Silent), "{ending:?}");
            assert_eq!(lines, ["one"]);
            let busy = "while :; do echo more; sleep 0.05; done";
            let (ending, ..) = watch(busy, &limits(20_000, 500));
            assert!(matches!(ending, Ending::UnitTooLong), "{ending:?}");
            assert!(start.elapsed() < Duration::from_secs(30));
        }

        #[test]
        fn a_new_unit_of_work_gets_its_own_time() {
            let script = "for i in 1 2 3 4 5 6; do echo unit; sleep 0.3; done";
            let (ending, _, lines) = watch(script, &limits(10_000, 1_200));
            assert!(matches!(ending, Ending::Exited(_)), "{ending:?}");
            assert_eq!(lines.len(), 6);
        }

        #[test]
        fn both_ways_to_read_the_memory_work() {
            // Written to, so that all of it is resident.
            let memory = std::hint::black_box(vec![1_u8; 64 << 20]);
            let own = std::process::id();
            assert!(resident_by_ps(own).expect("ps") >= 64 << 20);
            assert!(resident_memory(own, 0).expect("memory") >= 64 << 20);
            assert!(available_memory().expect("memory") >= 64 << 20);
            drop(memory);
        }

        #[test]
        fn a_process_that_fills_the_memory_is_killed() {
            // The shell itself, because coreutils differ in what they keep. It ends at 512 MB.
            let script = "x=0123456789abcdef; i=0; \
                while [ $i -lt 25 ]; do x=$x$x; i=$((i + 1)); done; sleep 60";
            let (ending, ..) = watch(script, &limits(60_000, 60_000));
            assert!(matches!(ending, Ending::TooMuchMemory), "{ending:?}");
        }
    }

    #[cfg(test)]
    mod tests {
        use super::{Command, handle_termination, signal_is_trappable, uninterrupted};
        use std::os::unix::process::ExitStatusExt as _;
        use std::time::Duration;
        use std::{env, fs, thread};

        #[test]
        fn a_signal_waits_for_the_end_of_a_write() {
            const PROBE: &str = "BLUFFPROOF_TEST_WRITE";
            if let Some(dir) = env::var_os(PROBE) {
                let staged = std::path::Path::new(&dir).join("staged");
                handle_termination().expect("install signal handler");
                uninterrupted(|| {
                    fs::write(&staged, "").expect("stage");
                    thread::sleep(Duration::from_millis(500));
                    fs::remove_file(&staged).expect("commit");
                });
                thread::sleep(Duration::from_secs(60));
                return;
            }

            let dir = tempfile::tempdir().expect("directory");
            let staged = dir.path().join("staged");
            let mut child = Command::new(env::current_exe().expect("test binary"))
                .args([
                    "--exact",
                    "verify::suite_process::unix::tests::a_signal_waits_for_the_end_of_a_write",
                ])
                .env(PROBE, dir.path())
                .stdout(super::Stdio::null())
                .spawn()
                .expect("run the write");
            while !staged.exists() {
                assert!(child.try_wait().expect("wait").is_none(), "it ended early");
                thread::sleep(Duration::from_millis(5));
            }
            super::kill_process(super::Pid::from_child(&child), super::Signal::TERM).expect("kill");
            let status = child.wait().expect("wait");
            assert_eq!(status.signal(), Some(super::SIGTERM), "{status}");
            assert!(!staged.exists());
        }

        #[test]
        fn respects_ignored_termination_signals() {
            const PROBE: &str = "BLUFFPROOF_TEST_IGNORED_SIGNALS";
            if env::var_os(PROBE).is_some() {
                handle_termination().expect("install suite signal handler");
                for signal in ["HUP", "INT"] {
                    assert!(!signal_is_trappable(signal).expect("probe ignored signal"));
                }
                return;
            }

            let output = Command::new("/bin/sh")
                .args(["-c", r#"trap '' HUP INT; exec "$@""#, "bluffproof-signals"])
                .arg(env::current_exe().expect("test binary"))
                .args([
                    "--exact",
                    "verify::suite_process::unix::tests::respects_ignored_termination_signals",
                ])
                .env(PROBE, "1")
                .output()
                .expect("run signal test with ignored dispositions");
            assert!(output.status.success(), "{output:?}");
            assert!(String::from_utf8_lossy(&output.stdout).contains("1 passed"));
        }
    }
}

/// Makes a signal that ends Bluffproof also end its suites and remove its temporary directories.
#[cfg_attr(not(unix), expect(clippy::unnecessary_wraps))]
pub(super) fn handle_termination() -> Result<(), String> {
    #[cfg(unix)]
    unix::handle_termination()?;
    Ok(())
}

#[cfg(unix)]
pub(super) use unix::uninterrupted;

/// Only Unix has the signal handler.
#[cfg(not(unix))]
pub(super) fn uninterrupted<T>(write: impl FnOnce() -> T) -> T {
    write()
}

pub(crate) fn output(cmd: Command, timeout: Duration) -> Result<Output, String> {
    #[cfg(unix)]
    return unix::output(cmd, timeout, "suite", None);
    #[cfg(not(unix))]
    {
        let _ = (cmd, timeout);
        Err("running parity suites requires a Unix host (use WSL on Windows)".into())
    }
}

/// Like `output`, but also kills the suite as soon as `stop` is set.
#[cfg(unix)]
pub(super) fn output_until(
    cmd: Command,
    timeout: Duration,
    stop: &AtomicBool,
) -> Result<Output, String> {
    unix::output(cmd, timeout, "suite", Some(stop))
}

/// Runs a Lean tool named `what` like a suite: in its own process group, which is killed on
/// timeout and soon after `stop` is set.
pub(super) fn tool_output(
    #[cfg_attr(unix, expect(unused_mut))] mut cmd: Command,
    timeout: Duration,
    what: &str,
    stop: Option<&AtomicBool>,
) -> Result<Output, String> {
    #[cfg(unix)]
    return unix::output(cmd, timeout, what, stop);
    #[cfg(not(unix))]
    {
        let _ = (timeout, stop);
        cmd.output()
            .map_err(|err| format!("failed spawning {what}: {err}"))
    }
}

/// The memory that new processes can use, in bytes, when the system says so.
pub(super) fn available_memory() -> Option<u64> {
    #[cfg(unix)]
    return unix::available_memory();
    #[cfg(not(unix))]
    None
}

/// Passes each line that `cmd` prints to `record`, which says whether a new unit of work begins.
/// Returns why the process ended and the end of its error output.
pub(super) fn watched(
    cmd: Command,
    limits: &Limits,
    record: impl FnMut(&str) -> bool,
) -> Result<(Ending, String), String> {
    #[cfg(unix)]
    return unix::watched(cmd, limits, record);
    #[cfg(not(unix))]
    {
        let _ = (cmd, limits, record);
        Err("this requires a Unix host (use WSL on Windows)".into())
    }
}
