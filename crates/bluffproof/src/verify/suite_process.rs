use std::process::{Command, Output};
use std::sync::atomic::AtomicBool;
use std::time::Duration;

#[cfg(unix)]
mod unix {
    use std::io::{self, ErrorKind, PipeReader, PipeWriter, Read};
    use std::os::unix::process::CommandExt;
    use std::process::{Child, Command, ExitStatus, Output, Stdio};
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::sync::{Mutex, OnceLock};
    use std::thread;
    use std::time::{Duration, Instant};

    use rustix::fs::{OFlags, fcntl_getfl, fcntl_setfl};
    use rustix::process::{Pid, Signal, kill_process, kill_process_group, test_kill_process_group};
    use signal_hook::consts::{SIGHUP, SIGINT, SIGTERM};
    use signal_hook::iterator::Signals;

    static ACTIVE_GROUPS: Mutex<Vec<Pid>> = Mutex::new(Vec::new());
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

    fn handle_termination() -> Result<(), String> {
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
                            let _ = signal_hook::low_level::emulate_default_handler(signal);
                        }
                    })?;
                Ok(())
            })
            .as_ref()
            .map_err(|err| format!("cannot handle suite termination signals: {err}"))
            .copied()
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
            if !stdout_progress && !stderr_progress {
                thread::sleep(remaining.min(Duration::from_millis(10)));
            }
        }
        Err(io::Error::new(
            ErrorKind::TimedOut,
            format!("{what} timed out ({}s limit)", timeout.as_secs()),
        ))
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
    mod tests {
        use super::{Command, handle_termination, signal_is_trappable};
        use std::env;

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

pub(crate) fn output(cmd: Command, timeout: Duration) -> Result<Output, String> {
    #[cfg(unix)]
    return unix::output(cmd, timeout, "suite", None);
    #[cfg(not(unix))]
    {
        let _ = (cmd, timeout);
        Err("running parity suites requires a Unix host (use WSL on Windows)".into())
    }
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
