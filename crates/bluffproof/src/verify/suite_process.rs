use std::process::{Command, Output};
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
    use rustix::process::{Pid, Signal, kill_process, kill_process_group};
    use signal_hook::consts::{SIGHUP, SIGINT, SIGTERM};
    use signal_hook::iterator::Signals;

    use crate::verify::temporary;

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

    struct RunningSuite(Option<Child>);

    impl RunningSuite {
        fn spawn(mut cmd: Command) -> io::Result<Self> {
            let mut groups = ACTIVE_GROUPS.lock().expect("suite process groups");
            let child = cmd.spawn()?;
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

    impl Drop for RunningSuite {
        fn drop(&mut self) {
            let Some(mut child) = self.0.take() else {
                return;
            };
            {
                let mut groups = ACTIVE_GROUPS.lock().expect("suite process groups");
                let group = Pid::from_child(&child);
                kill_suite(group);
                groups.retain(|&active| active != group);
            }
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
            let stdout_progress = stdout.read_chunk(&mut buffer)?;
            let stderr_progress = stderr.read_chunk(&mut buffer)?;
            // Keep the leader unreaped while a descendant still holds an output pipe.
            if stdout.reader.is_none()
                && stderr.reader.is_none()
                && let Some(status) = child.try_reap()?
            {
                return Ok(status);
            }
            if stop.is_some_and(|stop| stop.load(Ordering::Relaxed)) {
                return Err(io::Error::other(format!("{what} was stopped")));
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
        started: impl FnOnce(Pid),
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
        started(Pid::from_child(child.0.as_ref().expect("a new suite")));

        match wait(&mut child, &mut stdout, &mut stderr, timeout, what, stop) {
            Ok(status) => Ok(Output {
                status,
                stdout: stdout.bytes,
                stderr: stderr.bytes,
            }),
            Err(err) => {
                drop(stdout.reader.take());
                drop(stderr.reader.take());
                drop(child);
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

/// Makes a signal that ends Bluffproof also end its suites and remove its temporary directories.
#[cfg_attr(not(unix), expect(clippy::unnecessary_wraps))]
pub(super) fn handle_termination() -> Result<(), String> {
    #[cfg(unix)]
    unix::handle_termination()?;
    Ok(())
}

pub(crate) fn output(cmd: Command, timeout: Duration) -> Result<Output, String> {
    #[cfg(unix)]
    return unix::output(cmd, timeout, "suite", None, |_| {});
    #[cfg(not(unix))]
    {
        let _ = (cmd, timeout);
        Err("running parity suites requires a Unix host (use WSL on Windows)".into())
    }
}

/// Like `output`, but gives the process group of the suite to `started`, and also kills the suite
/// as soon as `stop` is set.
#[cfg(unix)]
pub(super) fn output_until(
    cmd: Command,
    timeout: Duration,
    stop: &std::sync::atomic::AtomicBool,
    started: impl FnOnce(rustix::process::Pid),
) -> Result<Output, String> {
    unix::output(cmd, timeout, "suite", Some(stop), started)
}

/// Runs a Lean tool named `what` like a suite: in its own process group, which is killed on
/// timeout.
pub(super) fn tool_output(
    #[cfg_attr(unix, expect(unused_mut))] mut cmd: Command,
    timeout: Duration,
    what: &str,
) -> Result<Output, String> {
    #[cfg(unix)]
    return unix::output(cmd, timeout, what, None, |_| {});
    #[cfg(not(unix))]
    {
        let _ = timeout;
        cmd.output()
            .map_err(|err| format!("failed spawning {what}: {err}"))
    }
}
