use std::process::{Command, Output};
use std::time::Duration;

#[cfg(unix)]
mod unix {
    use std::io::{self, ErrorKind, PipeReader, PipeWriter, Read};
    use std::os::unix::process::CommandExt;
    use std::process::{Child, Command, ExitStatus, Output, Stdio};
    use std::sync::{Mutex, OnceLock};
    use std::thread;
    use std::time::{Duration, Instant};

    use rustix::fs::{OFlags, fcntl_getfl, fcntl_setfl};
    use rustix::process::{Pid, Signal, kill_process_group};
    use signal_hook::consts::{SIGHUP, SIGINT, SIGTERM};
    use signal_hook::iterator::Signals;

    static ACTIVE_GROUPS: Mutex<Vec<Pid>> = Mutex::new(Vec::new());
    static SIGNAL_HANDLER: OnceLock<io::Result<()>> = OnceLock::new();

    fn handle_termination() -> Result<(), String> {
        SIGNAL_HANDLER
            .get_or_init(|| {
                let mut signals = Signals::new([SIGHUP, SIGINT, SIGTERM])?;
                thread::Builder::new()
                    .name("bluffproof-signals".into())
                    .spawn(move || {
                        for signal in signals.forever() {
                            // Suites run outside the foreground group and do not receive Ctrl-C.
                            let groups = ACTIVE_GROUPS.lock().expect("suite process groups");
                            for &group in groups.iter() {
                                let _ = kill_process_group(group, Signal::KILL);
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

    fn spawn(cmd: &mut Command) -> io::Result<Child> {
        let mut groups = ACTIVE_GROUPS.lock().expect("suite process groups");
        let child = cmd.spawn()?;
        groups.push(Pid::from_child(&child));
        Ok(child)
    }

    fn try_reap(child: &mut Child) -> io::Result<Option<ExitStatus>> {
        let mut groups = ACTIVE_GROUPS.lock().expect("suite process groups");
        let status = child.try_wait()?;
        if status.is_some() {
            let group = Pid::from_child(child);
            groups.retain(|&active| active != group);
        }
        Ok(status)
    }

    fn stop(child: &mut Child) {
        let mut groups = ACTIVE_GROUPS.lock().expect("suite process groups");
        let group = Pid::from_child(child);
        if kill_process_group(group, Signal::KILL).is_err() {
            let _ = child.kill();
        }
        groups.retain(|&active| active != group);
        drop(groups);

        let start = Instant::now();
        while start.elapsed() < Duration::from_millis(100) {
            if !matches!(child.try_wait(), Ok(None)) {
                break;
            }
            thread::sleep(Duration::from_millis(5));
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
        child: &mut Child,
        stdout: &mut Stream,
        stderr: &mut Stream,
        timeout: Duration,
    ) -> io::Result<ExitStatus> {
        let start = Instant::now();
        let mut buffer = [0; 8192];
        while let Some(remaining) = timeout.checked_sub(start.elapsed()) {
            let stdout_progress = stdout.read_chunk(&mut buffer)?;
            let stderr_progress = stderr.read_chunk(&mut buffer)?;
            // Keep the leader unreaped while a descendant still holds an output pipe.
            if stdout.reader.is_none()
                && stderr.reader.is_none()
                && let Some(status) = try_reap(child)?
            {
                return Ok(status);
            }
            if !stdout_progress && !stderr_progress {
                thread::sleep(remaining.min(Duration::from_millis(10)));
            }
        }
        Err(io::Error::new(
            ErrorKind::TimedOut,
            format!("suite timed out ({}s limit)", timeout.as_secs()),
        ))
    }

    pub(super) fn output(cmd: &mut Command, timeout: Duration) -> Result<Output, String> {
        let (mut stdout, stdout_writer) = Stream::pipe().map_err(|err| err.to_string())?;
        let (mut stderr, stderr_writer) = Stream::pipe().map_err(|err| err.to_string())?;
        handle_termination()?;
        cmd.process_group(0)
            .stdin(Stdio::null())
            .stdout(stdout_writer)
            .stderr(stderr_writer);
        let child = spawn(cmd);
        // Command retains copies of the writers after spawn, so close them before reading.
        cmd.stdout(Stdio::null()).stderr(Stdio::null());
        let mut child = child.map_err(|err| format!("failed spawning suite: {err}"))?;

        match wait(&mut child, &mut stdout, &mut stderr, timeout) {
            Ok(status) => Ok(Output {
                status,
                stdout: stdout.bytes,
                stderr: stderr.bytes,
            }),
            Err(err) => {
                stop(&mut child);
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
}

pub(super) fn output(cmd: &mut Command, timeout: Duration) -> Result<Output, String> {
    #[cfg(unix)]
    return unix::output(cmd, timeout);
    #[cfg(not(unix))]
    {
        let _ = (cmd, timeout);
        Err("running parity suites requires a Unix host (use WSL on Windows)".into())
    }
}
