use std::cell::RefCell;
use std::env;
use std::fs::{File, OpenOptions};
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError};
use std::sync::{Mutex, OnceLock, PoisonError};
use std::thread;
use std::time::Duration;

const PRIMARY_ORACLE_REL_PATH: &str = "formal/.lake/build/bin/bluffproof-oracle";
const LEGACY_ORACLE_REL_PATH: &str = "formal/.lake/build/bin/spec-oracle";
const ORACLE_READ_TIMEOUT: Duration = Duration::from_secs(30);

struct OracleProcess {
    child: Child,
    stdin: BufWriter<ChildStdin>,
    rx: Receiver<Result<String, String>>,
    healthy: bool,
}

/// Idle oracle processes checked back in when a `#[test]` thread finishes, so concurrent test
/// threads run their own oracle processes in parallel without spawning 70+ cold processes.
static ORACLE_POOL: Mutex<Vec<OracleProcess>> = Mutex::new(Vec::new());
static REPORT_FILE: OnceLock<Option<Mutex<File>>> = OnceLock::new();

struct ThreadOracle(Option<OracleProcess>);

impl ThreadOracle {
    fn checkout() -> OracleProcess {
        let pooled = ORACLE_POOL
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .pop();
        if let Some(mut oracle) = pooled
            && oracle.is_alive()
        {
            return oracle;
        }
        OracleProcess::spawn()
    }

    fn query(&mut self, raw_line: &str) -> String {
        let oracle = self.0.get_or_insert_with(Self::checkout);
        assert!(
            oracle.healthy,
            "Lean oracle process poisoned by earlier error"
        );
        oracle.send_raw_line(raw_line)
    }
}

impl Drop for ThreadOracle {
    fn drop(&mut self) {
        let Some(mut oracle) = self.0.take() else {
            return;
        };
        if oracle.is_alive()
            && let Ok(mut pool) = ORACLE_POOL.lock()
        {
            pool.push(oracle);
            return;
        }
        let _ = oracle.child.kill();
        let _ = oracle.child.wait();
    }
}

thread_local! {
    static THREAD_ORACLE: RefCell<ThreadOracle> = const { RefCell::new(ThreadOracle(None)) };
}

fn resolve_oracle_path() -> PathBuf {
    let from_env = env::var("BLUFFPROOF_ORACLE_BIN")
        .ok()
        .map(|val| val.trim().to_owned())
        .filter(|val| !val.is_empty())
        .or_else(|| {
            env::var("LEAN_ORACLE_BIN")
                .ok()
                .map(|val| val.trim().to_owned())
                .filter(|val| !val.is_empty())
        });
    let path = if let Some(val) = from_env {
        PathBuf::from(val)
    } else {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let primary = root.join(PRIMARY_ORACLE_REL_PATH);
        if primary.is_file() {
            primary
        } else {
            let legacy = root.join(LEGACY_ORACLE_REL_PATH);
            if legacy.is_file() { legacy } else { primary }
        }
    };
    assert!(
        path.is_file(),
        "Lean oracle binary not found at {}; build it with `cd formal && lake build bluffproof-oracle` or set BLUFFPROOF_ORACLE_BIN",
        path.display()
    );
    path
}

impl OracleProcess {
    fn spawn() -> Self {
        let path = resolve_oracle_path();
        let mut child = Command::new(&path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            // Inherit stderr so unexpected Lean diagnostics surface immediately instead of blocking a pipe.
            .stderr(Stdio::inherit())
            .spawn()
            .unwrap_or_else(|err| {
                panic!("failed to spawn Lean oracle at {}: {err}", path.display())
            });

        let stdin = BufWriter::new(
            child
                .stdin
                .take()
                .expect("piped stdin handle must exist on spawned Lean oracle"),
        );
        let stdout = child
            .stdout
            .take()
            .expect("piped stdout handle must exist on spawned Lean oracle");

        let (tx, rx) = mpsc::channel();
        thread::spawn(move || {
            let mut reader = BufReader::new(stdout);
            loop {
                let mut line = String::new();
                match reader.read_line(&mut line) {
                    Ok(0) => {
                        let _ = tx.send(Err(String::from("Lean oracle closed stdout (EOF)")));
                        break;
                    }
                    Ok(_) => {
                        if tx.send(Ok(line)).is_err() {
                            break;
                        }
                    }
                    Err(err) => {
                        let _ = tx.send(Err(format!(
                            "failed to read response line from Lean oracle: {err}"
                        )));
                        break;
                    }
                }
            }
        });

        Self {
            child,
            stdin,
            rx,
            healthy: true,
        }
    }

    fn is_alive(&mut self) -> bool {
        self.healthy && matches!(self.child.try_wait(), Ok(None))
    }

    fn read_reply_line(&mut self, request_line: &str) -> String {
        match self.rx.recv_timeout(ORACLE_READ_TIMEOUT) {
            Ok(Ok(line)) => line,
            Ok(Err(msg)) => {
                let status = self.child.try_wait();
                panic!("{msg} on input: {request_line}; status: {status:?}");
            }
            Err(RecvTimeoutError::Timeout) => {
                let _ = self.child.kill();
                let _ = self.child.wait();
                panic!(
                    "Lean oracle timed out after {}s waiting for response to: {request_line}",
                    ORACLE_READ_TIMEOUT.as_secs()
                );
            }
            Err(RecvTimeoutError::Disconnected) => {
                let status = self.child.try_wait();
                panic!(
                    "Lean oracle stdout reader disconnected on input: {request_line}; status: {status:?}"
                );
            }
        }
    }

    fn send_raw_line(&mut self, request_line: &str) -> String {
        self.healthy = false;
        if let Some(status) = self
            .child
            .try_wait()
            .expect("failed to poll Lean oracle child status")
        {
            panic!(
                "Lean oracle exited unexpectedly with status {status} before handling input: {request_line}"
            );
        }

        writeln!(self.stdin, "{request_line}").unwrap_or_else(|err| {
            panic!("failed to write request to Lean oracle: {err}; input: {request_line}")
        });
        self.stdin.flush().unwrap_or_else(|err| {
            panic!("failed to flush Lean oracle stdin: {err}; input: {request_line}")
        });

        let line = self.read_reply_line(request_line);
        self.healthy = true;
        line
    }
}

fn open_report_file() -> Option<Mutex<File>> {
    let path = env::var_os("BLUFFPROOF_PARITY_REPORT")?;
    let file = OpenOptions::new()
        .create(true)
        .append(true)
        .open(&path)
        .unwrap_or_else(|err| panic!("failed to open BLUFFPROOF_PARITY_REPORT: {err}"));
    Some(Mutex::new(file))
}

/// Records what the implementation returned for `raw_input`. `bluffproof verify` compares every
/// row with the oracle itself. Call this before asserting, so a mismatch is on record even when
/// the exit status of the test run is lost. Outside `verify` it does nothing.
pub(crate) fn report_comparison(slug: &str, raw_input: &str, actual_json: &str) {
    let Some(report) = REPORT_FILE.get_or_init(open_report_file) else {
        return;
    };
    // One unbuffered write_all per row to a persistent O_APPEND handle avoids open/close churn
    // while preventing row interleaving and surviving panics without losing buffered lines.
    let row = format!("{{\"spec\":\"{slug}\",\"input\":{raw_input},\"actual\":{actual_json}}}\n");
    report
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .write_all(row.as_bytes())
        .unwrap_or_else(|err| panic!("failed to append to BLUFFPROOF_PARITY_REPORT: {err}"));
}

pub(crate) fn query_raw_oracle(raw_line: &str) -> String {
    let raw_response = THREAD_ORACLE.with(|oracle| oracle.borrow_mut().query(raw_line));
    raw_response.trim_end_matches(['\r', '\n']).to_owned()
}
