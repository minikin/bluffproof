//! Compares code that runs in another process with the oracle. `verify` listens on a Unix socket
//! while a suite runs. An adapter in the suite's own test runner connects, gets inputs, and sends
//! back what the code returns. Bluffproof chooses the inputs and compares the outputs, so the
//! adapter never sees what is expected.

mod plan;
mod session;
#[cfg(test)]
mod tests;
mod wire;

use std::collections::BTreeSet;
use std::hash::{BuildHasher as _, RandomState};
use std::io::ErrorKind;
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::{Mutex, OnceLock, PoisonError};
use std::time::Duration;
use std::{env, thread};

use rustix::process::{Pid, getpgid};
use serde_json::json;

use super::TempDirGuard;
use super::parity::{AdapterResults, ParityRequirements, TrustedOracle};
use super::suite_process;
use crate::gherkin::{FeatureSpec, harness};
use plan::{Plans, plan_all};
use session::{OUTLIVED, Session, Verdict};
use wire::{Connection, Hello, Limits, Lost, PROTOCOL, SuiteState};

pub(super) const SOCKET_VARIABLE: &str = "BLUFFPROOF_ADAPTER_SOCKET";
/// macOS allows 104 bytes with the final NUL, and Linux 108.
const MAX_SOCKET_PATH: usize = 100;
const ACCEPT_INTERVAL: Duration = Duration::from_millis(5);
/// More connections than any suite needs, so that a loop which connects forever ends.
const MAX_CONNECTIONS: usize = 4_096;

/// A socket in a directory that only this user can enter.
struct Listener {
    /// Removed at the end, with the socket.
    _directory: TempDirGuard,
    path: PathBuf,
    socket: UnixListener,
}

impl Listener {
    fn bind() -> Result<Self, String> {
        let temporary = std::path::absolute(env::temp_dir()).unwrap_or_else(|_| "/tmp".into());
        Self::bind_in(&temporary).or_else(|err| Self::bind_in(Path::new("/tmp")).map_err(|_| err))
    }

    fn bind_in(parent: &Path) -> Result<Self, String> {
        let name = RandomState::new().hash_one(std::process::id());
        let directory = parent.join(format!("bp-{name:016x}"));
        let path = directory.join("s");
        if path.as_os_str().len() > MAX_SOCKET_PATH {
            return Err(format!(
                "the path {} is too long for a socket; set TMPDIR to a shorter directory",
                path.display()
            ));
        }
        let failed = |err| format!("cannot listen on {}: {err}", path.display());
        let directory = TempDirGuard::at(directory).map_err(failed)?;
        let socket = UnixListener::bind(&path).map_err(failed)?;
        socket.set_nonblocking(true).map_err(failed)?;
        Ok(Self {
            _directory: directory,
            path,
            socket,
        })
    }
}

/// Compares the features of one suite with the adapters that connect while it runs.
pub(super) struct Adapters<'r, 'a> {
    pub(super) requirements: &'r ParityRequirements<'a>,
    pub(super) oracle: &'r TrustedOracle,
    /// The value of `BLUFFPROOF_PARITY_SEED`.
    pub(super) seed: Option<&'r str>,
    /// Prepares the inputs while the suite still builds. That saves time when an adapter is sure
    /// to come.
    pub(super) eager: bool,
}

impl Adapters<'_, '_> {
    pub(super) fn run(
        &self,
        cmd: Command,
        timeout: Duration,
    ) -> (Result<Output, String>, AdapterResults) {
        self.run_with(cmd, timeout, Limits::default())
    }

    fn run_with(
        &self,
        mut cmd: Command,
        timeout: Duration,
        limits: Limits,
    ) -> (Result<Output, String>, AdapterResults) {
        // A verify that runs inside a suite of another one must not hand on the outer socket.
        cmd.env_remove(SOCKET_VARIABLE);
        if self.requirements.targets.is_empty() {
            let output = suite_process::output(cmd, timeout);
            return (output, AdapterResults::default());
        }
        let listener = match Listener::bind() {
            Ok(listener) => listener,
            Err(err) => {
                let results = AdapterResults {
                    unavailable: Some(err),
                    ..AdapterResults::default()
                };
                return (suite_process::output(cmd, timeout), results);
            }
        };
        cmd.env(SOCKET_VARIABLE, &listener.path);
        let host = Host {
            suite: self,
            state: SuiteState::new(limits, timeout),
            plans: OnceLock::new(),
            others: OnceLock::new(),
            claimed: Mutex::default(),
            results: Mutex::default(),
        };
        let output = thread::scope(|scope| {
            if self.eager {
                scope.spawn(|| host.plans(true));
            }
            scope.spawn(|| host.accept(&listener.socket, scope));
            let output = suite_process::output_until(cmd, timeout, &host.state.stop, |group| {
                let _ = host.state.group.set(group);
            });
            host.state.end();
            output
        });
        let results = host.results.into_inner();
        (output, results.unwrap_or_else(PoisonError::into_inner))
    }
}

const GONE: &str = "it closed the connection before `verify` could see which process it belongs to";

/// Why the process at the other end does not belong to the running suite. Every program of this
/// user can open the socket, also one that an earlier suite left behind.
fn stranger(stream: &UnixStream, group: Pid) -> Option<String> {
    // macOS forgets the process as soon as it closes the connection.
    let Some(peer) = peer_process(stream) else {
        return Some(GONE.into());
    };
    match getpgid(Some(peer)) {
        Ok(found) if found == group => None,
        Ok(found) => Some(format!(
            "process {peer} runs in the process group {found}, not in the group {group} of this suite. Only a process that the command of the suite started can answer, and it must stay in the suite's process group: do not start it with setsid or as a daemon."
        )),
        Err(_) => Some(GONE.into()),
    }
}

#[cfg(any(target_os = "linux", target_os = "android"))]
fn peer_process(stream: &UnixStream) -> Option<Pid> {
    use nix::sys::socket::{getsockopt, sockopt::PeerCredentials};
    let credentials = getsockopt(stream, PeerCredentials).ok()?;
    Pid::from_raw(credentials.pid())
}

#[cfg(target_vendor = "apple")]
fn peer_process(stream: &UnixStream) -> Option<Pid> {
    use nix::sys::socket::{getsockopt, sockopt::LocalPeerPid};
    Pid::from_raw(getsockopt(stream, LocalPeerPid).ok()?)
}

/// Bluffproof supports only Linux and macOS, so an adapter is refused elsewhere.
#[cfg(not(any(target_os = "linux", target_os = "android", target_vendor = "apple")))]
fn peer_process(_: &UnixStream) -> Option<Pid> {
    None
}

/// What the connections of one suite share.
struct Host<'r, 'a> {
    suite: &'r Adapters<'r, 'a>,
    state: SuiteState,
    /// The inputs of the features with a generated adapter.
    plans: OnceLock<Result<Plans<'a>, String>>,
    /// The inputs of the rest, for adapters that a project wrote itself.
    others: OnceLock<Result<Plans<'a>, String>>,
    claimed: Mutex<BTreeSet<String>>,
    results: Mutex<AdapterResults>,
}

impl<'a> Host<'_, 'a> {
    fn plans(&self, generated: bool) -> &Result<Plans<'a>, String> {
        let suite = self.suite;
        let plans = if generated { &self.plans } else { &self.others };
        plans.get_or_init(|| {
            let targets = suite.requirements.targets.iter().copied();
            let targets = targets.filter(|feature| self.has_generated(feature) == generated);
            plan_all(targets, suite.requirements, suite.oracle, suite.seed)
        })
    }

    fn has_generated(&self, feature: &FeatureSpec) -> bool {
        harness::adapter_directory(&self.suite.oracle.cwd, feature).is_some()
    }

    /// Serves connections until the suite has ended and none is left.
    fn accept<'scope>(
        &'scope self,
        socket: &'scope UnixListener,
        scope: &'scope thread::Scope<'scope, '_>,
    ) {
        for _ in 0..MAX_CONNECTIONS {
            let stream = loop {
                // Looked at first, so a connection made just before the end is still served.
                let ended = self.state.has_ended();
                match socket.accept() {
                    Ok((stream, _)) => break stream,
                    Err(err) if err.kind() == ErrorKind::WouldBlock && ended => return,
                    Err(err) if err.kind() == ErrorKind::Interrupted => {}
                    Err(_) if ended => return,
                    Err(_) => thread::sleep(ACCEPT_INTERVAL),
                }
            };
            scope.spawn(move || self.serve(stream));
        }
        self.problem(format!(
            "the suite connected to {SOCKET_VARIABLE} more than {MAX_CONNECTIONS} times"
        ));
    }

    fn change(&self, change: impl FnOnce(&mut AdapterResults)) {
        change(&mut self.results.lock().unwrap_or_else(PoisonError::into_inner));
    }

    fn problem(&self, problem: String) {
        self.change(|results| results.problems.push(problem));
    }

    fn serve(&self, stream: UnixStream) {
        // The suite can connect before `verify` has noted its process group.
        let group = loop {
            match self.state.group.get() {
                Some(&group) => break group,
                None if self.state.has_ended() => return,
                None => thread::sleep(Duration::from_millis(1)),
            }
        };
        let stranger = stranger(&stream, group);
        match Connection::new(stream, &self.state) {
            Ok(connection) => self.greet(connection, stranger),
            Err(err) => self.problem(format!("cannot use the connection of an adapter: {err}")),
        }
    }

    fn greet(&self, mut connection: Connection<'_>, stranger: Option<String>) {
        if let Some(problem) = stranger {
            self.refuse(&mut connection, &problem);
            return self.problem(format!("a connection was refused: {problem}"));
        }
        let hello = match connection.read_line(self.state.limits.hello) {
            Ok(line) => Hello::parse(&line),
            Err(Lost::Killed) => return,
            Err(Lost::Closed) => Err("it closed the connection before its first message".into()),
            Err(Lost::Silent) => Err(format!(
                "it sent no first message within {:?}",
                self.state.limits.hello
            )),
            Err(Lost::Outlived) => Err(OUTLIVED.into()),
            Err(Lost::Invalid(problem)) => Err(problem),
        };
        let hello = match hello {
            Ok(hello) => hello,
            Err(problem) => {
                self.refuse(&mut connection, &problem);
                return self.problem(format!("an adapter connected and was refused: {problem}"));
            }
        };
        let targets = &self.suite.requirements.targets;
        let Some(feature) = targets.iter().find(|feature| feature.slug == hello.spec) else {
            // `--spec` leaves features out, but the suite still runs their tests.
            let message = format!("this run of verify does not compare spec {:?}", hello.spec);
            let message = json!({"type": "skip", "message": message}).to_string();
            let _ = connection.send(&message, self.state.limits.answer);
            return self.change(|results| results.skipped.push(hello.spec));
        };
        if let Err(problem) = self.admit(&hello, &harness::schema_hash(feature)) {
            self.refuse(&mut connection, &problem);
            return self.problem(format!(
                "the {} adapter of spec {:?} was refused: {problem}",
                hello.adapter, hello.spec
            ));
        }
        self.compare(connection, &hello, self.has_generated(feature));
    }

    fn refuse(&self, connection: &mut Connection<'_>, problem: &str) {
        let message = json!({"type": "refuse", "message": problem}).to_string();
        let _ = connection.send(&message, self.state.limits.answer);
    }

    fn admit(&self, hello: &Hello, schema: &str) -> Result<(), String> {
        if hello.schema != schema {
            return Err(format!(
                "it was made for other fields than the feature has now. Run `bluffproof compile` to update a generated adapter. One you wrote yourself has to send the schema {schema:?}."
            ));
        }
        let mut claimed = self.claimed.lock().unwrap_or_else(PoisonError::into_inner);
        if claimed.insert(hello.spec.clone()) {
            return Ok(());
        }
        Err(
            "another connection already answers for this spec. Run each adapter once per suite."
                .into(),
        )
    }

    fn compare(&self, mut connection: Connection<'_>, hello: &Hello, generated: bool) {
        let welcome = json!({"type": "welcome", "protocol": PROTOCOL}).to_string();
        // A connection that is gone shows with the first input.
        let _ = connection.send(&welcome, self.state.limits.answer);
        let plan = match self.plans(generated) {
            Ok(plans) => &plans[hello.spec.as_str()],
            Err(err) => {
                let message = json!({"type": "done", "passed": false, "message": err}).to_string();
                let _ = connection.send(&message, self.state.limits.answer);
                return self.change(|results| {
                    // Every connection meets the same error.
                    if !results.problems.contains(err) {
                        results.problems.push(err.clone());
                    }
                });
            }
        };
        let session = Session::new(
            connection,
            &self.state,
            self.suite.oracle,
            plan,
            &hello.adapter,
        );
        let verdict = session.run();
        self.change(|results| match verdict {
            Verdict::Passed(evidence) => {
                results.passed.insert(hello.spec.clone(), evidence);
            }
            Verdict::Counterexample { input, detail } => {
                let input = input.map(|input| (hello.spec.clone(), input));
                results.failing.extend(input);
                results.problems.push(detail);
            }
            Verdict::Broken(problem) => results.problems.push(problem),
            Verdict::Killed => {}
        });
    }
}
