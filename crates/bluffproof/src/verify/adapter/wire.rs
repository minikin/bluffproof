//! The connection to an adapter: one JSON message per line, with a limit on the size and the time
//! of each. docs/reference/adapter-protocol.md describes the messages.

use std::io::{ErrorKind, Read, Write};
use std::os::unix::net::UnixStream;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use serde_json::Value;

use crate::gherkin::parse_unique_json;

pub(super) const PROTOCOL: u64 = 1;
/// The longest line either side may send.
pub(super) const MAX_LINE: usize = 8 * 1024 * 1024;
/// How often a waiting connection looks at what happened to the suite.
const TICK: Duration = Duration::from_millis(50);
const MAX_PANIC_CHARS: usize = 2_000;
/// The key with which `serde_json` marks a number that keeps its digits.
const NUMBER_KEY: &str = "$serde_json::private";

/// How long an adapter may take.
#[derive(Clone, Copy)]
pub(super) struct Limits {
    pub(super) hello: Duration,
    pub(super) answer: Duration,
    /// How long a connection may stay open after the suite has ended.
    pub(super) grace: Duration,
}

impl Default for Limits {
    fn default() -> Self {
        // A busy computer can stand still for more than 10 seconds, and correct code must not fail
        // for that.
        let limit = Duration::from_secs(30);
        Self {
            hello: limit,
            answer: limit,
            grace: Duration::from_secs(1),
        }
    }
}

/// What connections need to know about the suite that opened them.
pub(super) struct SuiteState {
    pub(super) limits: Limits,
    /// Set to end the suite before its time, because an adapter does not answer.
    pub(super) stop: AtomicBool,
    /// When the suite is killed.
    pub(super) deadline: Instant,
    ended: OnceLock<Instant>,
}

impl SuiteState {
    pub(super) fn new(limits: Limits, timeout: Duration) -> Self {
        let now = Instant::now();
        Self {
            limits,
            stop: AtomicBool::new(false),
            deadline: now.checked_add(timeout).unwrap_or(now),
            ended: OnceLock::new(),
        }
    }

    pub(super) fn end(&self) {
        let _ = self.ended.set(Instant::now());
    }

    pub(super) fn has_ended(&self) -> bool {
        self.ended.get().is_some()
    }

    /// Whether Bluffproof itself ended the suite, so a lost connection says nothing about the code.
    fn was_killed(&self) -> bool {
        self.stop.load(Ordering::Relaxed) || Instant::now() >= self.deadline
    }

    fn outlived(&self) -> bool {
        let ended = self.ended.get();
        ended.is_some_and(|ended| ended.elapsed() > self.limits.grace)
    }
}

/// Why no message arrived.
#[derive(Debug, PartialEq, Eq)]
pub(super) enum Lost {
    /// The other side closed the connection or its process ended.
    Closed,
    /// Bluffproof killed the suite for another reason.
    Killed,
    /// The time for the message is over.
    Silent,
    /// The suite ended, but a process it started still holds the connection.
    Outlived,
    /// The message breaks the protocol.
    Invalid(String),
}

pub(super) struct Connection<'a> {
    stream: UnixStream,
    received: Vec<u8>,
    state: &'a SuiteState,
}

impl<'a> Connection<'a> {
    pub(super) fn new(stream: UnixStream, state: &'a SuiteState) -> std::io::Result<Self> {
        // On macOS an accepted connection does not block, like the listener.
        stream.set_nonblocking(false)?;
        for limited in [
            stream.set_read_timeout(Some(TICK)),
            stream.set_write_timeout(Some(TICK)),
        ] {
            // macOS refuses a limit once the other side has closed the connection. Nothing blocks
            // then: reading returns what was sent and the end, and writing fails.
            limited.or_else(|err| match err.kind() {
                ErrorKind::InvalidInput => Ok(()),
                _ => Err(err),
            })?;
        }
        Ok(Self {
            stream,
            received: Vec::new(),
            state,
        })
    }

    /// The next line. The limit is for the whole line, so sending it slowly does not help.
    pub(super) fn read_line(&mut self, limit: Duration) -> Result<String, Lost> {
        let start = Instant::now();
        let mut searched = 0;
        loop {
            if let Some(end) = self.received[searched..].iter().position(|&b| b == b'\n') {
                let rest = self.received.split_off(searched + end + 1);
                let mut line = std::mem::replace(&mut self.received, rest);
                line.pop();
                return String::from_utf8(line)
                    .map_err(|_| Lost::Invalid("a message is not valid UTF-8".into()));
            }
            searched = self.received.len();
            if searched > MAX_LINE {
                return Err(Lost::Invalid(format!(
                    "a message is longer than {MAX_LINE} bytes"
                )));
            }
            if !self.receive() {
                return Err(self.closed());
            }
            self.check_time(start, limit)?;
        }
    }

    /// Waits until the other side closes the connection. Anything it still sends is an error.
    pub(super) fn read_end(&mut self) -> Result<(), Lost> {
        let start = Instant::now();
        while self.received.is_empty() {
            if !self.receive() {
                return Ok(());
            }
            self.check_time(start, Duration::MAX)?;
        }
        Err(Lost::Invalid("a message came after the last answer".into()))
    }

    /// Reads what is there. `false` means that the connection is closed.
    fn receive(&mut self) -> bool {
        let mut chunk = [0; 16 * 1024];
        match self.stream.read(&mut chunk) {
            Ok(0) => false,
            Ok(count) => {
                self.received.extend_from_slice(&chunk[..count]);
                true
            }
            Err(err) => is_wait(&err),
        }
    }

    pub(super) fn send(&mut self, message: &str, limit: Duration) -> Result<(), Lost> {
        let start = Instant::now();
        let line = format!("{message}\n");
        let mut rest = line.as_bytes();
        while !rest.is_empty() {
            match self.stream.write(rest) {
                Ok(count) => rest = &rest[count..],
                Err(err) if is_wait(&err) => {}
                Err(_) => return Err(self.closed()),
            }
            self.check_time(start, limit)?;
        }
        Ok(())
    }

    fn closed(&self) -> Lost {
        if self.state.was_killed() {
            Lost::Killed
        } else {
            Lost::Closed
        }
    }

    fn check_time(&self, start: Instant, limit: Duration) -> Result<(), Lost> {
        if self.state.outlived() {
            return Err(Lost::Outlived);
        }
        if start.elapsed() > limit {
            return Err(Lost::Silent);
        }
        Ok(())
    }
}

fn is_wait(err: &std::io::Error) -> bool {
    matches!(
        err.kind(),
        ErrorKind::WouldBlock | ErrorKind::TimedOut | ErrorKind::Interrupted
    )
}

/// The first message of an adapter.
#[derive(Debug)]
pub(super) struct Hello {
    pub(super) adapter: String,
    pub(super) spec: String,
    pub(super) schema: String,
}

/// What an adapter made of one input.
#[derive(Debug)]
pub(super) enum Answer {
    Output(Value),
    Panicked(String),
}

/// Whether a string in `line` holds the reserved key, also when escapes hide it.
fn names_a_number(line: &str) -> bool {
    if !line.contains('\\') {
        return line.contains(NUMBER_KEY);
    }
    let mut rest = line;
    while let Some(start) = rest.find('"') {
        // A string that cannot be read makes the whole message invalid.
        let mut strings = serde_json::Deserializer::from_str(&rest[start..]).into_iter::<String>();
        let Some(Ok(text)) = strings.next() else {
            return false;
        };
        if text.contains(NUMBER_KEY) {
            return true;
        }
        rest = &rest[start + strings.byte_offset()..];
    }
    false
}

fn parse(line: &str) -> Result<Value, String> {
    if names_a_number(line) {
        return Err("a message uses a reserved key".into());
    }
    let message = parse_unique_json(line).map_err(|err| format!("a message is not JSON: {err}"))?;
    if message.is_object() {
        Ok(message)
    } else {
        Err("a message is not a JSON object".into())
    }
}

fn text(message: &Value, key: &str) -> Result<String, String> {
    let text = message[key].as_str().map(str::to_owned);
    text.ok_or_else(|| format!("the message has no string {key:?}"))
}

/// Whether `name` can stand in reports as the name of an adapter.
fn is_adapter_name(name: &str) -> bool {
    let valid = |byte: u8| byte.is_ascii_lowercase() || byte.is_ascii_digit() || byte == b'-';
    (1..=32).contains(&name.len()) && name.bytes().all(valid)
}

impl Hello {
    /// `token` is the one that the running suite got.
    pub(super) fn parse(line: &str, token: &str) -> Result<Self, String> {
        let message = parse(line)?;
        if message["type"] != "hello" {
            return Err("the first message must have the type \"hello\"".into());
        }
        if message["token"] != token {
            return Err(
                "its \"token\" is not the one of this suite. An adapter has to send the value of BLUFFPROOF_ADAPTER_TOKEN: run `bluffproof compile` to update a generated one. If yours sends it, a program that another suite left behind has connected. End every process that a test starts."
                    .into(),
            );
        }
        let versions = message["protocols"].as_array();
        if !versions.is_some_and(|list| list.iter().any(|v| v.as_u64() == Some(PROTOCOL))) {
            return Err(format!(
                "this bluffproof speaks version {PROTOCOL} of the adapter protocol, and the adapter does not list it in \"protocols\". Run `bluffproof compile` to update a generated adapter, or update bluffproof."
            ));
        }
        let hello = Self {
            adapter: text(&message, "adapter")?,
            spec: text(&message, "spec")?,
            schema: text(&message, "schema")?,
        };
        if !is_adapter_name(&hello.adapter) {
            return Err(
                "\"adapter\" must be 1 to 32 lowercase letters, digits or hyphens, such as \"go\""
                    .into(),
            );
        }
        Ok(hello)
    }
}

impl Answer {
    pub(super) fn parse(line: &str, id: u64) -> Result<Self, String> {
        let mut message = parse(line)?;
        let kind = text(&message, "type")?;
        if kind != "result" && kind != "panic" {
            return Err(format!("unknown message type {kind:?}"));
        }
        if message["id"].as_u64() != Some(id) {
            return Err(format!(
                "an answer has the id {}, but the case that waits has {id}. Send exactly one answer for each case.",
                message["id"]
            ));
        }
        if kind == "panic" {
            let words: Vec<_> = message["message"]
                .as_str()
                .ok_or("a \"panic\" message has no string \"message\"")?
                .split_whitespace()
                .collect();
            let words = words.join(" ");
            return Ok(Self::Panicked(
                words.chars().take(MAX_PANIC_CHARS).collect(),
            ));
        }
        let output = message.get_mut("output").map(Value::take);
        output
            .map(Self::Output)
            .ok_or_else(|| "a \"result\" message has no \"output\"".into())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_hello_is_read_strictly_and_says_what_to_correct() {
        let hello = |text: &str| Hello::parse(text, "t0k");
        let good = r#"{"type":"hello","token":"t0k","protocols":[1,7],"adapter":"go","spec":"01-a","schema":"x","later":1}"#;
        let read = hello(good).expect("hello");
        assert_eq!((read.adapter.as_str(), read.spec.as_str()), ("go", "01-a"));
        for (from, to, problem) in [
            ("\"hello\"", "\"result\"", "must have the type"),
            ("t0k", "t0", "BLUFFPROOF_ADAPTER_TOKEN"),
            ("\"token\":\"t0k\",", "", "BLUFFPROOF_ADAPTER_TOKEN"),
            ("[1,7]", "[2]", "speaks version 1"),
            ("[1,7]", "1", "speaks version 1"),
            ("\"go\"", "\"Go!\"", "lowercase letters"),
            ("\"go\"", "\"\"", "lowercase letters"),
            ("\"spec\":\"01-a\"", "\"spec\":1", "no string \"spec\""),
            (",\"schema\":\"x\"", "", "no string \"schema\""),
            ("\"later\"", "\"spec\"", "duplicate"),
            ("}", "", "not JSON"),
        ] {
            let err = hello(&good.replacen(from, to, 1)).expect_err(problem);
            assert!(err.contains(problem), "{err}");
        }
        assert!(hello("[]").is_err());
    }

    #[test]
    fn an_answer_must_belong_to_the_case() {
        assert!(matches!(
            Answer::parse(r#"{"type":"result","id":7,"output":{"a":1}}"#, 7),
            Ok(Answer::Output(_))
        ));
        assert!(matches!(
            Answer::parse("{\"type\":\"panic\",\"id\":7,\"message\":\"a\\n\\u001b b\"}", 7),
            Ok(Answer::Panicked(text)) if !text.contains('\n')
        ));
        for (line, problem) in [
            (r#"{"type":"result","id":8,"output":{}}"#, "has the id 8"),
            (r#"{"type":"result","id":"7","output":{}}"#, "has the id"),
            (r#"{"type":"result","id":7.0,"output":{}}"#, "has the id"),
            (r#"{"type":"result","output":{}}"#, "has the id null"),
            (r#"{"type":"result","id":7}"#, "no \"output\""),
            (r#"{"type":"panic","id":7}"#, "no string \"message\""),
            (r#"{"type":"done","id":7}"#, "unknown message type"),
            (
                r#"{"type":"result","id":7,"id":7,"output":{}}"#,
                "duplicate",
            ),
            (
                r#"{"type":"result","id":7,"output":{"a":1,"a":2}}"#,
                "duplicate",
            ),
            (
                r#"{"type":"result","id":7,"output":{"$serde_json::private::Number":"1"}}"#,
                "reserved key",
            ),
            (
                r#"{"type":"result","id":7,"output":{"$serde_json\u003a:private::Number":"5"}}"#,
                "reserved key",
            ),
            (
                r#"{"type":"result","id":7,"output":{"a":"\"{\\","b":{"\u0024serde_json::private::Number":"5"}}}"#,
                "reserved key",
            ),
        ] {
            let err = Answer::parse(line, 7).expect_err(line);
            assert!(err.contains(problem), "{line}: {err}");
        }
    }

    #[test]
    fn a_line_has_one_time_limit_however_slowly_it_arrives() {
        let (stream, mut other) = UnixStream::pair().expect("pair");
        let state = SuiteState::new(Limits::default(), Duration::from_secs(60));
        let mut connection = Connection::new(stream, &state).expect("connection");
        let sender = std::thread::spawn(move || {
            while other.write_all(b"x").is_ok() {
                std::thread::sleep(Duration::from_millis(20));
            }
        });
        let start = Instant::now();
        let limit = Duration::from_millis(300);
        assert_eq!(connection.read_line(limit), Err(Lost::Silent));
        assert!(start.elapsed() < Duration::from_secs(10));
        drop(connection);
        sender.join().expect("sender");
    }

    #[test]
    fn an_endless_line_and_a_side_that_does_not_read_are_bounded() {
        let (stream, mut other) = UnixStream::pair().expect("pair");
        let state = SuiteState::new(Limits::default(), Duration::from_secs(60));
        let mut connection = Connection::new(stream, &state).expect("connection");
        let block = "x".repeat(MAX_LINE);
        let limit = Duration::from_millis(200);
        assert_eq!(connection.send(&block, limit), Err(Lost::Silent));
        let sender = std::thread::spawn(move || while other.write_all(&[b'x'; 4096]).is_ok() {});
        let ended = connection.read_line(Duration::from_secs(60));
        assert!(matches!(ended, Err(Lost::Invalid(text)) if text.contains("longer than")));
        assert!(connection.received.len() < MAX_LINE + 65_536);
        drop(connection);
        sender.join().expect("sender");
    }
}
