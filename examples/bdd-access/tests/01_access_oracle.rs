// BEGIN GENERATED PARITY HARNESS
#[rustfmt::skip]
use std::collections::BTreeMap;
#[rustfmt::skip]
use std::fmt::Write as _;
#[rustfmt::skip]
use std::io::{self, BufRead, BufReader, Write as _};
#[rustfmt::skip]
use std::panic::{AssertUnwindSafe, catch_unwind};
#[rustfmt::skip]
use std::process::{Child, Command, Stdio};
#[rustfmt::skip]
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, SyncSender};
#[rustfmt::skip]
use std::time::{Duration, Instant};

#[rustfmt::skip]
const SLUG: &str = "01-access";
#[rustfmt::skip]
const MAX_SAFE_INT: u64 = 9_007_199_254_740_991;
#[rustfmt::skip]
const TIMEOUT: Duration = Duration::from_secs(30);
#[rustfmt::skip]
const SCHEMA: Shape = Shape::Object(&[("confirmed", Shape::Bool),("scope", Shape::Enum(&["read", "write", "admin"])),]);
#[rustfmt::skip]
const CELLS: &[&str] = &[
    "{\"confirmed\":false,\"scope\":\"read\"}",
    "{\"confirmed\":false,\"scope\":\"write\"}",
    "{\"confirmed\":false,\"scope\":\"admin\"}",
    "{\"confirmed\":true,\"scope\":\"read\"}",
    "{\"confirmed\":true,\"scope\":\"write\"}",
    "{\"confirmed\":true,\"scope\":\"admin\"}",
];
#[rustfmt::skip]
const SCENARIOS: &[(&str, &str)] = &[
    ("{\"confirmed\":false,\"scope\":\"read\"}", "{\"issued\":true}"),
    ("{\"confirmed\":true,\"scope\":\"admin\"}", "{\"issued\":false}"),
    ("{\"confirmed\":true,\"scope\":\"write\"}", "{\"issued\":true}"),
    ("{\"confirmed\":false,\"scope\":\"write\"}", "{\"issued\":false}"),
];
#[rustfmt::skip]
const INVALID_INPUTS: &[&str] = &[
    "[]",
    "{\"__unexpected\":null,\"confirmed\":false,\"scope\":\"read\"}",
    "{\"scope\":\"read\"}",
    "{\"confirmed\":1,\"scope\":\"read\"}",
    "{\"confirmed\":false}",
    "{\"confirmed\":false,\"scope\":{\"tag\":null}}",
    "{\"confirmed\":false,\"scope\":\"__invalid_enum__\"}",
];

#[rustfmt::skip]
#[derive(Clone, Debug, PartialEq, Eq)]
enum Json {
    Nat(u64),
    Bool(bool),
    String(String),
    Object(BTreeMap<String, Self>),
    Array(Vec<Self>),
}

#[rustfmt::skip]
impl Json {
    fn encode(&self) -> String {
        match self {
            Self::Nat(value) => value.to_string(),
            Self::Bool(value) => value.to_string(),
            Self::String(value) => quote(value),
            Self::Object(fields) => {
                let pairs: Vec<_> = fields
                    .iter()
                    .map(|(key, value)| format!("{}:{}", quote(key), value.encode()))
                    .collect();
                format!("{{{}}}", pairs.join(","))
            }
            Self::Array(array) => {
                let items: Vec<_> = array.iter().map(Self::encode).collect();
                format!("[{}]", items.join(","))
            }
        }
    }

    fn parse(text: &str) -> Option<Self> {
        let mut rest = text;
        let parsed = Self::read(&mut rest)?;
        rest.trim().is_empty().then_some(parsed)
    }

    fn read(rest: &mut &str) -> Option<Self> {
        *rest = rest.trim_start();
        match rest.chars().next()? {
            '"' => read_string(rest).map(Self::String),
            '{' => {
                let mut fields = BTreeMap::new();
                *rest = &rest[1..];
                if !take(rest, '}') {
                    loop {
                        let key = read_string(rest)?;
                        if !take(rest, ':') || fields.insert(key, Self::read(rest)?).is_some() {
                            return None;
                        }
                        if take(rest, '}') {
                            break;
                        }
                        if !take(rest, ',') {
                            return None;
                        }
                    }
                }
                Some(Self::Object(fields))
            }
            '[' => {
                let mut items = Vec::new();
                *rest = &rest[1..];
                if !take(rest, ']') {
                    loop {
                        items.push(Self::read(rest)?);
                        if take(rest, ']') {
                            break;
                        }
                        if !take(rest, ',') {
                            return None;
                        }
                    }
                }
                Some(Self::Array(items))
            }
            't' | 'f' => {
                let value = rest.starts_with("true");
                *rest = rest.strip_prefix(if value { "true" } else { "false" })?;
                Some(Self::Bool(value))
            }
            '0'..='9' => {
                let length = rest.bytes().take_while(u8::is_ascii_digit).count();
                if length > 1 && rest.starts_with('0') {
                    return None;
                }
                let number = rest[..length].parse::<u64>().ok()?;
                *rest = &rest[length..];
                (number <= MAX_SAFE_INT).then_some(Self::Nat(number))
            }
            _ => None,
        }
    }
}

#[rustfmt::skip]
#[allow(clippy::expect_used, clippy::panic, clippy::unwrap_used)]
fn quote(value: &str) -> String {
    let mut result = String::from("\"");
    for ch in value.chars() {
        match ch {
            '"' | '\\' => {
                result.push('\\');
                result.push(ch);
            }
            // The oracle reads a literal U+FFFD as a sign of invalid UTF-8.
            c if u32::from(c) < 32 || c == char::REPLACEMENT_CHARACTER => {
                write!(result, "\\u{:04x}", u32::from(c)).expect("write string escape");
            }
            c => result.push(c),
        }
    }
    result.push('"');
    result
}

#[rustfmt::skip]
fn take(rest: &mut &str, ch: char) -> bool {
    if let Some(after) = rest.trim_start().strip_prefix(ch) {
        *rest = after;
        return true;
    }
    false
}

#[rustfmt::skip]
fn next_char(rest: &mut &str) -> Option<char> {
    let ch = rest.chars().next()?;
    *rest = &rest[ch.len_utf8()..];
    Some(ch)
}

#[rustfmt::skip]
fn hex(rest: &mut &str) -> Option<u32> {
    let code = u32::from_str_radix(rest.get(..4)?, 16).ok()?;
    *rest = &rest[4..];
    Some(code)
}

#[rustfmt::skip]
fn read_string(rest: &mut &str) -> Option<String> {
    if !take(rest, '"') {
        return None;
    }
    let mut text = String::new();
    loop {
        match next_char(rest)? {
            '"' => return Some(text),
            '\\' => text.push(match next_char(rest)? {
                ch @ ('"' | '\\' | '/') => ch,
                'b' => '\u{0008}',
                'f' => '\u{000c}',
                'n' => '\n',
                'r' => '\r',
                't' => '\t',
                'u' => {
                    let mut code = hex(rest)?;
                    if (0xD800..=0xDBFF).contains(&code) {
                        *rest = rest.strip_prefix("\\u")?;
                        let low = hex(rest)?;
                        if !(0xDC00..=0xDFFF).contains(&low) {
                            return None;
                        }
                        code = 0x1_0000 + ((code - 0xD800) << 10) + low - 0xDC00;
                    }
                    char::from_u32(code)?
                }
                _ => return None,
            }),
            c if u32::from(c) >= 32 => text.push(c),
            _ => return None,
        }
    }
}

#[rustfmt::skip]
#[allow(
    dead_code,
    reason = "generated schemas can use any subset of the wire types"
)]
enum Shape {
    Nat,
    Bool,
    String,
    Enum(&'static [&'static str]),
    Object(&'static [(&'static str, Shape)]),
    Array(&'static Shape),
}

#[rustfmt::skip]
struct Oracle {
    child: Child,
    requests: Option<SyncSender<String>>,
    written: Receiver<io::Result<()>>,
    replies: Receiver<io::Result<String>>,
}

#[rustfmt::skip]
#[allow(clippy::expect_used, clippy::panic, clippy::unwrap_used)]
impl Oracle {
    fn start() -> Option<Self> {
        let binary = std::env::var_os("BLUFFPROOF_ORACLE_BIN")?;
        let mut child = Command::new(binary)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .expect("start Bluffproof oracle");
        let mut input = child.stdin.take().expect("oracle stdin");
        let (requests, pending) = mpsc::sync_channel::<String>(1);
        let (ack, written) = mpsc::sync_channel(1);
        std::thread::spawn(move || {
            while let Ok(request) = pending.recv() {
                let result = input
                    .write_all(request.as_bytes())
                    .and_then(|()| input.flush());
                let failed = result.is_err();
                if ack.send(result).is_err() || failed {
                    break;
                }
            }
        });
        let stdout = child.stdout.take().expect("oracle stdout");
        let (send, replies) = mpsc::sync_channel(1);
        std::thread::spawn(move || {
            for line in BufReader::new(stdout).lines() {
                let read_failed = line.is_err();
                if send.send(line).is_err() || read_failed {
                    break;
                }
            }
        });
        Some(Self {
            child,
            requests: Some(requests),
            written,
            replies,
        })
    }

    fn query(&mut self, input: &str) -> Json {
        let deadline = Instant::now() + TIMEOUT;
        let request = format!("{{\"spec\":\"{SLUG}\",\"input\":{input}}}\n")
            .replace(char::REPLACEMENT_CHARACTER, "\\ufffd");
        self.requests
            .as_ref()
            .expect("oracle stdin")
            .try_send(request)
            .expect("enqueue oracle request");
        self.written
            .recv_timeout(deadline.saturating_duration_since(Instant::now()))
            .unwrap_or_else(|err| panic!("oracle request write timed out or disconnected: {err}"))
            .expect("write and flush oracle request");
        let reply = self
            .replies
            .recv_timeout(deadline.saturating_duration_since(Instant::now()))
            .unwrap_or_else(|err| panic!("oracle reply for {input}: {err}"))
            .expect("read oracle reply");
        Json::parse(&reply).unwrap_or_else(|| panic!("invalid oracle reply for {input}: {reply}"))
    }

    fn finish(mut self) {
        let deadline = Instant::now() + TIMEOUT;
        drop(self.requests.take());
        match self.replies.recv_timeout(TIMEOUT) {
            Err(RecvTimeoutError::Disconnected) => {}
            Err(RecvTimeoutError::Timeout) => {
                panic!("oracle stdout did not reach EOF within 30 seconds")
            }
            Ok(Ok(line)) => panic!("unexpected oracle output after closing stdin: {line}"),
            Ok(Err(err)) => panic!("reading oracle stdout: {err}"),
        }
        loop {
            if let Some(status) = self.child.try_wait().expect("wait for oracle exit") {
                assert!(status.success(), "oracle exited unsuccessfully: {status}");
                return;
            }
            assert!(
                Instant::now() < deadline,
                "oracle did not exit within 30 seconds"
            );
            std::thread::sleep(Duration::from_millis(10));
        }
    }
}

#[rustfmt::skip]
impl Drop for Oracle {
    fn drop(&mut self) {
        if !matches!(self.child.try_wait(), Ok(Some(_))) {
            let _ = self.child.kill();
            let _ = self.child.wait();
        }
    }
}
// END GENERATED PARITY HARNESS

fn evaluate(input: &Json) -> Json {
    let Json::Object(fields) = input else {
        panic!("access input is an object");
    };
    let scope = match fields.get("scope") {
        Some(Json::String(scope)) => scope.as_str(),
        value => panic!("expected scope to be a string, got {value:?}"),
    };
    let confirmed = match fields.get("confirmed") {
        Some(Json::Bool(value)) => *value,
        value => panic!("expected confirmed to be a boolean, got {value:?}"),
    };
    Json::Object(BTreeMap::from([(
        "issued".into(),
        Json::Bool(bdd_01_access::issued(scope, confirmed)),
    )]))
}

// BEGIN GENERATED PARITY TESTS
#[rustfmt::skip]
fn parity_result(input: &str, actual: &Json, expected: &Json) -> Result<(), String> {
    if actual == expected {
        return Ok(());
    }
    Err(format!(
        "counterexample input: {input}\nexpected: {}\nactual: {}",
        expected.encode(),
        actual.encode()
    ))
}

#[rustfmt::skip]
/// The lines `bluffproof verify` reads. The last one says that every comparison was made, so code
/// that ends the process early cannot pass.
struct ParityReport {
    file: std::fs::File,
    run: Option<String>,
    comparisons: usize,
}

#[rustfmt::skip]
#[allow(clippy::expect_used, clippy::panic, clippy::unwrap_used)]
impl ParityReport {
    fn start() -> Option<Self> {
        let path = std::env::var_os("BLUFFPROOF_PARITY_REPORT")?;
        let file = std::fs::OpenOptions::new().create(true).append(true).open(path);
        let mut report = Self {
            file: file.expect("open Bluffproof parity report"),
            run: std::env::var("BLUFFPROOF_PARITY_RUN").ok(),
            comparisons: 0,
        };
        report.event("\"started\"");
        Some(report)
    }

    fn write(&mut self, fields: &str) {
        let line = format!("{{\"spec\":\"{SLUG}\",\"harness\":\"rust\",{fields}}}\n");
        self.file.write_all(line.as_bytes()).expect("append to Bluffproof parity report");
    }

    fn event(&mut self, event: &str) {
        if let Some(run) = self.run.clone() {
            self.write(&format!("\"run\":{},\"event\":{event}", quote(&run)));
        }
    }

    fn compared(&mut self, input: &str, actual: &Json) {
        self.write(&format!("\"input\":{input},\"actual\":{}", actual.encode()));
        self.comparisons += 1;
    }

    fn finish(mut self) {
        self.event(&format!("\"finished\",\"comparisons\":{}", self.comparisons));
    }
}

#[rustfmt::skip]
fn panic_text(cause: &(dyn std::any::Any + Send)) -> String {
    let text = cause.downcast_ref::<String>().map(String::as_str);
    let text = text.or_else(|| cause.downcast_ref::<&str>().copied());
    text.unwrap_or("no panic message").to_owned()
}

#[rustfmt::skip]
/// Compares `evaluate` with the output `expected`, and records an agreement in `report`.
fn check(input: &Json, expected: &Json, report: Option<&mut ParityReport>) -> Result<(), String> {
    let raw = input.encode();
    let actual = catch_unwind(AssertUnwindSafe(|| evaluate(input))).map_err(|cause| {
        let cause = panic_text(cause.as_ref()).replace('\n', " ");
        let expected = expected.encode();
        format!("counterexample input: {raw}\nexpected: {expected}\nactual: panicked: {cause}")
    })?;
    parity_result(&raw, &actual, expected)?;
    if let Some(report) = report {
        report.compared(&raw, &actual);
    }
    Ok(())
}

#[rustfmt::skip]
fn compare(oracle: &mut Oracle, input: &Json, report: Option<&mut ParityReport>) -> Result<(), String> {
    let expected = oracle.query(&input.encode());
    check(input, &expected, report)
}

#[test]
#[rustfmt::skip]
#[allow(clippy::expect_used, clippy::panic, clippy::unwrap_used)]
fn matches_lean_oracle() {
    let Some(mut oracle) = Oracle::start() else {
        return;
    };
    let mut report = ParityReport::start();
    for (input, output) in SCENARIOS {
        let expected = Json::parse(output).expect("generated scenario output");
        parity_result(input, &oracle.query(input), &expected)
            .unwrap_or_else(|message| panic!("{message}"));
        let input = Json::parse(input).expect("generated scenario input");
        check(&input, &expected, report.as_mut()).unwrap_or_else(|message| panic!("{message}"));
    }
    let _ = SCHEMA;
    for raw in CELLS {
        let input = Json::parse(raw).expect("generated parity cell");
        compare(&mut oracle, &input, report.as_mut()).unwrap_or_else(|message| panic!("{message}"));
    }
    for input in INVALID_INPUTS {
        let actual = oracle.query(input);
        assert!(
            matches!(&actual, Json::Object(fields)
            if matches!(fields.get("error"), Some(Json::String(_))) && fields.len() == 1),
            "counterexample input: {input}\nexpected: {{\"error\":\"<wire rejection>\"}}\nactual: {}",
            actual.encode()
        );
    }
    oracle.finish();
    if let Some(report) = report {
        report.finish();
    }
}
// END GENERATED PARITY TESTS
