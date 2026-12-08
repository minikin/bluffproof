// BEGIN GENERATED PARITY HARNESS
#[rustfmt::skip]
use std::collections::BTreeMap;
#[rustfmt::skip]
use std::fmt::Write as _;
#[rustfmt::skip]
use std::io::{self, BufRead, BufReader, Write as _};
#[rustfmt::skip]
use std::process::{Child, Command, Stdio};
#[rustfmt::skip]
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, SyncSender};
#[rustfmt::skip]
use std::time::{Duration, Instant};

#[rustfmt::skip]
const SLUG: &str = "01-rate-limit";
#[rustfmt::skip]
const MAX_SAFE_INT: u64 = 9_007_199_254_740_991;
#[rustfmt::skip]
const TIMEOUT: Duration = Duration::from_secs(5);
#[rustfmt::skip]
const SCHEMA: Shape = Shape::Object(&[("cost", Shape::Nat),("limit", Shape::Nat),("used", Shape::Nat),]);
#[rustfmt::skip]
const SCENARIOS: &[(&str, &str)] = &[
    ("{\"cost\":2,\"limit\":10,\"used\":8}", "{\"allowed\":true,\"rejected\":false,\"remaining\":0}"),
    ("{\"cost\":0,\"limit\":0,\"used\":0}", "{\"allowed\":true,\"rejected\":false,\"remaining\":0}"),
    ("{\"cost\":1,\"limit\":0,\"used\":0}", "{\"allowed\":false,\"rejected\":true,\"remaining\":0}"),
    ("{\"cost\":1,\"limit\":9007199254740991,\"used\":9007199254740990}", "{\"allowed\":true,\"rejected\":false,\"remaining\":0}"),
    ("{\"cost\":2,\"limit\":9007199254740991,\"used\":9007199254740990}", "{\"allowed\":false,\"rejected\":true,\"remaining\":1}"),
    ("{\"cost\":2,\"limit\":10,\"used\":3}", "{\"allowed\":true,\"rejected\":false,\"remaining\":5}"),
    ("{\"cost\":3,\"limit\":10,\"used\":8}", "{\"allowed\":false,\"rejected\":true,\"remaining\":2}"),
    ("{\"cost\":0,\"limit\":1,\"used\":2}", "{\"allowed\":false,\"rejected\":true,\"remaining\":0}"),
];
#[rustfmt::skip]
const INVALID_INPUTS: &[&str] = &[
    "[]",
    "{\"__unexpected\":null,\"cost\":2,\"limit\":10,\"used\":8}",
    "{\"limit\":10,\"used\":8}",
    "{\"cost\":true,\"limit\":10,\"used\":8}",
    "{\"cost\":-1,\"limit\":10,\"used\":8}",
    "{\"cost\":1.5,\"limit\":10,\"used\":8}",
    "{\"cost\":9007199254740992,\"limit\":10,\"used\":8}",
    "{\"cost\":2,\"used\":8}",
    "{\"cost\":2,\"limit\":true,\"used\":8}",
    "{\"cost\":2,\"limit\":-1,\"used\":8}",
    "{\"cost\":2,\"limit\":1.5,\"used\":8}",
    "{\"cost\":2,\"limit\":9007199254740992,\"used\":8}",
    "{\"cost\":2,\"limit\":10}",
    "{\"cost\":2,\"limit\":10,\"used\":true}",
    "{\"cost\":2,\"limit\":10,\"used\":-1}",
    "{\"cost\":2,\"limit\":10,\"used\":1.5}",
    "{\"cost\":2,\"limit\":10,\"used\":9007199254740992}",
];

#[rustfmt::skip]
#[derive(Debug, PartialEq, Eq)]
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
            c if u32::from(c) < 32 => {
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
struct Rng(u64);

#[rustfmt::skip]
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut value = self.0;
        value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        value ^ (value >> 31)
    }
}

#[rustfmt::skip]
#[allow(clippy::expect_used, clippy::panic, clippy::unwrap_used)]
fn sample(shape: &Shape, rng: &mut Rng) -> Json {
    match shape {
        Shape::Nat => Json::Nat(match rng.next() % 6 {
            0 => 0,
            1 => MAX_SAFE_INT,
            2 => rng.next() % 16,
            _ => rng.next() & MAX_SAFE_INT,
        }),
        Shape::Bool => Json::Bool(rng.next().is_multiple_of(2)),
        Shape::String => Json::String(match rng.next() % 4 {
            0 => String::new(),
            1 => String::from("a\"b\\é\n😀"),
            _ => rng.next().to_string(),
        }),
        Shape::Enum(variants) => {
            let index =
                usize::try_from(rng.next() % variants.len() as u64).expect("enum index fits usize");
            Json::String(variants[index].into())
        }
        Shape::Object(fields) => Json::Object(
            fields
                .iter()
                .map(|(key, field)| ((*key).into(), sample(field, rng)))
                .collect(),
        ),
        Shape::Array(item) => {
            Json::Array((0..rng.next() % 16).map(|_| sample(item, rng)).collect())
        }
    }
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
        let request = format!("{{\"spec\":\"{SLUG}\",\"input\":{input}}}\n");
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
                panic!("oracle stdout did not reach EOF within 5 seconds")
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
                "oracle did not exit within 5 seconds"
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
        panic!("rate limit input is an object");
    };
    let number = |name| match &fields[name] {
        Json::Nat(value) => *value,
        value => panic!("expected {name} to be an integer, got {value:?}"),
    };
    let decision =
        bluffproof_bdd_rate_limit::evaluate(number("limit"), number("used"), number("cost"));
    Json::Object(BTreeMap::from([
        ("allowed".into(), Json::Bool(decision.allowed)),
        ("rejected".into(), Json::Bool(decision.rejected)),
        ("remaining".into(), Json::Nat(decision.remaining)),
    ]))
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
fn record_comparison(
    report: Option<&mut std::fs::File>,
    input: &str,
    actual: &Json,
) -> Result<(), String> {
    if let Some(report) = report {
        let line = format!(
            "{{\"spec\":\"{SLUG}\",\"input\":{input},\"actual\":{}}}\n",
            actual.encode()
        );
        report
            .write_all(line.as_bytes())
            .map_err(|error| format!("append Bluffproof parity report: {error}"))?;
    }
    Ok(())
}

#[rustfmt::skip]
fn compare(
    oracle: &mut Oracle,
    input: &Json,
    report: Option<&mut std::fs::File>,
) -> Result<(), String> {
    let raw = input.encode();
    let actual = evaluate(input);
    parity_result(&raw, &actual, &oracle.query(&raw))?;
    record_comparison(report, &raw, &actual)
}

#[test]
#[rustfmt::skip]
#[allow(clippy::expect_used, clippy::panic, clippy::unwrap_used)]
fn matches_lean_oracle() {
    let Some(mut oracle) = Oracle::start() else {
        return;
    };
    let mut report = std::env::var_os("BLUFFPROOF_PARITY_REPORT").map(|path| {
        std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)
            .expect("open Bluffproof parity report")
    });
    for (input, output) in SCENARIOS {
        let expected = Json::parse(output).expect("generated scenario output");
        parity_result(input, &oracle.query(input), &expected)
            .unwrap_or_else(|message| panic!("{message}"));
        let actual = evaluate(&Json::parse(input).expect("generated scenario input"));
        parity_result(input, &actual, &expected).unwrap_or_else(|message| panic!("{message}"));
        record_comparison(report.as_mut(), input, &actual)
            .unwrap_or_else(|message| panic!("{message}"));
    }
    for seed in 0..1_000 {
        compare(
            &mut oracle,
            &sample(&SCHEMA, &mut Rng(seed)),
            report.as_mut(),
        )
        .unwrap_or_else(|message| panic!("{message}"));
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
}
// END GENERATED PARITY TESTS
