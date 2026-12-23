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
const SLUG: &str = "01-rate-limit";
#[rustfmt::skip]
const MAX_SAFE_INT: u64 = 9_007_199_254_740_991;
#[rustfmt::skip]
const TIMEOUT: Duration = Duration::from_secs(30);
#[rustfmt::skip]
const SCHEMA: Shape = Shape::Object(&[("cost", Shape::Nat),("limit", Shape::Nat),("used", Shape::Nat),]);
#[rustfmt::skip]
const GUIDE: &str = "{\"inputs\":[],\"nats\":[0,1,2,3,4,5,6,7,8,9,10,11,9007199254740989,9007199254740990,9007199254740991],\"strings\":[]}";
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
/// Values the sampler favours, and inputs every run compares. `bluffproof verify` names a file
/// with the constants of the Lean model. Without an entry there, the constants of the feature
/// are used.
#[derive(Debug)]
struct InputGuide {
    inputs: Vec<Json>,
    nats: Vec<u64>,
    strings: Vec<String>,
}

#[rustfmt::skip]
#[allow(clippy::expect_used, clippy::panic, clippy::unwrap_used)]
impl InputGuide {
    fn load() -> Self {
        // The file has one line per spec. Lines of other specs can hold types this test cannot read.
        let entry = std::env::var_os("BLUFFPROOF_PARITY_INPUTS").and_then(|path| {
            let text = std::fs::read_to_string(path).expect("read BLUFFPROOF_PARITY_INPUTS");
            let key = format!("\"{SLUG}\":");
            let entry = text.lines().find_map(|line| line.strip_prefix(&key))?;
            Some(entry.trim_end_matches(',').to_owned())
        });
        let Some(Json::Object(mut guide)) = Json::parse(entry.as_deref().unwrap_or(GUIDE)) else {
            panic!("BLUFFPROOF_PARITY_INPUTS has no JSON object for {SLUG}");
        };
        let mut list = |key: &str| match guide.remove(key) {
            Some(Json::Array(items)) => items,
            _ => panic!("BLUFFPROOF_PARITY_INPUTS has no {key} list for {SLUG}"),
        };
        Self {
            inputs: list("inputs"),
            nats: list("nats")
                .into_iter()
                .filter_map(|item| if let Json::Nat(value) = item { Some(value) } else { None })
                .collect(),
            strings: list("strings")
                .into_iter()
                .filter_map(|item| if let Json::String(value) = item { Some(value) } else { None })
                .collect(),
        }
    }
}

#[rustfmt::skip]
/// Draws one input. `nats` and `strings` hold the values already placed in it, so fields can
/// equal each other, differ by one, or add up to one another.
struct InputSampler<'a> {
    state: u64,
    guide: &'a InputGuide,
    nats: Vec<u64>,
    strings: Vec<String>,
}

#[rustfmt::skip]
impl<'a> InputSampler<'a> {
    fn draw(guide: &'a InputGuide, seed: u64) -> Json {
        Self { state: seed, guide, nats: Vec::new(), strings: Vec::new() }.sample(&SCHEMA)
    }

    fn below(&mut self, limit: u64) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut value = self.state;
        value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        (value ^ (value >> 31)) % limit.max(1)
    }

    fn index(&mut self, length: usize) -> usize {
        usize::try_from(self.below(length as u64)).unwrap_or(0)
    }

    fn known_nat(&mut self) -> u64 {
        let placed = self.index(self.nats.len());
        let guided = self.index(self.guide.nats.len());
        let guided = self.guide.nats.get(guided).copied().unwrap_or(0);
        if self.below(2) == 0 { guided } else { self.nats.get(placed).copied().unwrap_or(guided) }
    }

    fn nat(&mut self) -> u64 {
        match self.below(8) {
            0 => self.below(2) * MAX_SAFE_INT,
            1 => self.below(16),
            2 | 3 => (self.known_nat() + self.below(3)).saturating_sub(1).min(MAX_SAFE_INT),
            4 => {
                let (left, right) = (self.known_nat(), self.known_nat());
                let base = if self.below(2) == 0 { left + right } else { left.abs_diff(right) };
                (base + self.below(3)).saturating_sub(1).min(MAX_SAFE_INT)
            }
            _ => {
                let bits = self.below(54);
                self.below(1 << bits)
            }
        }
    }

    fn string(&mut self) -> String {
        let number = self.below(1 << 53).to_string();
        match self.below(8) {
            0 => String::new(),
            1 => String::from("a\"b\\é\n😀"),
            2 | 3 => {
                let index = self.index(self.guide.strings.len());
                self.guide.strings.get(index).cloned().unwrap_or(number)
            }
            4 => {
                let index = self.index(self.strings.len());
                self.strings.get(index).cloned().unwrap_or(number)
            }
            5 => {
                let unit = ["a", "é", "😀", "e\u{301}"][self.index(4)];
                unit.repeat(self.index(64))
            }
            _ => number,
        }
    }

    fn sample(&mut self, shape: &Shape) -> Json {
        match shape {
            Shape::Nat => {
                let value = self.nat();
                self.nats.push(value);
                Json::Nat(value)
            }
            Shape::Bool => Json::Bool(self.below(2) == 0),
            Shape::String => {
                let value = self.string();
                self.strings.push(value.clone());
                Json::String(value)
            }
            Shape::Enum(variants) => Json::String(variants[self.index(variants.len())].into()),
            Shape::Object(fields) => Json::Object(
                fields.iter().map(|(key, field)| ((*key).into(), self.sample(field))).collect(),
            ),
            Shape::Array(item) => {
                Json::Array((0..self.below(16)).map(|_| self.sample(item)).collect())
            }
        }
    }
}

#[rustfmt::skip]
/// The runs of neighbours in `length` items, longest runs first.
fn windows(length: usize) -> impl Iterator<Item = std::ops::Range<usize>> {
    std::iter::successors(Some(length), |size| Some(size / 2))
        .take_while(|size| *size > 0)
        .flat_map(move |size| (0..=length - size).step_by(size).map(move |at| at..at + size))
}

#[rustfmt::skip]
/// `items` without one run of neighbours. A run equal to the one before it is left out, because
/// the same items remain.
fn shorter_values<T: Clone + PartialEq>(items: Vec<T>) -> impl Iterator<Item = Vec<T>> {
    windows(items.len()).filter_map(move |run| {
        let before = run.start.checked_sub(run.len());
        let repeated = before.is_some_and(|start| items[start..run.start] == items[run.clone()]);
        (!repeated).then(|| [&items[..run.start], &items[run.end..]].concat())
    })
}

#[rustfmt::skip]
/// `items` with each item in one run of neighbours replaced by `plain`.
fn plainer_values<T: Clone + PartialEq>(items: Vec<T>, plain: T) -> impl Iterator<Item = Vec<T>> {
    windows(items.len()).filter_map(move |run| {
        let changes = items[run.clone()].iter().any(|item| *item != plain);
        changes.then(|| {
            let mut copy = items.clone();
            copy[run].fill(plain.clone());
            copy
        })
    })
}

#[rustfmt::skip]
/// The simplest value of `shape`.
fn plainest(shape: &Shape) -> Json {
    match shape {
        Shape::Nat => Json::Nat(0),
        Shape::Bool => Json::Bool(false),
        Shape::String => Json::String(String::new()),
        Shape::Enum(variants) => Json::String(variants[0].into()),
        Shape::Object(fields) => {
            Json::Object(fields.iter().map(|(key, field)| ((*key).into(), plainest(field))).collect())
        }
        Shape::Array(_) => Json::Array(Vec::new()),
    }
}

#[rustfmt::skip]
/// The values one step simpler than `value`, the largest steps first. They are made one at a
/// time, because a long array has too many of them to hold at once.
fn simpler_values<'a>(shape: &'a Shape, value: &'a Json) -> Box<dyn Iterator<Item = Json> + 'a> {
    match (shape, value) {
        (Shape::Nat, Json::Nat(value)) => Box::new(
            std::iter::successors(Some(*value), |step| Some(step / 2))
                .take_while(|step| *step > 0)
                .map(move |step| Json::Nat(value - step)),
        ),
        (Shape::Bool, Json::Bool(true)) => Box::new(std::iter::once(Json::Bool(false))),
        (Shape::String, Json::String(value)) => {
            let chars: Vec<char> = value.chars().collect();
            let simpler = shorter_values(chars.clone()).chain(plainer_values(chars, 'a'));
            Box::new(simpler.map(|chars| Json::String(chars.into_iter().collect())))
        }
        (Shape::Enum(variants), Json::String(value)) => Box::new(
            variants
                .iter()
                .take_while(move |variant| *variant != value)
                .map(|variant| Json::String((*variant).into())),
        ),
        (Shape::Array(item), Json::Array(items)) => {
            let changed = items.iter().enumerate().flat_map(move |(index, old)| {
                simpler_values(item, old).map(move |new| {
                    let mut copy = items.clone();
                    copy[index] = new;
                    Json::Array(copy)
                })
            });
            let shorter = shorter_values(items.clone());
            let simpler = shorter.chain(plainer_values(items.clone(), plainest(item)));
            Box::new(simpler.map(Json::Array).chain(changed))
        }
        (Shape::Object(shapes), Json::Object(fields)) => {
            Box::new(shapes.iter().flat_map(move |(key, field)| {
                let old = fields.get(*key).into_iter();
                old.flat_map(move |old| simpler_values(field, old)).map(move |new| {
                    let mut copy = fields.clone();
                    copy.insert((*key).into(), new);
                    Json::Object(copy)
                })
            }))
        }
        _ => Box::new(std::iter::empty()),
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

#[rustfmt::skip]
/// Shrinks `input` to the simplest input that still disagrees, with its message.
#[allow(clippy::expect_used, clippy::panic, clippy::unwrap_used)]
fn minimize_input(oracle: &mut Oracle, input: &Json) -> (Json, String) {
    let mut best = input.clone();
    let Err(mut message) = compare(oracle, &best, None) else {
        panic!("evaluate gave two different results for input {}", best.encode());
    };
    let mut budget = 10_000;
    loop {
        let simpler = simpler_values(&SCHEMA, &best).take(budget).find_map(|candidate| {
            budget -= 1;
            let message = compare(oracle, &candidate, None).err()?;
            Some((candidate, message))
        });
        match simpler {
            Some(found) => (best, message) = found,
            None => return (best, message),
        }
    }
}

#[rustfmt::skip]
/// Runs `work` without printing the panics it catches, such as one per shrinking step.
#[allow(clippy::expect_used, clippy::panic, clippy::unwrap_used)]
fn without_panic_output<T>(work: impl FnOnce() -> T) -> T {
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let result = catch_unwind(AssertUnwindSafe(work));
    std::panic::set_hook(hook);
    result.unwrap_or_else(|cause| panic!("{}", panic_text(cause.as_ref())))
}

#[rustfmt::skip]
/// Shrinks a failing input, hands it to `bluffproof verify` to save, and fails the test.
#[allow(clippy::expect_used, clippy::panic, clippy::unwrap_used)]
fn fail_parity(oracle: &mut Oracle, input: &Json, seed: u64) -> ! {
    let (input, message) = without_panic_output(|| minimize_input(oracle, input));
    if let Some(path) = std::env::var_os("BLUFFPROOF_PARITY_FAILURES") {
        let line = format!("{{\"spec\":\"{SLUG}\",\"input\":{}}}\n", input.encode());
        std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)
            .and_then(|mut file| file.write_all(line.as_bytes()))
            .expect("append to BLUFFPROOF_PARITY_FAILURES");
    }
    panic!("{message}\nseed: {seed} (set BLUFFPROOF_PARITY_SEED={seed} to repeat this run)");
}

#[rustfmt::skip]
/// A new 32-bit seed for each run, or the one in `BLUFFPROOF_PARITY_SEED`.
#[allow(clippy::expect_used, clippy::panic, clippy::unwrap_used)]
fn fresh_parity_seed() -> u64 {
    use std::hash::{BuildHasher as _, Hasher as _};
    let seed = std::env::var("BLUFFPROOF_PARITY_SEED").map_or_else(
        |_| std::collections::hash_map::RandomState::new().build_hasher().finish() >> 32,
        |seed| seed.parse().expect("BLUFFPROOF_PARITY_SEED must be a whole number"),
    );
    assert!(u32::try_from(seed).is_ok(), "BLUFFPROOF_PARITY_SEED must fit 32 bits");
    seed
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
    let guide = InputGuide::load();
    let fresh = fresh_parity_seed();
    for input in &guide.inputs {
        if compare(&mut oracle, input, report.as_mut()).is_err() {
            fail_parity(&mut oracle, input, fresh);
        }
    }
    for start in [0, fresh] {
        for offset in 0..500 {
            let input = InputSampler::draw(&guide, start << 32 | offset);
            if compare(&mut oracle, &input, report.as_mut()).is_err() {
                fail_parity(&mut oracle, &input, fresh);
            }
        }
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
