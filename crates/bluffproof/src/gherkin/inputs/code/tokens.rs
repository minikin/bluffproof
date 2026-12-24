//! Splits Rust, TypeScript, JavaScript and Python source into words, marks and literals. It
//! accepts any text: what it cannot read becomes marks, and nothing here is an error. The time is
//! linear in the length of the text.

use std::collections::BTreeMap;

use super::super::super::harness::block_comment_end;
use crate::verify::InitLanguage;

const MAX_NUMBER: u64 = 9_007_199_254_740_991;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Token {
    Word(String),
    /// A whole number, without its sign.
    Number(u64),
    Text(String),
    Mark(char),
}

impl Token {
    pub(super) fn is_word(&self, word: &str) -> bool {
        matches!(self, Self::Word(text) if text == word)
    }

    pub(super) fn is_mark(&self, mark: char) -> bool {
        *self == Self::Mark(mark)
    }
}

pub(super) fn tokens(source: &str, language: InitLanguage) -> Vec<Token> {
    let mut reader = Reader {
        source,
        language,
        at: 0,
        found: Vec::new(),
        unclosed: BTreeMap::new(),
        open: Vec::new(),
    };
    while let Some(next) = reader.rest().chars().next() {
        reader.step(next);
    }
    reader.found
}

struct Reader<'a> {
    source: &'a str,
    language: InitLanguage,
    at: usize,
    found: Vec<Token>,
    /// By what would end a literal, and whether it is raw, the place up to which a search found no such end. Without it,
    /// each quote of a text with many would search the same rest again.
    unclosed: BTreeMap<(bool, String), usize>,
    /// The texts whose inserted expression is being read, the innermost last.
    open: Vec<Open>,
}

/// More texts than this inside each other are not read.
const MAX_OPEN: usize = 64;

struct Open {
    how: Quoted,
    /// The brackets that are open in the expression.
    depth: usize,
}

fn is_word_char(ch: char) -> bool {
    ch.is_alphanumeric() || matches!(ch, '_' | '$')
}

/// The length of the start of `text` whose characters all satisfy `keep`.
fn run(text: &str, keep: impl Fn(char) -> bool) -> usize {
    text.find(|ch| !keep(ch)).unwrap_or(text.len())
}

/// How a text literal is written.
#[derive(Debug)]
struct Quoted {
    /// What ends it.
    end: String,
    raw: bool,
    /// Whether a line break may be in it. Without one, an apostrophe in a comment or in JSX
    /// cannot swallow the rest of the file.
    lines: bool,
    /// What starts an inserted expression.
    insert: Option<&'static str>,
}

/// Where the search for the end of a literal stopped, as a length.
enum End {
    /// The text is `None` when its value is not known.
    Closed(Option<String>, usize),
    /// An inserted expression starts there.
    Insert(usize),
    Missing(usize),
}

impl Reader<'_> {
    fn rest(&self) -> &str {
        &self.source[self.at..]
    }

    fn step(&mut self, next: char) {
        if next.is_whitespace() {
            self.at += next.len_utf8();
        } else if self.insert_ends(next) {
            self.at += 1;
            if let Some(open) = self.open.pop() {
                self.literal(0, open.how, None);
            }
        } else if let Some(end) = self.comment_end() {
            self.at = end;
        } else if next.is_ascii_digit() {
            let (value, length) = number(self.rest());
            self.at += length;
            self.found.extend(value.map(Token::Number));
        } else if is_word_char(next) {
            self.word();
        } else if !(self.quoted("", 0) || self.pattern(next)) {
            self.at += next.len_utf8();
            self.found.push(Token::Mark(next));
        }
    }

    fn comment_end(&self) -> Option<usize> {
        let rest = self.rest();
        let python = self.language == InitLanguage::Python;
        if rest.starts_with(if python { "#" } else { "//" }) {
            return Some(self.at + run(rest, |ch| ch != '\n'));
        }
        let nested = self.language == InitLanguage::Rust;
        (!python && rest.starts_with("/*"))
            .then(|| block_comment_end(self.source.as_bytes(), self.at, nested))
    }

    /// A word, or a text literal that starts with letters, such as `r"a"`.
    fn word(&mut self) {
        let length = run(self.rest(), is_word_char);
        let word = self.rest()[..length].to_owned();
        if length > 3 || !self.quoted(&word.to_ascii_lowercase(), length) {
            self.at += length;
            self.found.push(Token::Word(word));
        }
    }

    /// Reads the text literal after `prefix`, and returns whether there is one.
    fn quoted(&mut self, prefix: &str, skip: usize) -> bool {
        let after = &self.rest()[skip..];
        let opening = match self.language {
            InitLanguage::Rust => rust_quote(prefix, after),
            InitLanguage::Python => python_quote(prefix, after),
            InitLanguage::TypeScript if prefix.is_empty() => script_quote(after),
            InitLanguage::TypeScript | InitLanguage::Go => None,
        };
        let Some((opening, how)) = opening else {
            return false;
        };
        self.literal(skip + opening, how, Some(String::new()))
    }

    /// Reads the literal whose content starts `skip` bytes from here, and returns whether it has
    /// an end. `text` is what comes before that content, or `None` when it is not known.
    fn literal(&mut self, skip: usize, how: Quoted, text: Option<String>) -> bool {
        let start = self.at + skip;
        let kind = (how.raw, how.end.clone());
        if self.unclosed.get(&kind).is_some_and(|end| start <= *end) {
            return false;
        }
        match literal_end(&self.source[start..], &how, text) {
            End::Closed(text, length) => {
                self.at = start + length;
                self.found.extend(text.map(Token::Text));
            }
            End::Insert(length) => {
                self.at = start + length;
                if self.open.len() < MAX_OPEN {
                    self.open.push(Open { how, depth: 0 });
                }
            }
            End::Missing(length) => {
                self.unclosed.insert(kind, start + length);
                return false;
            }
        }
        true
    }

    /// Whether `next` ends the inserted expression that is being read. In Python a colon does so
    /// too, because a format follows it.
    fn insert_ends(&mut self, next: char) -> bool {
        let python = self.language == InitLanguage::Python;
        let Some(open) = self.open.last_mut() else {
            return false;
        };
        if open.depth == 0 && (next == '}' || python && next == ':') {
            return true;
        }
        match next {
            '{' | '(' | '[' => open.depth += 1,
            '}' | ')' | ']' => open.depth = open.depth.saturating_sub(1),
            _ => {}
        }
        false
    }

    /// Skips a JavaScript regular expression, whose quotes would start a text.
    fn pattern(&mut self, next: char) -> bool {
        if next != '/' || self.language != InitLanguage::TypeScript || self.after_value() {
            return false;
        }
        let kind = (true, "/".to_owned());
        if self.unclosed.get(&kind).is_some_and(|end| self.at < *end) {
            return false;
        }
        match pattern_end(self.rest()) {
            Ok(length) => self.at += length,
            Err(length) => {
                self.unclosed.insert(kind, self.at + length);
                return false;
            }
        }
        true
    }

    /// Whether a value comes before this place, so that a slash divides it.
    fn after_value(&self) -> bool {
        match self.found.last() {
            Some(Token::Word(word)) => !["return", "typeof", "case"].contains(&word.as_str()),
            Some(Token::Mark(mark)) => ")]}".contains(*mark),
            Some(Token::Number(_) | Token::Text(_)) => true,
            None => false,
        }
    }
}

/// The length of the regular expression that `source` starts with, or the length of the line when
/// it does not end there.
fn pattern_end(source: &str) -> Result<usize, usize> {
    let (mut escaped, mut class) = (false, false);
    for (index, ch) in source.char_indices().skip(1) {
        match ch {
            '\n' => return Err(index),
            _ if escaped => escaped = false,
            '\\' => escaped = true,
            '[' | ']' => class = ch == '[',
            '/' if !class => return Ok(index + 1),
            _ => {}
        }
    }
    Err(source.len())
}

fn rust_quote(prefix: &str, after: &str) -> Option<(usize, Quoted)> {
    let how = |end: String, raw| Quoted {
        end,
        raw,
        lines: true,
        insert: None,
    };
    if matches!(prefix, "r" | "br" | "cr") {
        let hashes = run(after, |ch| ch == '#');
        // Rust allows no more hashes.
        let quoted = hashes < 256 && after[hashes..].starts_with('"');
        return quoted.then(|| (hashes + 1, how(format!("\"{}", "#".repeat(hashes)), true)));
    }
    if !matches!(prefix, "" | "b" | "c") {
        return None;
    }
    if after.starts_with('"') {
        return Some((1, how("\"".into(), false)));
    }
    // 'a' and '\n' are characters, and 'a in a type is a lifetime.
    let mut chars = after.strip_prefix('\'')?.chars();
    let character = chars.next() == Some('\\') || chars.next() == Some('\'');
    character.then(|| (1, how("'".into(), false)))
}

fn python_quote(prefix: &str, after: &str) -> Option<(usize, Quoted)> {
    if !prefix.chars().all(|ch| "rbfu".contains(ch)) {
        return None;
    }
    let quote = after.chars().next().filter(|ch| "'\"".contains(*ch))?;
    let triple = quote.to_string().repeat(3);
    let lines = after.starts_with(&triple);
    let end = if lines { triple } else { quote.to_string() };
    let how = Quoted {
        raw: prefix.contains('r'),
        lines,
        insert: prefix.contains('f').then_some("{"),
        end,
    };
    Some((how.end.len(), how))
}

fn script_quote(after: &str) -> Option<(usize, Quoted)> {
    let quote = after.chars().next().filter(|ch| "'\"`".contains(*ch))?;
    let template = quote == '`';
    let how = Quoted {
        end: quote.into(),
        raw: false,
        lines: template,
        insert: template.then_some("${"),
    };
    Some((1, how))
}

/// Finds the end of the literal whose content starts with `source`, or its next inserted expression.
fn literal_end(source: &str, how: &Quoted, mut text: Option<String>) -> End {
    let mut at = 0;
    loop {
        let rest = &source[at..];
        if rest.starts_with(&how.end) {
            return End::Closed(text, at + how.end.len());
        }
        let Some(ch) = rest.chars().next().filter(|ch| how.lines || *ch != '\n') else {
            return End::Missing(at);
        };
        let (part, length) = if how.insert == Some("{") && rest.starts_with("{{") {
            (Some('{'), 2)
        } else if let Some(insert) = how.insert.filter(|insert| rest.starts_with(insert)) {
            return End::Insert(at + insert.len());
        } else if ch == '\\' && !how.raw {
            escaped(&rest[1..])
        } else {
            (Some(ch), ch.len_utf8())
        };
        match (part, &mut text) {
            (Some(part), Some(text)) => text.push(part),
            _ => text = None,
        }
        at += length;
    }
}

/// What a backslash before `rest` stands for, when that is known, and the length of both.
fn escaped(rest: &str) -> (Option<char>, usize) {
    match escape(rest) {
        Some((ch, length)) => (Some(ch), length + 1),
        None => (None, 1 + rest.chars().next().map_or(0, char::len_utf8)),
    }
}

/// The character that the escape after a backslash stands for, and the length of the escape.
fn escape(rest: &str) -> Option<(char, usize)> {
    let code = |digits: Option<&str>, length| {
        let code = u32::from_str_radix(digits?, 16).ok()?;
        Some((char::from_u32(code)?, length))
    };
    let kind = rest.chars().next()?;
    // Each letter stands for the character at its place.
    if let Some(index) = "ntr0\\'\"`".find(kind) {
        let meaning = "\n\t\r\0\\'\"`".chars().nth(index)?;
        return Some((meaning, 1));
    }
    match kind {
        'x' => code(rest.get(1..3), 3),
        'u' if rest[1..].starts_with('{') => {
            let digits = run(&rest[2..], |ch| ch.is_ascii_hexdigit());
            let end = 2 + digits;
            rest[end..].starts_with('}').then_some(())?;
            code(rest.get(2..end), end + 1)
        }
        'u' => code(rest.get(1..5), 5),
        'U' => code(rest.get(1..9), 9),
        _ => None,
    }
}

/// The value of the number `source` starts with, when it is a whole one, and its length with a
/// type suffix such as `u32` or `n`.
fn number(source: &str) -> (Option<u64>, usize) {
    let radix = match source.get(..2).map(str::to_ascii_lowercase).as_deref() {
        Some("0x") => 16,
        Some("0o") => 8,
        Some("0b") => 2,
        _ => return decimal(source),
    };
    let length = 2 + run(&source[2..], |ch| ch.is_digit(radix) || ch == '_');
    let digits = source[2..length].replace('_', "");
    let value = u64::from_str_radix(&digits, radix).ok();
    (
        value.filter(|value| *value <= MAX_NUMBER),
        length + run(&source[length..], is_word_char),
    )
}

fn decimal(source: &str) -> (Option<u64>, usize) {
    let digits = |at: usize| run(&source[at..], |ch| ch.is_ascii_digit() || ch == '_');
    let starts_digit = |at: usize| source[at..].starts_with(|ch: char| ch.is_ascii_digit());
    let mut length = digits(0);
    let mut whole = true;
    if source[length..].starts_with('.') && starts_digit(length + 1) {
        length += 1 + digits(length + 1);
        whole = false;
    }
    if source[length..].starts_with(['e', 'E']) {
        let sign = usize::from(source[length + 1..].starts_with(['+', '-']));
        if starts_digit(length + 1 + sign) {
            length += 1 + sign + digits(length + 1 + sign);
            whole = false;
        }
    }
    let text = source[..length].replace('_', "");
    let value = if whole {
        text.parse().ok()
    } else {
        whole_float(&text)
    };
    (
        value.filter(|value| *value <= MAX_NUMBER),
        length + run(&source[length..], is_word_char),
    )
}

/// The value of a number such as `1e6`, when it is whole.
fn whole_float(text: &str) -> Option<u64> {
    let value: f64 = text.parse().ok()?;
    if value.fract() == 0.0 {
        format!("{value:.0}").parse().ok()
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn literals(source: &str, language: InitLanguage) -> (Vec<u64>, Vec<String>) {
        let mut found = (Vec::new(), Vec::new());
        for token in tokens(source, language) {
            match token {
                Token::Number(number) => found.0.push(number),
                Token::Text(text) => found.1.push(text),
                Token::Word(_) | Token::Mark(_) => {}
            }
        }
        found
    }

    #[test]
    fn literals_are_read_in_each_language() {
        for (language, source, numbers, texts) in [
            (
                InitLanguage::Python,
                "if minutes == 777: # 5 \"no\"\n  x1 = 0x1F + 1_000 + 1e6 + 1.5 + 2.0\n  a = 'it\\'s' + r'\\d' + f'{x} 9' + \"\"\"two\nlines\"\"\" + b\"\\x41\"\n",
                &[777, 31, 1000, 1_000_000, 2][..],
                &["it's", "\\d", "two\nlines", "A"][..],
            ),
            (
                InitLanguage::Rust,
                "fn f<'a>(x: &'a str) -> u32 { /* 1 /* 2 */ 3 */ for _ in 0..10u32 {} match x { \"g\\u{e9}\" => 0b11, r#\"q\"q\"# => 5_u8, _ => 'x' as u32 } } // 7",
                &[0, 10, 3, 5],
                &["g\u{e9}", "q\"q", "x"],
            ),
            (
                InitLanguage::TypeScript,
                "const a = /['\"\\/[/]]+/g; const b = `t${a} 5`; /* 9 */ const c = 'x' + \"y\\n\" + `z`; let d = 10n / 2 / 3; // don't\nreturn <p>don't</p>; 99",
                &[10, 2, 3, 99],
                &["x", "y\n", "z"],
            ),
        ] {
            let found = literals(source, language);
            assert_eq!(found.0, numbers, "{language:?}");
            assert_eq!(found.1, texts, "{language:?}");
        }
    }

    #[test]
    fn numbers_in_inserted_expressions_are_read() {
        for (language, source, numbers, texts) in [
            (
                InitLanguage::Python,
                "a = f\"{x == 777} 5 {{6}} {y[1:2]:>{w + 30}#x} {f'{8}'} {z}\" + 'b'; c = {3: 4}",
                &[777, 1, 2, 30, 8, 3, 4][..],
                &["b"][..],
            ),
            (
                InitLanguage::Python,
                "a = f'''{1}\n{ {'k': 2}['k'] } 9'''\nb = f'{3'\nc = 'd'",
                &[1, 2, 3],
                &["k", "k", "d"],
            ),
            (
                InitLanguage::TypeScript,
                "const a = `5 ${x === 777 ? `in ${ {k: 8}.k } 6` : \"}\"} 7`; const b = {c: 9}; `d`",
                &[777, 8, 9],
                &["}", "d"],
            ),
            (
                InitLanguage::Rust,
                "format!(\"{x} 5 {}\", 6)",
                &[6],
                &["{x} 5 {}"],
            ),
        ] {
            let found = literals(source, language);
            assert_eq!(found.0, numbers, "{source}");
            assert_eq!(found.1, texts, "{source}");
        }
    }

    /// A search for the end of each literal that starts over takes minutes for these.
    #[test]
    fn literals_without_an_end_take_linear_time() {
        let start = std::time::Instant::now();
        for (language, part) in [
            (InitLanguage::Python, "\\\"\"\""),
            (InitLanguage::Python, "\\'"),
            (InitLanguage::Python, "f'{"),
            (InitLanguage::Python, "f'''{'"),
            (InitLanguage::Python, "'\\u{0"),
            (InitLanguage::TypeScript, "\\`"),
            (InitLanguage::TypeScript, "\\\""),
            (InitLanguage::TypeScript, "`${"),
            (InitLanguage::TypeScript, "=\\/"),
            (InitLanguage::TypeScript, "/["),
            (InitLanguage::Rust, "r#\"\\"),
            (InitLanguage::Rust, "\\\""),
            (InitLanguage::Rust, "'\\"),
            (InitLanguage::Rust, "\"\\u{1"),
        ] {
            tokens(&part.repeat(128 * 1024 / part.len()), language);
        }
        let hashes: Vec<_> = (0..400)
            .map(|count| format!("r{}\" ", "#".repeat(count)))
            .collect();
        tokens(&hashes.concat(), InitLanguage::Rust);
        assert!(start.elapsed().as_secs() < 60, "{:?}", start.elapsed());
    }

    #[test]
    fn any_text_ends_without_a_panic() {
        let parts = [
            "\"",
            "'",
            "`",
            "\\",
            "\\u",
            "\\u{",
            "\\x",
            "é",
            "\u{1f600}",
            "0x",
            "1e",
            "1.",
            "9_",
            "r#",
            "b'",
            "f'",
            "'''",
            "/*",
            "//",
            "/",
            "#",
            "${",
            "{",
            "\n",
            "18446744073709551616",
            "a",
        ];
        for language in [
            InitLanguage::Rust,
            InitLanguage::TypeScript,
            InitLanguage::Python,
        ] {
            for first in parts {
                for second in parts {
                    for third in parts {
                        let source = format!("{first}{second}{third}");
                        assert!(tokens(&source, language).len() <= source.len());
                        tokens(&format!("'{source}'"), language);
                    }
                }
            }
        }
    }
}
