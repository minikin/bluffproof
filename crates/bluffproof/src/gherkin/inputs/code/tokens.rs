//! Splits Rust, TypeScript, JavaScript and Python source into words, marks and literals. It
//! accepts any text: what it cannot read becomes marks, and nothing here is an error.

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
}

fn is_word_char(ch: char) -> bool {
    ch.is_alphanumeric() || matches!(ch, '_' | '$')
}

/// The length of the start of `text` whose characters all satisfy `keep`.
fn run(text: &str, keep: impl Fn(char) -> bool) -> usize {
    text.find(|ch| !keep(ch)).unwrap_or(text.len())
}

/// How a text literal is written.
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

impl Reader<'_> {
    fn rest(&self) -> &str {
        &self.source[self.at..]
    }

    fn step(&mut self, next: char) {
        if next.is_whitespace() {
            self.at += next.len_utf8();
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
            InitLanguage::TypeScript => None,
        };
        let Some((opening, how)) = opening else {
            return false;
        };
        let Some((text, length)) = literal(&after[opening..], &how) else {
            return false;
        };
        self.at += skip + opening + length;
        self.found.extend(text.map(Token::Text));
        true
    }

    /// Skips a JavaScript regular expression, whose quotes would start a text.
    fn pattern(&mut self, next: char) -> bool {
        if next != '/' || self.language != InitLanguage::TypeScript || self.after_value() {
            return false;
        }
        let end = pattern_end(self.rest());
        self.at += end.unwrap_or(0);
        end.is_some()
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

/// The length of the regular expression that `source` starts with, when it ends on its line.
fn pattern_end(source: &str) -> Option<usize> {
    let (mut escaped, mut class) = (false, false);
    for (index, ch) in source.char_indices().skip(1) {
        match ch {
            '\n' => return None,
            _ if escaped => escaped = false,
            '\\' => escaped = true,
            '[' | ']' => class = ch == '[',
            '/' if !class => return Some(index + 1),
            _ => {}
        }
    }
    None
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
        let quoted = after[hashes..].starts_with('"');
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

/// The text of a literal whose opening quote is gone, and its length with the closing quote.
/// The text is `None` when its value is not known, and there is no literal when it never ends.
fn literal(source: &str, how: &Quoted) -> Option<(Option<String>, usize)> {
    let mut text = Some(String::new());
    let mut at = 0;
    loop {
        let rest = &source[at..];
        if rest.starts_with(&how.end) {
            return Some((text, at + how.end.len()));
        }
        let ch = rest.chars().next()?;
        if ch == '\n' && !how.lines {
            return None;
        }
        if how.insert.is_some_and(|insert| rest.starts_with(insert)) {
            text = None;
        }
        let (part, length) = if ch == '\\' && !how.raw {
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
            let digits = rest[2..].split_once('}')?.0;
            code(Some(digits), digits.len() + 3)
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
