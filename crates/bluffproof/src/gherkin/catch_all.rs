//! Finds code in a parity adapter that catches every error. Such code can turn a crash of the
//! implementation into an answer. It looks at the text only, so it gives a warning and no error.

use std::ops::Range;

use crate::verify::InitLanguage;

/// Where `code` catches every error and lets none through. `code` has no comments and literals.
pub(super) fn find(code: &str, language: InitLanguage) -> Option<usize> {
    match language {
        InitLanguage::Python => python(code),
        InitLanguage::TypeScript => typescript(code),
        InitLanguage::Go => (words(code).find(|word| &code[word.clone()] == "recover"))
            .filter(|_| !has_word(code, &["panic"]))
            .map(|word| word.start),
        InitLanguage::Rust => (words(code).find(|word| &code[word.clone()] == "catch_unwind"))
            .filter(|_| !has_word(code, &["resume_unwind"]))
            .map(|word| word.start),
    }
}

fn words(code: &str) -> impl Iterator<Item = Range<usize>> {
    let is_word = |ch: char| ch.is_alphanumeric() || matches!(ch, '_' | '$');
    let mut at = 0;
    std::iter::from_fn(move || {
        let start = at + code[at..].find(is_word)?;
        let length = code[start..].find(|ch| !is_word(ch));
        at = length.map_or(code.len(), |length| start + length);
        Some(start..at)
    })
}

fn has_word(code: &str, wanted: &[&str]) -> bool {
    words(code).any(|word| wanted.contains(&&code[word]))
}

/// The end of the bracket that opens at `start`.
fn bracket_end(code: &str, start: usize) -> usize {
    let mut depth = 0_usize;
    for (at, byte) in code.bytes().enumerate().skip(start) {
        match byte {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return at + 1;
                }
            }
            _ => {}
        }
    }
    code.len()
}

fn python(code: &str) -> Option<usize> {
    const EVERY_ERROR: [&str; 2] = ["Exception", "BaseException"];
    words(code)
        .map(|word| (word.start, &code[word.clone()], word.end))
        .find_map(|(start, word, end)| {
            let found = match word {
                "suppress" => has_word(&code[end..bracket_end(code, end)], &EVERY_ERROR),
                "except" => {
                    let colon = end + code[end..].find(':')?;
                    let clause = &code[end..colon];
                    let every = words(clause).next().is_none() || has_word(clause, &EVERY_ERROR);
                    every && !has_word(python_body(code, start, colon + 1), &["raise"])
                }
                _ => false,
            };
            found.then_some(start)
        })
}

/// The rest of the line and the lines below it that are indented deeper than `clause`.
fn python_body(code: &str, clause: usize, from: usize) -> &str {
    let depth = |line: &str| line.len() - line.trim_start().len();
    let line_start = code[..clause].rfind('\n').map_or(0, |at| at + 1);
    let own = depth(&code[line_start..]);
    let mut end = from;
    for (index, line) in code[from..].split_inclusive('\n').enumerate() {
        if index > 0 && !line.trim().is_empty() && depth(line) <= own {
            break;
        }
        end += line.len();
    }
    &code[from..end]
}

/// A `catch` of TypeScript takes every error, so what counts is whether it throws any of them on.
fn typescript(code: &str) -> Option<usize> {
    words(code)
        .filter(|word| &code[word.clone()] == "catch")
        .find(|word| {
            let next = |from: usize| {
                code[from..]
                    .find(|ch: char| !ch.is_whitespace())
                    .map(|at| from + at)
            };
            let Some(mut open) = next(word.end) else {
                return false;
            };
            let is_method = code[..word.start].trim_end().ends_with('.');
            if !is_method && code[open..].starts_with('(') {
                let Some(block) = next(bracket_end(code, open)) else {
                    return false;
                };
                open = block;
            }
            let is_handler = code[open..].starts_with(if is_method { '(' } else { '{' });
            is_handler && !has_word(&code[open..bracket_end(code, open)], &["throw"])
        })
        .map(|word| word.start)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_code_that_hides_every_error_is_found() {
        use InitLanguage::{Go, Python, Rust, TypeScript};
        for (language, code, expected) in [
            (
                Python,
                "def evaluate(v):\n    try:\n        return f(v)\n    except:\n        return {}\n",
                true,
            ),
            (
                Python,
                "try:\n    x\nexcept Exception:\n    pass\nraise y\n",
                true,
            ),
            (
                Python,
                "try:\n    x\nexcept (ValueError, BaseException) as error: pass\n",
                true,
            ),
            (
                Python,
                "with contextlib.suppress(Exception):\n    x\n",
                true,
            ),
            (Python, "try:\n    x\nexcept ValueError:\n    pass\n", false),
            (
                Python,
                "try:\n    x\nexcept MyException as error:\n    pass\n",
                false,
            ),
            (
                Python,
                "try:\n    x\nexcept Exception as error:\n\n    if y:\n        z\n    raise\n",
                false,
            ),
            (Python, "exceptional = Exception\n", false),
            (
                TypeScript,
                "try { return f(x); } catch { return null; }",
                true,
            ),
            (
                TypeScript,
                "try { return f(x); }\ncatch (error) { return { ok: false }; }\nthrow y;",
                true,
            ),
            (TypeScript, "return f(x).catch(() => null);", true),
            (
                TypeScript,
                "try { f(); } catch (error) { if (error instanceof Full) return 1; throw error; }",
                false,
            ),
            (TypeScript, "f().catch((error) => { throw error; });", false),
            (TypeScript, "const { catch: caught } = rules;", false),
            (Rust, "std::panic::catch_unwind(|| f(x)).unwrap_or(0)", true),
            (
                Rust,
                "match catch_unwind(f) { Err(e) => resume_unwind(e), Ok(v) => v }",
                false,
            ),
            (Rust, "f(x).unwrap_or(0)", false),
            (Go, "defer func() { recover() }()", true),
            (
                Go,
                "defer func() { if cause := recover(); cause != errFull { panic(cause) } }()",
                false,
            ),
            (Go, "store.recovered()", false),
        ] {
            assert_eq!(find(code, language).is_some(), expected, "{code}");
        }
    }

    #[test]
    fn unfinished_code_is_read_to_its_end() {
        for language in [
            InitLanguage::Python,
            InitLanguage::TypeScript,
            InitLanguage::Rust,
            InitLanguage::Go,
        ] {
            for code in [
                "",
                "except",
                "try: x\nexcept é",
                "catch",
                "catch (",
                "x.catch(",
                "suppress",
                "suppress(",
            ] {
                let _ = find(code, language);
            }
        }
    }
}
