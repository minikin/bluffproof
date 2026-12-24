//! The one way to stdout and stderr. Names, configuration values and test output come from the
//! project, so all text passes `visible`, which leaves no character that drives a terminal. A
//! closed stdout is an error of the command and not a panic.
//!
//! The macros at the end replace those of the standard library in every module declared after
//! this one, so `println!` is safe to use as it is.

use std::fmt::Write as _;
use std::io::{self, IsTerminal as _, Write as _};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Mutex, MutexGuard, PoisonError};

/// Whether something written to stdout did not arrive.
static LOST: AtomicBool = AtomicBool::new(false);
/// Whether the last line of the terminal is one of `replace_line`. Held during each write.
static STATUS: Mutex<bool> = Mutex::new(false);

/// Takes the line of `replace_line` away, so that other text does not stand behind it.
#[allow(
    clippy::disallowed_methods,
    reason = "the escape sequence is one of this program"
)]
fn clear_line() -> MutexGuard<'static, bool> {
    let mut shown = STATUS.lock().unwrap_or_else(PoisonError::into_inner);
    if std::mem::take(&mut *shown) {
        let _ = io::stderr().write_all(b"\r\x1b[K");
    }
    shown
}

/// Whether a terminal acts on `ch` instead of showing it: control characters such as the escape
/// that starts a color or a title, line separators, and marks that reorder the text around them.
fn acts(ch: char) -> bool {
    match ch {
        '\n' | '\t' => false,
        '\u{2028}'..='\u{202e}' | '\u{2066}'..='\u{2069}' => true,
        _ => ch.is_control(),
    }
}

/// `text` with those characters written as `\u001b`. In a JSON string that is the same
/// character, so one rule serves reports for people and for programs. A line may end in `\r\n`.
pub(crate) fn visible(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars().peekable();
    while let Some(ch) = chars.next() {
        let line_end = ch == '\r' && chars.peek() == Some(&'\n');
        if acts(ch) && !line_end {
            let _ = write!(out, "\\u{:04x}", u32::from(ch));
        } else {
            out.push(ch);
        }
    }
    out
}

/// Writes text to stdout. When it cannot be written, `exit_code` turns that into a failure.
#[allow(
    clippy::disallowed_methods,
    reason = "the one place that writes stdout"
)]
pub(crate) fn stdout(text: &str) {
    let line = clear_line();
    let mut stdout = io::stdout().lock();
    let written = stdout
        .write_all(visible(text).as_bytes())
        .and_then(|()| stdout.flush());
    drop(line);
    if let Err(err) = written
        && !LOST.swap(true, Ordering::Relaxed)
    {
        stderr(&format!("error: cannot write to stdout: {err}\n"));
    }
}

/// Writes text to stderr. There is nowhere left to report that this failed.
#[allow(
    clippy::disallowed_methods,
    reason = "the one place that writes stderr"
)]
pub(crate) fn stderr(text: &str) {
    let _line = clear_line();
    let _ = io::stderr().write_all(visible(text).as_bytes());
}

/// Whether a person reads both stdout and stderr in a terminal that can erase a line.
#[allow(clippy::disallowed_methods, reason = "it writes nothing")]
pub(crate) fn is_terminal() -> bool {
    std::env::var_os("TERM").is_some_and(|term| term != "dumb")
        && io::stdout().is_terminal()
        && io::stderr().is_terminal()
}

/// The columns of the terminal, when it says how many it has.
#[allow(clippy::disallowed_methods, reason = "it writes nothing")]
pub(crate) fn columns() -> Option<usize> {
    let size = rustix::termios::tcgetwinsize(io::stderr()).ok()?;
    Some(usize::from(size.ws_col)).filter(|&columns| columns > 0)
}

/// Shows `text` in the last line of the terminal until something else is written.
#[allow(
    clippy::disallowed_methods,
    reason = "the escape sequence is one of this program"
)]
pub(crate) fn replace_line(text: &str) {
    let mut shown = clear_line();
    *shown = !text.is_empty();
    let _ = io::stderr().write_all(visible(text).as_bytes());
}

/// The exit code of a command that ends with `code`: 2 when its output did not arrive.
pub(crate) fn exit_code(code: i32) -> i32 {
    if LOST.load(Ordering::Relaxed) {
        2
    } else {
        code
    }
}

macro_rules! print {
    ($($arg:tt)*) => { $crate::output::stdout(&::std::format!($($arg)*)) };
}

macro_rules! println {
    () => { $crate::output::stdout("\n") };
    ($($arg:tt)*) => { $crate::output::stdout(&(::std::format!($($arg)*) + "\n")) };
}

macro_rules! eprint {
    ($($arg:tt)*) => { $crate::output::stderr(&::std::format!($($arg)*)) };
}

macro_rules! eprintln {
    () => { $crate::output::stderr("\n") };
    ($($arg:tt)*) => { $crate::output::stderr(&(::std::format!($($arg)*) + "\n")) };
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn characters_that_drive_a_terminal_are_shown_as_text() {
        for (text, shown) in [
            ("\u{1b}[31mred", "\\u001b[31mred"),
            ("\u{1b}]0;title\u{7}", "\\u001b]0;title\\u0007"),
            ("\u{9b}2J\u{7f}\0", "\\u009b2J\\u007f\\u0000"),
            ("gone\rshown", "gone\\u000dshown"),
            ("a\u{202e}b\u{2066}c\u{2028}d", "a\\u202eb\\u2066c\\u2028d"),
            ("one\r\n\ttwo ⚠\u{fe0f} é\n", "one\r\n\ttwo ⚠\u{fe0f} é\n"),
        ] {
            assert_eq!(visible(text), shown);
        }
    }

    #[test]
    fn json_keeps_its_value() {
        let value = serde_json::json!({"name": "\u{1b}[2J \u{9b} \u{7f} \u{202e} \\u001b"});
        let text = serde_json::to_string_pretty(&value).expect("write JSON");
        let shown = visible(&text);
        assert!(!shown.contains(['\u{9b}', '\u{7f}', '\u{202e}']), "{shown}");
        let read: serde_json::Value = serde_json::from_str(&shown).expect("read JSON");
        assert_eq!(read, value);
    }
}
