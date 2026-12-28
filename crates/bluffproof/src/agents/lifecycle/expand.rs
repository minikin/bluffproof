use std::env;
use std::path::Path;

pub(super) const MAX_SHELL_EXPANSION_DEPTH: usize = 8;

pub(super) fn is_shell_var_name(name: &str) -> bool {
    let mut bytes = name.bytes();
    bytes
        .next()
        .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

/// The hook's own environment stands in for the agent shell's, except for the directory
/// variables, which change as the command runs.
fn lookup_shell_var(cwd: &Path, name: &str) -> Option<String> {
    match name {
        "PWD" => Some(cwd.to_string_lossy().into_owned()),
        "OLDPWD" => None,
        _ => env::var(name).ok(),
    }
}

/// Byte offset of the `}` closing a `${` whose body starts `rest`. Only a nested `${` opens a
/// level: Bash reads a bare `{` inside the braces literally, as in `${X:-{}`. Every return is
/// an ASCII position, so stepping by bytes cannot split a character.
fn matching_brace(rest: &str) -> Option<usize> {
    let bytes = rest.as_bytes();
    let mut depth = 1usize;
    let mut quote = None;
    let mut i = 0;
    while i < bytes.len() {
        let byte = bytes[i];
        if quote == Some(b'\'') {
            if byte == b'\'' {
                quote = None;
            }
        } else if byte == b'\\' {
            i += 1;
        } else if quote == Some(b'"') {
            if byte == b'"' {
                quote = None;
            }
        } else if matches!(byte, b'\'' | b'"') {
            quote = Some(byte);
        } else if bytes[i..].starts_with(b"${") {
            depth += 1;
            i += 1;
        } else if byte == b'}' {
            depth -= 1;
            if depth == 0 {
                return Some(i);
            }
        }
        i += 1;
    }
    None
}

/// What a shell word expansion could not pin down.
#[derive(Default)]
pub(super) struct ExpandFlags {
    /// An unquoted `*` or `?`.
    pub(super) wildcard: bool,
    /// A variable, command substitution or tilde form the hook cannot resolve.
    pub(super) unresolved: bool,
    /// An unquoted `[` or `{`, so a bracket or brace expansion the hook does not expand.
    pub(super) complex: bool,
}

fn expand_braced_var(
    cwd: &Path,
    expr: &str,
    depth: usize,
    allow_unresolved: bool,
    flags: &mut ExpandFlags,
) -> Option<String> {
    let var_len = expr
        .bytes()
        .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
        .count();
    let lhs = &expr[..var_len];
    if !is_shell_var_name(lhs) {
        return None;
    }
    let tail = &expr[var_len..];
    if tail.is_empty() {
        return lookup_shell_var(cwd, lhs);
    }
    if let Some(fallback) = tail.strip_prefix(":-") {
        return match lookup_shell_var(cwd, lhs) {
            Some(val) if !val.is_empty() => Some(val),
            _ => expand_shell_fragment_inner(cwd, fallback, depth + 1, allow_unresolved, flags),
        };
    }
    if let Some(fallback) = tail.strip_prefix('-') {
        return match lookup_shell_var(cwd, lhs) {
            Some(val) => Some(val),
            None => expand_shell_fragment_inner(cwd, fallback, depth + 1, allow_unresolved, flags),
        };
    }
    None
}

fn mark_unresolved(allow_unresolved: bool, flags: &mut ExpandFlags) -> Option<()> {
    if !allow_unresolved {
        return None;
    }
    flags.unresolved = true;
    Some(())
}

fn skip_backtick_subst(bytes: &[u8], mut i: usize) -> usize {
    i += 1;
    while i < bytes.len() {
        if bytes[i] == b'\\' && i + 1 < bytes.len() {
            i += 2;
        } else if bytes[i] == b'`' {
            return i + 1;
        } else {
            i += 1;
        }
    }
    bytes.len()
}

fn skip_paren_subst(bytes: &[u8], mut i: usize) -> usize {
    let mut depth = 1usize;
    i += 2;
    while i < bytes.len() && depth > 0 {
        if bytes[i] == b'\\' && i + 1 < bytes.len() {
            i += 2;
            continue;
        }
        match bytes[i] {
            b'(' => depth += 1,
            b')' => depth -= 1,
            _ => {}
        }
        i += 1;
    }
    i
}

fn expand_dollar_braced(
    cwd: &Path,
    rest: &str,
    i: &mut usize,
    depth: usize,
    allow_unresolved: bool,
    out: &mut String,
    flags: &mut ExpandFlags,
) -> Option<()> {
    let Some(rel_end) = matching_brace(&rest[*i + 2..]) else {
        // An unterminated `${` swallows the rest of the word.
        *i = rest.len();
        return mark_unresolved(allow_unresolved, flags);
    };
    let expr = &rest[*i + 2..*i + 2 + rel_end];
    *i += 2 + rel_end + 1;
    if let Some(val) = expand_braced_var(cwd, expr, depth, allow_unresolved, flags) {
        out.push_str(&val);
    } else {
        mark_unresolved(allow_unresolved, flags)?;
    }
    Some(())
}

fn expand_dollar_name(
    cwd: &Path,
    rest: &str,
    i: &mut usize,
    allow_unresolved: bool,
    out: &mut String,
    flags: &mut ExpandFlags,
) -> Option<()> {
    let bytes = rest.as_bytes();
    let mut end = *i + 2;
    while end < bytes.len() && (bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_') {
        end += 1;
    }
    if let Some(val) = lookup_shell_var(cwd, &rest[*i + 1..end]) {
        out.push_str(&val);
    } else {
        mark_unresolved(allow_unresolved, flags)?;
    }
    *i = end;
    Some(())
}

fn is_special_shell_param(sig: u8) -> bool {
    sig.is_ascii_digit() || matches!(sig, b'@' | b'*' | b'?' | b'#' | b'-' | b'$' | b'!')
}

fn expand_dollar(
    cwd: &Path,
    rest: &str,
    i: &mut usize,
    depth: usize,
    allow_unresolved: bool,
    out: &mut String,
    flags: &mut ExpandFlags,
) -> Option<()> {
    let bytes = rest.as_bytes();
    match bytes.get(*i + 1) {
        Some(b'(') => {
            mark_unresolved(allow_unresolved, flags)?;
            *i = skip_paren_subst(bytes, *i);
        }
        Some(b'{') => expand_dollar_braced(cwd, rest, i, depth, allow_unresolved, out, flags)?,
        Some(&first) if first.is_ascii_alphabetic() || first == b'_' => {
            expand_dollar_name(cwd, rest, i, allow_unresolved, out, flags)?;
        }
        Some(&sig) if is_special_shell_param(sig) => {
            mark_unresolved(allow_unresolved, flags)?;
            *i += 2;
        }
        Some(b'"') => *i += 1,
        _ => {
            out.push('$');
            *i += 1;
        }
    }
    Some(())
}

pub(super) struct ExpandedWord {
    pub(super) text: String,
    pub(super) flags: ExpandFlags,
}

/// Copies the body of an ANSI-C `$'...'` word starting at `i` and returns the offset after the
/// closing quote. Escapes such as `\x57` are not decoded, so they leave the word unresolved.
fn expand_ansi_quote(
    rest: &str,
    mut i: usize,
    out: &mut String,
    flags: &mut ExpandFlags,
) -> Option<usize> {
    let bytes = rest.as_bytes();
    while i < bytes.len() && bytes[i] != b'\'' {
        let skip = usize::from(bytes[i] == b'\\');
        let ch = rest[i + skip..].chars().next()?;
        flags.unresolved |= skip == 1 && !matches!(ch, '\'' | '\\' | '"');
        out.push(ch);
        i += skip + ch.len_utf8();
    }
    Some(i + 1)
}

/// Expands a leading tilde. `~+` is the working directory. `~-` (the previous directory) and
/// `~user` depend on state the hook cannot see.
fn expand_tilde<'f>(
    cwd: &Path,
    fragment: &'f str,
    allow_unresolved: bool,
    out: &mut String,
    flags: &mut ExpandFlags,
) -> Option<&'f str> {
    let Some(after) = fragment.strip_prefix('~') else {
        return Some(fragment);
    };
    let name_len = after.find('/').unwrap_or(after.len());
    let rest = &after[name_len..];
    match &after[..name_len] {
        "" => out.push_str(&env::var("HOME").ok()?),
        "+" => out.push_str(&cwd.to_string_lossy()),
        _ => {
            mark_unresolved(allow_unresolved, flags)?;
            return Some(rest);
        }
    }
    Some(rest)
}

fn step_fragment_escape(rest: &str, i: &mut usize, quote: Option<char>, expanded: &mut String) {
    let next = rest[*i + 1..].chars().next();
    if quote == Some('"') && !next.is_some_and(|c| matches!(c, '"' | '\\' | '$' | '`' | '\n')) {
        expanded.push('\\');
        *i += 1;
    } else if let Some(c) = next {
        if c != '\n' {
            expanded.push(c);
        }
        *i += 1 + c.len_utf8();
    } else {
        *i += 1;
    }
}

fn step_fragment_quote(
    rest: &str,
    bytes: &[u8],
    i: &mut usize,
    quote: &mut Option<char>,
    expanded: &mut String,
    flags: &mut ExpandFlags,
) -> Option<bool> {
    let ch_b = bytes[*i];
    if *quote == Some(ch_b as char) {
        *quote = None;
        *i += 1;
        return Some(true);
    }
    if quote.is_none() && matches!(ch_b, b'\'' | b'"') {
        if ch_b == b'\'' && opens_ansi_quote(bytes, *i) {
            expanded.pop();
            *i = expand_ansi_quote(rest, *i + 1, expanded, flags)?;
        } else {
            *quote = Some(ch_b as char);
            *i += 1;
        }
        return Some(true);
    }
    Some(false)
}

#[expect(
    clippy::too_many_arguments,
    reason = "fragment expansion state passed to avoid duplicating loop logic"
)]
fn step_fragment_subst(
    cwd: &Path,
    rest: &str,
    bytes: &[u8],
    i: &mut usize,
    depth: usize,
    allow_unresolved: bool,
    quote: Option<char>,
    expanded: &mut String,
    flags: &mut ExpandFlags,
) -> Option<bool> {
    if quote == Some('\'') {
        return Some(false);
    }
    let ch_b = bytes[*i];
    if ch_b == b'`' {
        mark_unresolved(allow_unresolved, flags)?;
        *i = skip_backtick_subst(bytes, *i);
        return Some(true);
    }
    if ch_b == b'$' && bytes.get(*i + 1) != Some(&b'\'') {
        expand_dollar(cwd, rest, i, depth, allow_unresolved, expanded, flags)?;
        return Some(true);
    }
    Some(false)
}

fn expand_shell_fragment_inner(
    cwd: &Path,
    fragment: &str,
    depth: usize,
    allow_unresolved: bool,
    flags: &mut ExpandFlags,
) -> Option<String> {
    if depth > MAX_SHELL_EXPANSION_DEPTH {
        return None;
    }
    let mut expanded = String::with_capacity(fragment.len());
    let rest = if depth == 0 {
        expand_tilde(cwd, fragment, allow_unresolved, &mut expanded, flags)?
    } else {
        fragment
    };
    let bytes = rest.as_bytes();
    let mut i = 0;
    let mut quote: Option<char> = None;
    while i < bytes.len() {
        let ch_b = bytes[i];
        if quote != Some('\'') && ch_b == b'\\' {
            step_fragment_escape(rest, &mut i, quote, &mut expanded);
            continue;
        }
        if step_fragment_quote(rest, bytes, &mut i, &mut quote, &mut expanded, flags)?
            || step_fragment_subst(
                cwd,
                rest,
                bytes,
                &mut i,
                depth,
                allow_unresolved,
                quote,
                &mut expanded,
                flags,
            )?
        {
            continue;
        }
        if quote.is_none() {
            flags.wildcard |= matches!(ch_b, b'*' | b'?');
            flags.complex |= matches!(ch_b, b'[' | b'{');
        }
        let ch = rest[i..].chars().next()?;
        expanded.push(ch);
        i += ch.len_utf8();
    }
    Some(expanded)
}

pub(super) fn expand_shell_word(
    cwd: &Path,
    raw: &str,
    allow_unresolved: bool,
) -> Option<ExpandedWord> {
    let mut flags = ExpandFlags::default();
    let text = expand_shell_fragment_inner(cwd, raw, 0, allow_unresolved, &mut flags)?;
    Some(ExpandedWord { text, flags })
}

/// Whether the `'` at `i` opens an ANSI-C `$'...'` quote. It must follow an odd run of unescaped
/// `$`, because `$$` is the shell's PID and `\$` is a literal dollar.
pub(super) fn opens_ansi_quote(bytes: &[u8], i: usize) -> bool {
    let run = bytes[..i].iter().rev().take_while(|&&b| b == b'$').count();
    let escaped = run > 0 && i > run && bytes[i - run - 1] == b'\\';
    (run - usize::from(escaped)) % 2 == 1
}

#[cfg(test)]
mod tests {
    use super::skip_backtick_subst;

    #[test]
    fn skip_backtick_subst_handles_closed_escaped_and_unterminated() {
        assert_eq!(skip_backtick_subst(b"`echo hi`rest", 0), 9);
        assert_eq!(skip_backtick_subst(b"`a\\`b`rest", 0), 6);
        assert_eq!(skip_backtick_subst(b"`unterminated", 0), 13);
    }
}
