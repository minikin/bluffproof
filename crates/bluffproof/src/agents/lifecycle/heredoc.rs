use std::collections::{HashSet, VecDeque};
use std::ops::Range;

use super::expand::opens_ansi_quote;
use super::paths::is_patch_tool;
use super::shell_eval::{
    INTERPRETERS, interpreter_run, unmodelled_program, words_after_heredoc_op,
};
use super::shell_scan::{
    Word, WordRole, descriptor_number, shell_program_word_index, shell_statements,
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum HeredocRole {
    SafePatch,
    UnsafePatch,
    DotSource,
    /// A program that reads the body as data, such as `cat`. `quoted` is a quoted delimiter.
    Data {
        quoted: bool,
    },
    /// A program the hook does not know, which may run the body. It is read as shell from an
    /// uncertain directory, so a write it names is a question rather than a denial.
    Foreign,
    /// An interpreter such as `python3` or `node`, which runs the body as a script or hands it to
    /// one. The body is never read as shell. An unquoted body still expands its substitutions in
    /// the local shell. `stdin_program` means the interpreter reads this body as its program on
    /// stdin, so it is read for literal writes like `python3 -c` code. Otherwise it raises a
    /// question at most. `moves_dir` means an option changes the directory the program runs in.
    Code {
        quoted: bool,
        stdin_program: bool,
        moves_dir: bool,
    },
    /// `ssh`, which runs the body on another host. The hook cannot model that side, so it gives
    /// the unsure answer, and an unquoted body still expands its substitutions locally.
    Remote {
        quoted: bool,
    },
    Other,
}

impl HeredocRole {
    /// Whether the delimiter is quoted, for a body that the local shell never runs.
    pub(super) fn unrun_body(self) -> Option<bool> {
        match self {
            Self::Data { quoted } | Self::Code { quoted, .. } | Self::Remote { quoted } => {
                Some(quoted)
            }
            _ => None,
        }
    }
}

/// Programs that run their input, or a heredoc body, as shell. `ssh` is left out: it runs the
/// body on another host, which the hook does not model, so it gets `HeredocRole::Remote`.
const HEREDOC_RUNNERS: [&str; 23] = [
    "bash", "sh", "zsh", "dash", "ksh", "fish", "ash", "busybox", "eval", "xargs", "source", ".",
    "parallel", "su", "at", "batch", "script", "docker", "podman", "kubectl", "chroot", "nsenter",
    "unshare",
];

/// Non-shell programs that run a heredoc body, or their input, as code in another language.
const SCRIPT_RUNNERS: [&str; 3] = ["osascript", "expect", "tclsh"];

/// Programs that only read a heredoc body, so its text never runs as shell.
pub(super) const DATA_PROGRAMS: [&str; 22] = [
    "cat", "tee", "grep", "egrep", "fgrep", "rg", "wc", "head", "tail", "sort", "uniq", "jq", "tr",
    "cut", "diff", "base64", "column", "less", "echo", "printf", "true", ":",
];

struct HeredocSpec {
    delim: String,
    strip_tabs: bool,
    role: HeredocRole,
    op_pos: usize,
    op_end: usize,
}

struct QueuedHeredoc {
    spec: HeredocSpec,
    body_start: Option<usize>,
}

pub(super) struct HeredocSpan {
    pub(super) op_pos: usize,
    pub(super) op_end: usize,
    pub(super) body_start: usize,
    pub(super) body_end: usize,
    pub(super) after_delim: Option<usize>,
    pub(super) role: HeredocRole,
}

#[derive(Default)]
struct DelimCursor {
    delim: String,
    quote: Option<char>,
    any_token: bool,
    delim_quoted: bool,
}

impl DelimCursor {
    fn step(&mut self, line: &str, i: &mut usize) -> Option<bool> {
        let ch = line[*i..].chars().next()?;
        if let Some(q) = self.quote {
            if ch == q {
                self.quote = None;
            } else {
                self.delim.push(ch);
            }
            *i += ch.len_utf8();
        } else if matches!(ch, '\'' | '"') {
            self.any_token = true;
            self.delim_quoted = true;
            self.quote = Some(ch);
            *i += 1;
        } else if ch == '\\' && *i + 1 < line.len() {
            self.any_token = true;
            self.delim_quoted = true;
            let escaped = line[*i + 1..].chars().next()?;
            self.delim.push(escaped);
            *i += 1 + escaped.len_utf8();
        } else if ch.is_ascii_whitespace() || matches!(ch, ';' | '|' | '&' | '>' | '<' | '(' | ')')
        {
            return Some(false);
        } else {
            self.any_token = true;
            self.delim.push(ch);
            *i += ch.len_utf8();
        }
        Some(true)
    }
}

fn parse_heredoc_delimiter(line: &str, mut i: usize) -> Option<(String, usize, bool)> {
    while i < line.len() && matches!(line.as_bytes()[i], b' ' | b'\t') {
        i += 1;
    }
    let mut cursor = DelimCursor::default();
    while i < line.len() {
        if !cursor.step(line, &mut i)? {
            break;
        }
    }
    (cursor.any_token && cursor.quote.is_none() && !cursor.delim.is_empty()).then_some((
        cursor.delim,
        i,
        cursor.delim_quoted,
    ))
}

fn only_redirection_args(args: &[Word]) -> bool {
    let mut skip_target = false;
    for (idx, word) in args.iter().enumerate() {
        if std::mem::take(&mut skip_target) {
            if word.is_redirection() {
                return false;
            }
            continue;
        }
        if word.is_redirection() {
            skip_target = true;
            continue;
        }
        let is_fd = word.role == WordRole::Bare
            && !word.text.is_empty()
            && word.text.bytes().all(|b| b.is_ascii_digit())
            && args.get(idx + 1).is_some_and(Word::is_redirection);
        if !is_fd {
            return false;
        }
    }
    !skip_target
}

fn classify_heredoc_header(
    command: &str,
    st: &mut HeredocScanState,
    op_pos: usize,
    delim_end: usize,
    delim_quoted: bool,
    has_patch_override: bool,
) -> HeredocRole {
    // Only the first operator of a statement is classified, so this parse stays linear overall.
    // Later ones feed the same program, so they read data when the first one does.
    if op_pos < st.stmt_start {
        return HeredocRole::Other;
    }
    if !st.prior_ops.is_empty() {
        return match st.stmt_role {
            Some(HeredocRole::Data { .. }) => HeredocRole::Data {
                quoted: delim_quoted,
            },
            Some(HeredocRole::Foreign) => HeredocRole::Foreign,
            Some(HeredocRole::Code { moves_dir, .. }) => HeredocRole::Code {
                quoted: delim_quoted,
                stdin_program: st.stdin_heredoc == Some(st.prior_ops.len()),
                moves_dir,
            },
            Some(HeredocRole::Remote { .. }) => HeredocRole::Remote {
                quoted: delim_quoted,
            },
            _ => HeredocRole::Other,
        };
    }
    let role = classify_first_heredoc(
        command,
        st,
        op_pos..delim_end,
        delim_quoted,
        has_patch_override,
    );
    st.stmt_role = Some(role);
    role
}

fn classify_patch_heredoc(
    raw_prog: &str,
    has_patch_override: bool,
    stmt_subst: bool,
    delim_quoted: bool,
    args: &[Word],
) -> HeredocRole {
    if !raw_prog.contains('/')
        && !has_patch_override
        && !stmt_subst
        && delim_quoted
        && only_redirection_args(args)
    {
        HeredocRole::SafePatch
    } else {
        HeredocRole::UnsafePatch
    }
}

fn classify_interpreter_heredoc(
    command: &str,
    st: &mut HeredocScanState,
    op: Range<usize>,
    cleaned: &str,
    bare_prog: &str,
    args: &[Word],
    delim_quoted: bool,
) -> HeredocRole {
    // A pipe after an interpreter carries its output, not the body, so the body stays code
    // the hook cannot model.
    let line_end = st.cur_line_end(command, op.start);
    let after = words_after_heredoc_op(&command[op.end..line_end]);
    let (args, fd) = strip_heredoc_fd(cleaned, args);
    let run = interpreter_run(bare_prog, args, &after);
    st.stdin_heredoc = None;
    if run.stdin_program {
        let mut tracker = StdinTracker::default();
        tracker.apply(args);
        tracker.open_heredoc(fd);
        tracker.apply(&after);
        if let Some(StdinSource::Heredoc(at)) = tracker.stdin() {
            st.stdin_heredoc = Some(at);
        }
    }
    HeredocRole::Code {
        quoted: delim_quoted,
        stdin_program: st.stdin_heredoc == Some(0),
        moves_dir: run.moves_dir,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "program classification carries scanner state and header bounds"
)]
fn classify_heredoc_program(
    command: &str,
    st: &mut HeredocScanState,
    op: Range<usize>,
    cleaned: &str,
    raw_prog: &str,
    args: &[Word],
    delim_quoted: bool,
    has_patch_override: bool,
) -> HeredocRole {
    let bare_prog = raw_prog.rsplit('/').next().unwrap_or("");
    if is_patch_tool(bare_prog) {
        classify_patch_heredoc(
            raw_prog,
            has_patch_override,
            st.stmt_subst,
            delim_quoted,
            args,
        )
    } else if matches!(raw_prog, "." | "source") {
        HeredocRole::DotSource
    } else if raw_prog.contains(['$', '`'])
        || HEREDOC_RUNNERS.contains(&bare_prog)
        || st.defined.contains(raw_prog)
        || st.defined.contains(bare_prog)
    {
        HeredocRole::Other
    } else if INTERPRETERS.contains(&bare_prog) || SCRIPT_RUNNERS.contains(&bare_prog) {
        classify_interpreter_heredoc(command, st, op, cleaned, bare_prog, args, delim_quoted)
    } else if bare_prog == "ssh" {
        // A pipe after ssh carries the remote side's output, which the hook cannot model either.
        HeredocRole::Remote {
            quoted: delim_quoted,
        }
    } else if st.line_feeds_program(command, op.start) {
        HeredocRole::Other
    } else if bare_prog == "git" || DATA_PROGRAMS.contains(&bare_prog) {
        HeredocRole::Data {
            quoted: delim_quoted,
        }
    } else {
        HeredocRole::Foreign
    }
}

fn classify_first_heredoc(
    command: &str,
    st: &mut HeredocScanState,
    op: Range<usize>,
    delim_quoted: bool,
    has_patch_override: bool,
) -> HeredocRole {
    let cleaned = command[st.stmt_start..op.start]
        .replace("\\\r\n", " ")
        .replace("\\\n", " ");
    let (outer, inner) = innermost_subst(&cleaned).unwrap_or(("", &cleaned));
    if runs_its_input(outer) {
        return HeredocRole::Other;
    }
    let statements = shell_statements(inner);
    let [words] = statements.as_slice() else {
        return HeredocRole::Other;
    };
    let Some(prog_idx) = shell_program_word_index(words) else {
        return HeredocRole::Other;
    };
    classify_heredoc_program(
        command,
        st,
        op,
        &cleaned,
        words[prog_idx].as_str(),
        &words[prog_idx + 1..],
        delim_quoted,
        has_patch_override,
    )
}

/// Splits the descriptor number written right before a statement's first heredoc operator, as
/// the `3` in `python3 - 3<<'EOF'`, off the words before it. Returns the other words and the
/// descriptor the heredoc opens.
fn strip_heredoc_fd<'w>(header: &str, args: &'w [Word]) -> (&'w [Word], u32) {
    match args.split_last() {
        Some((last, rest))
            if header.ends_with(|c: char| c.is_ascii_digit())
                && last.role == WordRole::Bare
                && last.raw == last.text
                && last.text.bytes().all(|b| b.is_ascii_digit()) =>
        {
            (rest, descriptor_number(&last.text))
        }
        _ => (args, 0),
    }
}

/// Input a statement's own redirections give a descriptor.
#[derive(Clone, Copy)]
pub(super) enum StdinSource {
    /// The statement's heredoc at this position, counted from 0.
    Heredoc(usize),
    /// The here-string whose text is the word at this index.
    HereString(usize),
}

/// Follows a statement's redirections left to right, as the shell applies them, so the last one
/// onto a descriptor wins and `<&3` copies whatever descriptor 3 holds at that point.
#[derive(Default)]
pub(super) struct StdinTracker {
    fds: Vec<(u32, StdinSource)>,
    heredocs: usize,
}

impl StdinTracker {
    fn source(&self, fd: u32) -> Option<StdinSource> {
        self.fds
            .iter()
            .find(|(open, _)| *open == fd)
            .map(|&(_, source)| source)
    }

    fn set(&mut self, fd: u32, source: Option<StdinSource>) {
        self.fds.retain(|(open, _)| *open != fd);
        self.fds.extend(source.map(|source| (fd, source)));
    }

    fn open_heredoc(&mut self, fd: u32) {
        self.set(fd, Some(StdinSource::Heredoc(self.heredocs)));
        self.heredocs += 1;
    }

    /// Applies the redirections among `words`. A file, a closed descriptor or one the
    /// statement does not open is input the hook does not track.
    pub(super) fn apply(&mut self, words: &[Word]) {
        for (at, word) in words.iter().enumerate() {
            if !word.is_redirection() {
                continue;
            }
            let fd = word.redirect.fd;
            let target = words.get(at + 1).filter(|next| !next.is_redirection());
            if word.redirect.heredoc {
                self.open_heredoc(fd);
            } else if word.redirect.dup {
                let from = target
                    .map(Word::as_str)
                    .filter(|text| !text.is_empty() && text.bytes().all(|b| b.is_ascii_digit()))
                    .and_then(|text| self.source(descriptor_number(text)));
                self.set(fd, from);
            } else if word.as_str() == "<<<" {
                self.set(fd, target.map(|_| StdinSource::HereString(at + 1)));
            } else {
                self.set(fd, None);
            }
        }
    }

    pub(super) fn stdin(&self) -> Option<StdinSource> {
        self.source(0)
    }
}

/// Names the command defines as functions or aliases, which may run a heredoc they are fed
/// whatever program they shadow. One pass, so the scan stays linear.
fn defined_names(command: &str) -> HashSet<String> {
    let bytes = command.as_bytes();
    let name_char = |b: u8| !b.is_ascii_whitespace() && !b";|&()<>\"'`$={}".contains(&b);
    let mut names = HashSet::new();
    for (at, _) in command.match_indices('(') {
        let after = command[at + 1..].trim_start_matches([' ', '\t']);
        if !after.starts_with(')') {
            continue;
        }
        let end = command[..at].trim_end_matches([' ', '\t']).len();
        let start = bytes[..end]
            .iter()
            .rposition(|&b| !name_char(b))
            .map_or(0, |pos| pos + 1);
        if start < end {
            names.insert(command[start..end].to_owned());
        }
    }
    for keyword in ["function ", "alias "] {
        for (at, _) in command.match_indices(keyword) {
            let rest = command[at + keyword.len()..].trim_start();
            let len = rest.bytes().take_while(|&b| name_char(b)).count();
            if len > 0 {
                names.insert(rest[..len].to_owned());
            }
        }
    }
    names
}

/// Splits a heredoc header at its innermost open `$(`, `<(`, `>(` or `(`, because the program
/// that reads the body is the one inside it, as in `git commit -m "$(cat <<'EOF'`.
fn innermost_subst(header: &str) -> Option<(&str, &str)> {
    let mut opens = Vec::new();
    for (i, b) in header.bytes().enumerate() {
        match b {
            b'(' => opens.push(i),
            b')' => {
                opens.pop();
            }
            _ => {}
        }
    }
    let open = *opens.last()?;
    let start = if open > 0 && matches!(header.as_bytes()[open - 1], b'$' | b'<' | b'>') {
        open - 1
    } else {
        open
    };
    Some((&header[..start], &header[open + 1..]))
}

/// Whether the statement around a substitution runs the substitution's output as code, as
/// `bash -c "$(cat <<EOF` and `eval "$(cat <<EOF` do.
fn runs_its_input(outer: &str) -> bool {
    let outer = outer.trim_end().trim_end_matches('"');
    shell_statements(outer)
        .iter()
        .any(|words| unmodelled_program(words))
}

fn consume_heredoc_queue(
    command: &str,
    mut pos: usize,
    queue: &mut VecDeque<QueuedHeredoc>,
    spans: &mut Vec<HeredocSpan>,
) -> usize {
    for raw_line in command[pos..].split_inclusive('\n') {
        let line_start = pos;
        let line_end = line_start + raw_line.len();
        pos = line_end;
        let line = raw_line.trim_end_matches(['\r', '\n']);
        let Some(front) = queue.front_mut() else {
            return line_start;
        };
        let body_start = *front.body_start.get_or_insert(line_start);
        let candidate = if front.spec.strip_tabs {
            line.trim_start_matches('\t')
        } else {
            line
        };
        if candidate == front.spec.delim {
            let Some(closed) = queue.pop_front() else {
                break;
            };
            spans.push(HeredocSpan {
                op_pos: closed.spec.op_pos,
                op_end: closed.spec.op_end,
                body_start,
                body_end: line_start,
                after_delim: Some(line_end),
                role: closed.spec.role,
            });
            if queue.is_empty() {
                return line_end;
            }
        }
    }
    if let Some(open) = queue.front()
        && let Some(body_start) = open.body_start
    {
        spans.push(HeredocSpan {
            op_pos: open.spec.op_pos,
            op_end: open.spec.op_end,
            body_start,
            body_end: command.len(),
            after_delim: None,
            role: open.spec.role,
        });
    }
    queue.clear();
    command.len()
}

/// Positions of the `[` brackets on one line whose matching `]` is followed by `=` or `+=`.
/// One pass per line keeps the scan linear for inputs such as `a[a[a[...`.
fn array_assign_opens(bytes: &[u8], line: Range<usize>) -> Vec<usize> {
    let mut opens = Vec::new();
    let mut stack = Vec::new();
    let mut j = line.start;
    while j < line.end {
        match bytes[j] {
            b'\\' if j + 1 < line.end => {
                j += 2;
                continue;
            }
            b'[' => stack.push(j),
            b']' => {
                if let Some(open) = stack.pop()
                    && (bytes.get(j + 1) == Some(&b'=') || bytes[j + 1..].starts_with(b"+="))
                {
                    opens.push(open);
                }
            }
            _ => {}
        }
        j += 1;
    }
    opens.sort_unstable();
    opens
}

struct HeredocScanState {
    quote: Option<char>,
    ansi: bool,
    arith_parens: Vec<(usize, bool)>,
    arith_brackets: usize,
    param_braces: usize,
    subscripts: usize,
    paren_stack: Vec<bool>,
    closed_cmd_subst_at: Option<usize>,
    stmt_start: usize,
    stmt_subst: bool,
    stmt_word_has_assign: bool,
    line_end: usize,
    assign_line_end: Option<usize>,
    assign_opens: Vec<usize>,
    prior_ops: Vec<Range<usize>>,
    /// The role of the statement's first heredoc.
    stmt_role: Option<HeredocRole>,
    /// Which of the statement's heredocs, counted from 0, an interpreter reads as its program.
    stdin_heredoc: Option<usize>,
    line_start: usize,
    /// Whether the line starting at the given offset pipes or substitutes into another program.
    feeds_line: Option<(usize, bool)>,
    /// Functions and aliases the command defines.
    defined: HashSet<String>,
}

impl HeredocScanState {
    fn new() -> Self {
        Self {
            quote: None,
            ansi: false,
            arith_parens: Vec::new(),
            arith_brackets: 0,
            param_braces: 0,
            subscripts: 0,
            paren_stack: Vec::new(),
            closed_cmd_subst_at: None,
            stmt_start: 0,
            stmt_subst: false,
            stmt_word_has_assign: false,
            line_end: 0,
            assign_line_end: None,
            assign_opens: Vec::new(),
            prior_ops: Vec::new(),
            stmt_role: None,
            stdin_heredoc: None,
            line_start: 0,
            feeds_line: None,
            defined: HashSet::new(),
        }
    }

    fn has_array_assign_close(&mut self, command: &str, open_bracket: usize) -> bool {
        let line_end = self.cur_line_end(command, open_bracket);
        if self.assign_line_end != Some(line_end) {
            let line_start = command[..open_bracket].rfind('\n').map_or(0, |n| n + 1);
            self.assign_opens = array_assign_opens(command.as_bytes(), line_start..line_end);
            self.assign_line_end = Some(line_end);
        }
        self.assign_opens.binary_search(&open_bracket).is_ok()
    }

    /// Whether the heredoc's line hands data on to another program through a pipe or a process
    /// substitution, which may run the body.
    fn line_feeds_program(&mut self, command: &str, op_pos: usize) -> bool {
        if let Some((start, answer)) = self.feeds_line
            && start == self.line_start
        {
            return answer;
        }
        let end = self.cur_line_end(command, op_pos);
        let line = &command[self.line_start..end];
        let answer = line.contains('|') || line.contains("<(") || line.contains(">(");
        self.feeds_line = Some((self.line_start, answer));
        answer
    }

    fn cur_line_end(&mut self, command: &str, i: usize) -> usize {
        if self.line_end <= i {
            self.line_end = command[i..].find('\n').map_or(command.len(), |n| i + n);
        }
        self.line_end
    }

    fn reset_stmt(&mut self, pos: usize) {
        self.stmt_start = pos;
        self.stmt_subst = false;
        self.stmt_word_has_assign = true;
        self.prior_ops.clear();
        self.stmt_role = None;
        self.stdin_heredoc = None;
        if self.param_braces == 0 {
            self.subscripts = 0;
        }
    }

    fn advance_step(bytes: &[u8], i: &mut usize) {
        *i += if bytes[*i..].starts_with(b"<<") { 2 } else { 1 };
    }

    fn try_enter_paren_arith(&mut self, bytes: &[u8], i: &mut usize) -> bool {
        if bytes[*i..].starts_with(b"$((") || bytes[*i..].starts_with(b"((") {
            self.stmt_subst = true;
            let expansion = bytes[*i] == b'$';
            self.arith_parens.push((0, expansion));
            *i += if expansion { 3 } else { 2 };
            return true;
        }
        false
    }

    // A `#` right after an expansion such as `$((1))`, `$[1]` or `<(cmd)` continues the word,
    // so it does not start a comment. Only a `((...))` command ends the word.
    fn step_arith(&mut self, bytes: &[u8], i: &mut usize) -> bool {
        if let Some((top, expansion)) = self.arith_parens.last_mut() {
            if bytes[*i] == b'(' {
                *top += 1;
            } else if bytes[*i] == b')' {
                if *top > 0 {
                    *top -= 1;
                } else if bytes[*i..].starts_with(b"))") {
                    if *expansion {
                        self.closed_cmd_subst_at = Some(*i + 1);
                    }
                    self.arith_parens.pop();
                    *i += 2;
                    return true;
                }
            }
            Self::advance_step(bytes, i);
            return true;
        }
        if self.arith_brackets > 0 {
            if self.try_enter_paren_arith(bytes, i) {
                return true;
            }
            if bytes[*i] == b'[' {
                self.arith_brackets += 1;
            } else if bytes[*i] == b']' {
                self.arith_brackets -= 1;
                if self.arith_brackets == 0 {
                    self.closed_cmd_subst_at = Some(*i);
                }
            }
            Self::advance_step(bytes, i);
            return true;
        }
        false
    }

    fn try_enter_arith(&mut self, bytes: &[u8], i: &mut usize) -> bool {
        if self.try_enter_paren_arith(bytes, i) {
            return true;
        }
        if bytes[*i..].starts_with(b"$[") {
            self.stmt_subst = true;
            self.arith_brackets += 1;
            *i += 2;
            return true;
        }
        false
    }

    fn step_param_brace(&mut self, bytes: &[u8], i: &mut usize) -> bool {
        if bytes[*i..].starts_with(b"${") {
            self.stmt_subst = true;
            self.param_braces += 1;
            *i += 2;
            return true;
        }
        if self.param_braces > 0 {
            match bytes[*i] {
                b'{' => self.param_braces += 1,
                b'}' => self.param_braces -= 1,
                b'[' => self.subscripts += 1,
                b']' => self.subscripts = self.subscripts.saturating_sub(1),
                _ => {}
            }
            Self::advance_step(bytes, i);
            return true;
        }
        false
    }

    fn step_param_or_subscript(&mut self, command: &str, i: &mut usize) -> bool {
        let bytes = command.as_bytes();
        if self.step_param_brace(bytes, i) {
            return true;
        }
        if self.subscripts > 0 {
            match bytes[*i] {
                b'[' => self.subscripts += 1,
                b']' => self.subscripts -= 1,
                _ => {}
            }
            Self::advance_step(bytes, i);
            return true;
        }
        if bytes[*i] == b'['
            && self.stmt_word_has_assign
            && *i > 0
            && (bytes[*i - 1].is_ascii_alphanumeric()
                || matches!(bytes[*i - 1], b'_' | b']' | b'}'))
            && self.has_array_assign_close(command, *i)
        {
            self.subscripts = 1;
            *i += 1;
            return true;
        }
        false
    }

    fn step_paren(&mut self, bytes: &[u8], i: &mut usize) -> bool {
        let ch = bytes[*i];
        if bytes[*i..].starts_with(b"$(") {
            self.stmt_subst = true;
            self.paren_stack.push(true);
            *i += 2;
            return true;
        }
        if ch == b'(' {
            self.stmt_subst = true;
            let process_subst = *i > 0 && matches!(bytes[*i - 1], b'<' | b'>');
            self.paren_stack.push(process_subst);
            *i += 1;
            return true;
        }
        if ch == b')' {
            self.stmt_subst = true;
            if self.paren_stack.pop() == Some(true) {
                self.closed_cmd_subst_at = Some(*i);
            }
            *i += 1;
            return true;
        }
        false
    }

    fn step_paren_or_sep(&mut self, bytes: &[u8], i: &mut usize) -> bool {
        if self.step_paren(bytes, i) {
            return true;
        }
        let ch = bytes[*i];
        let is_fd_amp = ch == b'&' && *i > 0 && matches!(bytes[*i - 1], b'>' | b'<');
        if matches!(ch, b';' | b'|') || (ch == b'&' && !is_fd_amp) {
            *i += if ch != b';' && bytes.get(*i + 1) == Some(&ch) {
                2
            } else {
                1
            };
            self.reset_stmt(*i);
            return true;
        }
        false
    }

    fn step_escape(&self, command: &str, bytes: &[u8], i: &mut usize) -> bool {
        if (self.quote != Some('\'') || self.ansi) && bytes[*i] == b'\\' {
            if bytes[*i..].starts_with(b"\\\r\n") || bytes[*i..].starts_with(b"\\\n") {
                *i += if bytes[*i + 1] == b'\r' { 3 } else { 2 };
                return true;
            }
            if let Some(esc) = command[*i + 1..].chars().next() {
                *i += 1 + esc.len_utf8();
                return true;
            }
        }
        false
    }

    fn step_quote(&mut self, bytes: &[u8], i: &mut usize) -> bool {
        let ch = bytes[*i];
        if let Some(q) = self.quote {
            if ch as char == q {
                self.quote = None;
                self.ansi = false;
            }
            *i += 1;
            return true;
        }
        if matches!(ch, b'\'' | b'"') {
            self.quote = Some(ch as char);
            self.ansi = ch == b'\'' && opens_ansi_quote(bytes, *i);
            *i += 1;
            return true;
        }
        false
    }

    fn step_comment(&mut self, command: &str, bytes: &[u8], i: &mut usize) -> bool {
        if bytes[*i] == b'#'
            && (*i == 0
                || bytes[*i - 1].is_ascii_whitespace()
                || matches!(bytes[*i - 1], b';' | b'|' | b'&' | b'(')
                || (bytes[*i - 1] == b')' && self.closed_cmd_subst_at != Some(*i - 1)))
        {
            *i = self.cur_line_end(command, *i);
            return true;
        }
        false
    }
}

fn try_queue_heredoc(
    command: &str,
    i: usize,
    has_patch_override: bool,
    st: &mut HeredocScanState,
    queue: &mut VecDeque<QueuedHeredoc>,
) -> Option<usize> {
    let bytes = command.as_bytes();
    if bytes.get(i + 2) == Some(&b'<') {
        let mut end = i + 3;
        while bytes.get(end) == Some(&b'<') {
            end += 1;
        }
        return Some(end);
    }
    let strip_tabs = bytes.get(i + 2) == Some(&b'-');
    let line_end = st.cur_line_end(command, i);
    let after_op = i + if strip_tabs { 3 } else { 2 };
    let (delim, end, delim_quoted) = parse_heredoc_delimiter(&command[..line_end], after_op)?;
    let role = classify_heredoc_header(command, st, i, end, delim_quoted, has_patch_override);
    st.prior_ops.push(i..end);
    queue.push_back(QueuedHeredoc {
        spec: HeredocSpec {
            delim,
            strip_tabs,
            role,
            op_pos: i,
            op_end: end,
        },
        body_start: None,
    });
    Some(end)
}

fn step_heredoc_plain_or_op(
    command: &str,
    bytes: &[u8],
    i: &mut usize,
    has_patch_override: bool,
    st: &mut HeredocScanState,
    queue: &mut VecDeque<QueuedHeredoc>,
) {
    let ch = bytes[*i];
    if matches!(ch, b' ' | b'\t') {
        st.stmt_word_has_assign = *i == st.stmt_start;
    }
    if matches!(ch, b'$' | b'`' | b'{' | b'}') {
        st.stmt_subst = true;
    }
    if bytes[*i..].starts_with(b"<<")
        && let Some(next) = try_queue_heredoc(command, *i, has_patch_override, st, queue)
    {
        *i = next;
        return;
    }
    *i += command[*i..].chars().next().map_or(1, char::len_utf8);
}

pub(super) fn find_heredocs(command: &str, has_patch_override: bool) -> Vec<HeredocSpan> {
    let bytes = command.as_bytes();
    let mut spans = Vec::new();
    let mut queue = VecDeque::new();
    let mut i = 0;
    let mut st = HeredocScanState::new();
    st.stmt_word_has_assign = true;
    if command.contains("<<") {
        st.defined = defined_names(command);
    }
    while i < bytes.len() {
        if st.step_escape(command, bytes, &mut i)
            || st.step_quote(bytes, &mut i)
            || st.step_arith(bytes, &mut i)
            || st.try_enter_arith(bytes, &mut i)
        {
            continue;
        }
        if bytes[i] == b'\n' {
            i += 1;
            if !queue.is_empty() {
                i = consume_heredoc_queue(command, i, &mut queue, &mut spans);
            }
            st.line_start = i;
            st.reset_stmt(i);
            continue;
        }
        if st.step_param_or_subscript(command, &mut i)
            || st.step_comment(command, bytes, &mut i)
            || st.step_paren_or_sep(bytes, &mut i)
        {
            continue;
        }
        step_heredoc_plain_or_op(
            command,
            bytes,
            &mut i,
            has_patch_override,
            &mut st,
            &mut queue,
        );
    }
    spans
}
