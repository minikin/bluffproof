use std::borrow::Cow;
use std::cell::{Cell, RefCell};
use std::env;
use std::fs;
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::rc::Rc;

use super::expand::{
    MAX_SHELL_EXPANSION_DEPTH, expand_shell_word, is_shell_var_name, opens_ansi_quote,
};
use super::heredoc::{HeredocRole, HeredocSpan, find_heredocs};
use super::paths::{ClassifiedTarget, is_patch_tool};
use super::shell_eval::{
    MAX_OPERAND_WALK_ENTRIES, inline_script_writes, resolve_literal, script_paths,
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum WordRole {
    Bare,
    Quoted,
    Redirect,
}

pub(super) struct Word {
    pub(super) text: String,
    pub(super) raw: String,
    pub(super) role: WordRole,
    /// Which descriptor a redirection opens. Default for any other word.
    pub(super) redirect: RedirectFd,
}

/// What a redirection opens, which decides where an interpreter reads its program from.
#[derive(Clone, Copy, Default)]
pub(super) struct RedirectFd {
    /// The descriptor it opens: the number written before it, else 0 for input and 1 for output.
    pub(super) fd: u32,
    /// It is a heredoc, `<<` or `<<-`.
    pub(super) heredoc: bool,
    /// It copies the descriptor its target names, as `<&3` and `>&2` do.
    pub(super) dup: bool,
}

impl RedirectFd {
    fn output(dup: bool) -> Self {
        Self {
            fd: 1,
            heredoc: false,
            dup,
        }
    }
}

/// A descriptor number too large to parse names no descriptor a heredoc can open.
pub(super) fn descriptor_number(digits: &str) -> u32 {
    digits.parse().unwrap_or(u32::MAX)
}

impl Word {
    pub(super) fn as_str(&self) -> &str {
        &self.text
    }

    pub(super) fn raw_str(&self) -> &str {
        &self.raw
    }

    pub(super) fn is_redirection(&self) -> bool {
        self.role == WordRole::Redirect
    }
}

/// The control operator before or after a statement. The start and end of a command count as
/// `Semi`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Sep {
    Semi,
    And,
    Or,
    Pipe,
    Background,
}

pub(super) struct ScannedStmt {
    pub(super) end: usize,
    pub(super) before: Sep,
    pub(super) after: Sep,
    pub(super) words: Vec<Word>,
}

struct StatementScanner {
    statements: Vec<ScannedStmt>,
    statement: Vec<Word>,
    word: String,
    raw: String,
    role: WordRole,
    quote: Option<char>,
    ansi: bool,
    escaped: bool,
    subst_depth: usize,
    backtick: bool,
    sep: SepState,
}

/// The last control operator, and whether no word has followed it yet, which tells `||` and
/// `&&` from `|` and `&`.
#[derive(Clone, Copy)]
struct SepState {
    last: Sep,
    fresh: bool,
}

impl StatementScanner {
    fn new() -> Self {
        Self {
            statements: Vec::new(),
            statement: Vec::new(),
            word: String::new(),
            raw: String::new(),
            role: WordRole::Bare,
            quote: None,
            ansi: false,
            escaped: false,
            subst_depth: 0,
            backtick: false,
            sep: SepState {
                last: Sep::Semi,
                fresh: false,
            },
        }
    }

    fn push_word(&mut self) {
        if !self.word.is_empty() || self.role == WordRole::Quoted {
            self.statement.push(Word {
                text: std::mem::take(&mut self.word),
                raw: std::mem::take(&mut self.raw),
                role: self.role,
                redirect: RedirectFd::default(),
            });
        } else {
            self.raw.clear();
        }
        self.role = WordRole::Bare;
    }

    fn push_stmt(&mut self, end: usize, words: Vec<Word>) {
        self.statements.push(ScannedStmt {
            end,
            before: self.sep.last,
            after: Sep::Semi,
            words,
        });
        self.sep.fresh = false;
    }

    fn end_statement(&mut self, end: usize) {
        self.push_word();
        if !self.statement.is_empty() {
            let words = std::mem::take(&mut self.statement);
            self.push_stmt(end, words);
        }
    }

    /// Records a subshell boundary as a one-word statement, so `cd` inside `( ... )` can be
    /// undone at the closing parenthesis.
    fn push_marker(&mut self, marker: &str, end: usize) {
        self.end_statement(end);
        let word = Word {
            text: marker.into(),
            raw: marker.into(),
            role: WordRole::Bare,
            redirect: RedirectFd::default(),
        };
        self.push_stmt(end, vec![word]);
    }

    fn note_sep(&mut self, ch: char) {
        self.sep.last = match (ch, self.sep.fresh, self.sep.last) {
            ('|', true, Sep::Pipe) => Sep::Or,
            ('&', true, Sep::Background) => Sep::And,
            ('&', true, Sep::Pipe) | ('|', _, _) => Sep::Pipe,
            ('&', _, _) => Sep::Background,
            _ => Sep::Semi,
        };
        self.sep.fresh = true;
    }

    fn push_char(&mut self, ch: char) {
        self.word.push(ch);
        self.raw.push(ch);
    }

    /// A file descriptor number written right before a redirection, as in `2>`, belongs to the
    /// operator rather than being a word of its own. `redirect.fd` holds the default descriptor
    /// for when no number is written.
    fn push_redirect(&mut self, operator: &str, mut redirect: RedirectFd) {
        if self.role == WordRole::Bare
            && !self.word.is_empty()
            && self.raw == self.word
            && self.word.bytes().all(|b| b.is_ascii_digit())
        {
            redirect.fd = descriptor_number(&self.word);
            self.word.clear();
            self.raw.clear();
        }
        self.push_word();
        self.statement.push(Word {
            text: operator.into(),
            raw: operator.into(),
            role: WordRole::Redirect,
            redirect,
        });
    }

    /// Handles escapes and quotes. Returns false for an unquoted character.
    fn step_quoted(&mut self, ch: char) -> bool {
        if self.escaped {
            if ch != '\n' {
                self.word.push(ch);
                self.raw.push('\\');
                self.raw.push(ch);
            }
            self.escaped = false;
        } else if ch == '\\' && (self.quote != Some('\'') || self.ansi) {
            self.escaped = true;
            self.role = WordRole::Quoted;
        } else if self.quote == Some(ch) {
            self.raw.push(ch);
            self.quote = None;
            self.ansi = false;
        } else if self.quote.is_some() {
            self.push_char(ch);
        } else if ch == '\''
            && self.word.ends_with('$')
            && opens_ansi_quote(self.raw.as_bytes(), self.raw.len())
        {
            // ANSI-C `$'...'` honours backslash escapes, so `$'\''` is a single quote.
            self.word.pop();
            self.raw.push(ch);
            self.quote = Some(ch);
            self.ansi = true;
            self.role = WordRole::Quoted;
        } else if matches!(ch, '\'' | '"') {
            self.quote = Some(ch);
            self.raw.push(ch);
            self.role = WordRole::Quoted;
        } else {
            return false;
        }
        true
    }

    fn opens_substitution(&self) -> bool {
        self.raw.ends_with(['$', '<'])
            || (self.word.is_empty() && self.statement.last().is_some_and(Word::is_redirection))
    }

    /// Handles a character inside `$(...)` or backticks. Returns false outside them.
    fn step_substitution(&mut self, ch: char) -> bool {
        if self.backtick {
            self.backtick = ch != '`';
        } else if self.subst_depth > 0 {
            match ch {
                '(' => self.subst_depth += 1,
                ')' => self.subst_depth -= 1,
                _ => {}
            }
        } else if ch == '(' && self.opens_substitution() {
            self.subst_depth = 1;
        } else if ch == '`' {
            self.backtick = true;
        } else {
            return false;
        }
        self.push_char(ch);
        true
    }

    fn step_paren_or_sep(
        &mut self,
        ch: char,
        end: usize,
        iter: &mut std::iter::Peekable<std::str::CharIndices<'_>>,
    ) -> bool {
        let next = iter.peek().map(|&(_, next)| next);
        if ch == '(' && self.word.is_empty() {
            self.push_marker("(", end);
        } else if ch == ')' {
            self.push_marker(")", end);
        } else if ch == '&' && next == Some('>') {
            iter.next();
            iter.next_if(|&(_, next)| next == '>');
            self.push_redirect(">", RedirectFd::output(false));
        } else if matches!(ch, ';' | '|' | '&' | '\n') {
            self.end_statement(end);
            self.note_sep(ch);
        } else {
            return false;
        }
        true
    }

    fn scan_lt_redirect(&mut self, iter: &mut std::iter::Peekable<std::str::CharIndices<'_>>) {
        let mut extra = 0;
        while iter.next_if(|&(_, next)| next == '<').is_some() {
            extra += 1;
        }
        let read_write = iter.next_if(|&(_, next)| next == '>').is_some();
        let dup = iter.next_if(|&(_, next)| next == '&').is_some();
        let operator = match (read_write, extra) {
            (true, _) => ">",
            (false, 2) => "<<<",
            (false, _) => "<",
        };
        self.push_redirect(
            operator,
            RedirectFd {
                fd: 0,
                heredoc: !read_write && extra == 1,
                dup,
            },
        );
    }

    fn step_redirect_or_comment(
        &mut self,
        ch: char,
        iter: &mut std::iter::Peekable<std::str::CharIndices<'_>>,
    ) -> bool {
        let next = iter.peek().map(|&(_, next)| next);
        if ch == '>' {
            let dup = iter
                .next_if(|&(_, next)| matches!(next, '>' | '|' | '&'))
                .is_some_and(|(_, next)| next == '&');
            self.push_redirect(">", RedirectFd::output(dup));
        } else if ch == '<' && next != Some('(') {
            self.scan_lt_redirect(iter);
        } else if ch == '#'
            && ((self.word.is_empty() && self.role == WordRole::Bare) || self.raw.ends_with("=("))
        {
            while iter.peek().is_some_and(|&(_, next)| next != '\n') {
                iter.next();
            }
        } else {
            return false;
        }
        true
    }
}

fn shell_statements_with_ends(command: &str) -> Vec<ScannedStmt> {
    scan_statements(command).0
}

/// The statements of `command`, and whether it ends outside any quote, escape or substitution.
fn scan_statements(command: &str) -> (Vec<ScannedStmt>, bool) {
    let mut sc = StatementScanner::new();
    let mut iter = command.char_indices().peekable();
    while let Some((idx, ch)) = iter.next() {
        let end = idx + ch.len_utf8();
        if sc.step_quoted(ch)
            || sc.step_substitution(ch)
            || sc.step_paren_or_sep(ch, end, &mut iter)
            || sc.step_redirect_or_comment(ch, &mut iter)
        {
            continue;
        }
        if ch.is_whitespace() {
            sc.push_word();
        } else {
            sc.push_char(ch);
        }
    }
    let closed = sc.quote.is_none() && !sc.escaped && sc.subst_depth == 0 && !sc.backtick;
    sc.end_statement(command.len());
    let tail = if sc.sep.fresh { sc.sep.last } else { Sep::Semi };
    let mut statements = sc.statements;
    for i in 1..statements.len() {
        statements[i - 1].after = statements[i].before;
    }
    if let Some(last) = statements.last_mut() {
        last.after = tail;
    }
    (statements, closed)
}

pub(super) fn shell_statements(command: &str) -> Vec<Vec<Word>> {
    shell_statements_with_ends(command)
        .into_iter()
        .map(|stmt| stmt.words)
        .collect()
}

/// Wrappers that run a later word as the program: the options of each that take a value, then
/// how many positional arguments come before the program, such as the duration of `timeout`.
const SHELL_WRAPPERS: [(&str, &[&str], usize); 12] = [
    ("env", &["-u", "-C", "-S"], 0),
    (
        "sudo",
        &["-u", "-g", "-C", "-D", "-h", "-p", "-r", "-t", "-U", "-T"],
        0,
    ),
    ("doas", &["-u", "-C"], 0),
    ("command", &[], 0),
    ("exec", &["-a"], 0),
    ("time", &[], 0),
    ("builtin", &[], 0),
    ("nohup", &[], 0),
    ("nice", &["-n"], 0),
    ("coproc", &[], 0),
    ("stdbuf", &["-i", "-o", "-e"], 0),
    ("timeout", &["-s", "-k", "--signal", "--kill-after"], 1),
];

fn is_shell_prefix_token(word: &Word) -> bool {
    let text = word.as_str();
    (word.role == WordRole::Bare
        && matches!(
            text,
            "{" | "}" | "!" | "if" | "then" | "else" | "elif" | "do" | "while" | "until"
        ))
        || (text.contains('=') && !text.starts_with('-'))
}

fn advance_wrapper_arg(wrapper: &mut Option<(&[&str], usize)>, text: &str) -> Option<usize> {
    let (takes_value, positional) = wrapper.as_mut()?;
    if text.starts_with('-') {
        Some(if takes_value.contains(&text) { 2 } else { 1 })
    } else if *positional > 0 {
        *positional -= 1;
        Some(1)
    } else {
        None
    }
}

pub(super) fn shell_program_word_index(words: &[Word]) -> Option<usize> {
    let mut wrapper: Option<(&[&str], usize)> = None;
    let mut i = 0;
    while i < words.len() {
        let word = &words[i];
        let text = word.as_str();
        if word.is_redirection() || (word.role == WordRole::Bare && text == "function") {
            i += 2;
        } else if is_shell_prefix_token(word) {
            i += 1;
        } else if let Some(&(_, takes_value, positional)) = SHELL_WRAPPERS
            .iter()
            .find(|(name, ..)| Some(*name) == text.rsplit('/').next())
        {
            wrapper = Some((takes_value, positional));
            i += 1;
        } else if let Some(step) = advance_wrapper_arg(&mut wrapper, text) {
            i += step;
        } else {
            return Some(i);
        }
    }
    None
}

pub(super) fn shell_program(words: &[Word]) -> (&str, &[Word]) {
    shell_program_word_index(words).map_or(("", &[]), |index| {
        (
            words[index].text.rsplit('/').next().unwrap_or(""),
            &words[index + 1..],
        )
    })
}

/// The shell's working directory as far as the hook can follow it.
#[derive(Clone)]
struct DirState {
    path: PathBuf,
    /// A directory change the hook could not follow ran, so relative paths are not certain.
    uncertain: bool,
    /// A `cd` ran after `&&`, so the directory is certain only until that list ends.
    chained_cd: bool,
    /// CDPATH is set, so `cd name` may not mean `./name`.
    cdpath: bool,
    blocks: Blocks,
}

/// A stack of depths that clones in constant time, so saving the block state at every subshell
/// and heredoc stays linear however many function bodies are open. Popped entries stay in the
/// shared arena and are only unlinked.
#[derive(Clone, Default)]
struct SharedStack {
    arena: Rc<RefCell<Vec<(usize, usize)>>>,
    /// One past the index of the top entry, or 0 when the stack is empty.
    top: usize,
}

impl SharedStack {
    fn push(&mut self, value: usize) {
        let mut arena = self.arena.borrow_mut();
        arena.push((value, self.top));
        self.top = arena.len();
    }

    fn entry(&self) -> Option<(usize, usize)> {
        let index = self.top.checked_sub(1)?;
        self.arena.borrow().get(index).copied()
    }

    fn last(&self) -> Option<usize> {
        self.entry().map(|(value, _)| value)
    }

    fn pop(&mut self) {
        if let Some((_, below)) = self.entry() {
            self.top = below;
        }
    }

    fn is_empty(&self) -> bool {
        self.top == 0
    }
}

/// Compound commands open at the current statement.
#[derive(Clone, Default)]
struct Blocks {
    /// Open `if`, `while`, `until`, `for`, `select` and `case` blocks.
    control_depth: usize,
    brace_depth: usize,
    /// The brace depths at which function bodies opened.
    function_braces: SharedStack,
    function_pending: bool,
}

impl Blocks {
    fn track(&mut self, words: &[Word]) {
        fn bare(word: &Word) -> Option<&str> {
            (word.role == WordRole::Bare).then(|| word.as_str())
        }
        match words.first().and_then(bare) {
            Some("if" | "while" | "until" | "for" | "select" | "case") => self.control_depth += 1,
            Some("fi" | "done" | "esac") => {
                self.control_depth = self.control_depth.saturating_sub(1);
            }
            Some("function") => self.function_pending = true,
            Some(name) if words.len() == 1 && name.ends_with('(') => self.function_pending = true,
            Some("}") => {
                if self.function_braces.last() == Some(self.brace_depth) {
                    self.function_braces.pop();
                }
                self.brace_depth = self.brace_depth.saturating_sub(1);
            }
            _ => {}
        }
        let leading = shell_program_word_index(words).unwrap_or(words.len());
        for word in &words[..leading] {
            if bare(word) == Some("{") {
                self.brace_depth += 1;
                if std::mem::take(&mut self.function_pending) {
                    self.function_braces.push(self.brace_depth);
                }
            }
        }
    }

    /// Whether a command here runs only on some paths, or only when a function is called.
    fn conditional(&self) -> bool {
        self.control_depth > 0 || !self.function_braces.is_empty()
    }
}

enum CdTarget {
    Known { path: PathBuf, absolute: bool },
    Unknown,
}

fn cd_operand<'w>(program: &str, args: &'w [Word]) -> Option<&'w str> {
    let operand = args
        .iter()
        .take_while(|arg| !arg.is_redirection())
        .skip_while(|arg| matches!(arg.as_str(), "-L" | "-P" | "-e" | "-@"))
        .find(|arg| arg.as_str() != "--");
    let raw = match operand {
        None if program == "cd" => "~",
        None => return None,
        Some(word) => word.raw_str(),
    };
    let stack_entry = program == "pushd" && raw.starts_with(['+', '-']);
    (raw != "-" && !stack_entry).then_some(raw)
}

fn is_cdpath_searched(cdpath: bool, expanded: &str) -> bool {
    cdpath
        && !expanded.starts_with('/')
        && !expanded.starts_with("./")
        && !expanded.starts_with("../")
        && !matches!(expanded, "." | "..")
}

fn cd_target(dir: &Path, program: &str, args: &[Word], cdpath: bool) -> CdTarget {
    if program == "popd" {
        return CdTarget::Unknown;
    }
    let Some(raw) = cd_operand(program, args) else {
        return CdTarget::Unknown;
    };
    let Some(expanded) = expand_shell_word(dir, raw, false) else {
        return CdTarget::Unknown;
    };
    let target = dir.join(&expanded.text);
    // With CDPATH set, a bare relative name may resolve under any CDPATH entry first.
    let searched = is_cdpath_searched(cdpath, &expanded.text);
    let flags = &expanded.flags;
    if flags.wildcard || flags.complex || flags.unresolved || searched || !target.is_dir() {
        return CdTarget::Unknown;
    }
    CdTarget::Known {
        path: fs::canonicalize(&target).unwrap_or(target),
        absolute: Path::new(&expanded.text).is_absolute(),
    }
}

impl DirState {
    fn new(path: PathBuf) -> Self {
        Self {
            path,
            uncertain: false,
            chained_cd: false,
            cdpath: env::var_os("CDPATH").is_some_and(|value| !value.is_empty()),
            blocks: Blocks::default(),
        }
    }

    /// Follows block structure and `cd`, `pushd` and `popd`. Returns the directory the statement
    /// itself runs in and whether that directory is uncertain.
    fn step(&mut self, stmt: &ScannedStmt) -> (PathBuf, bool) {
        if matches!(stmt.before, Sep::Semi | Sep::Background)
            && std::mem::take(&mut self.chained_cd)
        {
            self.uncertain = true;
        }
        let own = (self.path.clone(), self.uncertain);
        self.cdpath |= stmt
            .words
            .iter()
            .any(|word| word.as_str().starts_with("CDPATH="));
        self.blocks.track(&stmt.words);
        self.change_dir(stmt);
        own
    }

    fn change_dir(&mut self, stmt: &ScannedStmt) {
        let (program, args) = shell_program(&stmt.words);
        if !matches!(program, "cd" | "pushd" | "popd") {
            return;
        }
        // In a pipeline or in the background the change happens in a subshell.
        if stmt.before == Sep::Pipe || matches!(stmt.after, Sep::Pipe | Sep::Background) {
            return;
        }
        let target = if self.blocks.conditional() || stmt.before == Sep::Or {
            CdTarget::Unknown
        } else {
            cd_target(&self.path, program, args, self.cdpath)
        };
        match target {
            CdTarget::Known { path, absolute } => {
                self.path = path;
                self.uncertain &= !absolute;
                self.chained_cd = stmt.before == Sep::And;
            }
            CdTarget::Unknown => self.uncertain = true,
        }
    }
}

fn subshell_marker(words: &[Word]) -> Option<&str> {
    match words {
        [word] if word.role == WordRole::Bare && matches!(word.as_str(), "(" | ")") => {
            Some(word.as_str())
        }
        _ => None,
    }
}

fn is_closed_safe_patch(command: &str, span: &HeredocSpan) -> bool {
    span.role == HeredocRole::SafePatch
        && span.after_delim.is_some()
        && command[span.body_start..span.body_end]
            .trim_start()
            .starts_with("*** Begin Patch")
}

pub(super) struct ShellStmt {
    pub(super) dir: PathBuf,
    /// The hook lost track of the working directory before this statement.
    pub(super) uncertain: bool,
    pub(super) words: Vec<Word>,
    /// Its standard input comes from a pipe.
    pub(super) piped: bool,
    /// It runs shell code given as arguments, which the hook read as statements of their own.
    pub(super) inlined: bool,
}

pub(super) struct ShellPatch<'a> {
    pub(super) dir: PathBuf,
    pub(super) uncertain: bool,
    pub(super) text: Cow<'a, str>,
}

pub(super) struct ShellAnalysis<'a> {
    root: PathBuf,
    /// The substitution depth of the command, which is above zero for code a shell runs from
    /// its arguments.
    base_depth: usize,
    pub(super) statements: Vec<ShellStmt>,
    pub(super) patches: Vec<ShellPatch<'a>>,
    /// Literal paths that heredoc text near an interpreter writes, when the body may be data for
    /// a named script or its directory is uncertain. They raise a question, never a denial.
    pub(super) body_targets: Vec<ClassifiedTarget>,
    /// Literal paths that a program read from a heredoc writes, as in `python3 - <<'EOF'`. The
    /// body is the program, so these are read like `python3 -c` code and a protected one is
    /// denied.
    pub(super) stdin_code_targets: Vec<ClassifiedTarget>,
    /// A heredoc feeds code that writes files to an interpreter, which the hook reads only for
    /// literal paths.
    pub(super) runs_script: bool,
    /// Code may run that the hook cannot read: a heredoc fed to a program the hook does not
    /// know, or shell code whose text depends on an expansion the hook cannot resolve.
    pub(super) unseen_code: bool,
    /// A shell runs code the hook cannot read: piped in, unparsable, nested too deep, or sent to
    /// another host as an `ssh` heredoc. The answer is the unsure one whatever the command names.
    pub(super) lost: bool,
    /// The last heredoc header line checked for an interpreter, as an absolute range, and the
    /// answer. Many heredocs can share one line, so each line is read once.
    header_line: Option<(Range<usize>, bool)>,
    /// Directory entries the command's operand walks may still read, shared by all of them so a
    /// long list of large directories stays fast.
    pub(super) walk_budget: Cell<usize>,
}

const MAX_HEREDOC_NESTING: usize = 4;

type DirCheckpoint = (usize, PathBuf, bool);

fn analyze_chunk_stmts<'a>(
    cmd: &'a str,
    base_off: usize,
    dir: &mut DirState,
    range: Range<usize>,
    dir_checkpoints: &mut Vec<DirCheckpoint>,
    out: &mut ShellAnalysis<'a>,
) {
    if range.start >= range.end {
        return;
    }
    let mut subshells = Vec::new();
    for stmt in shell_statements_with_ends(&cmd[range.clone()]) {
        let at = base_off + range.start + stmt.end;
        match subshell_marker(&stmt.words) {
            Some("(") => {
                subshells.push(dir.clone());
                continue;
            }
            Some(_) => {
                if let Some(outer) = subshells.pop() {
                    *dir = outer;
                    dir_checkpoints.push((at, dir.path.clone(), dir.uncertain));
                }
                continue;
            }
            None => {}
        }
        let (stmt_dir, uncertain) = dir.step(&stmt);
        if stmt_dir != dir.path || uncertain != dir.uncertain {
            dir_checkpoints.push((at, dir.path.clone(), dir.uncertain));
        }
        let stmt = ShellStmt {
            dir: stmt_dir,
            uncertain,
            piped: stmt.before == Sep::Pipe,
            inlined: false,
            words: stmt.words,
        };
        push_statement(stmt, out.base_depth, out);
    }
}

fn push_patch_args(stmt: &ShellStmt, out: &mut ShellAnalysis<'_>) {
    let (program, args) = shell_program(&stmt.words);
    if is_patch_tool(program) {
        for arg in args {
            if let Some(pos) = arg.text.find("*** Begin Patch") {
                out.patches.push(ShellPatch {
                    dir: stmt.dir.clone(),
                    uncertain: stmt.uncertain,
                    text: Cow::Owned(arg.text[pos..].to_owned()),
                });
            }
        }
    }
}

fn push_statement(mut stmt: ShellStmt, depth: usize, out: &mut ShellAnalysis<'_>) {
    push_patch_args(&stmt, out);
    for word in &stmt.words {
        push_substitution_statements(word.raw_str(), &stmt.dir, stmt.uncertain, depth, out);
    }
    stmt.inlined = push_inline_shell(&stmt, depth, out);
    out.statements.push(stmt);
}

const POSIX_SHELLS: [&str; 6] = ["bash", "sh", "zsh", "dash", "ksh", "ash"];

/// Shell code a statement runs from its arguments or its input.
enum InlineShell<'w> {
    None,
    /// The words whose expanded texts, joined by spaces, are the code, as with `bash -c` and
    /// `eval`.
    Code(Vec<&'w Word>),
    /// Code the hook cannot see, such as a script piped into a shell.
    Hidden,
}

/// The arguments and the input of a shell or of `eval`.
#[derive(Default)]
struct ShellCall<'w> {
    /// The arguments that are no options: a script file or code, and its own arguments.
    operands: Vec<&'w Word>,
    here_string: Option<&'w Word>,
    /// `-c`: the first operand is code.
    command_mode: bool,
    /// `-s` or `-`: the code comes from the input.
    stdin_mode: bool,
    /// The input comes from another program.
    piped: bool,
}

impl<'w> ShellCall<'w> {
    fn parse(args: &'w [Word], mut options: bool, piped: bool) -> Self {
        let mut call = Self {
            piped,
            ..Self::default()
        };
        let mut i = 0;
        while let Some(arg) = args.get(i) {
            let text = arg.as_str();
            i += 1;
            if arg.is_redirection() {
                let target = args.get(i).filter(|word| !word.is_redirection());
                call.redirect(text, target);
                i += usize::from(target.is_some());
            } else if options && matches!(text, "--" | "-") {
                options = false;
                call.stdin_mode |= text == "-";
            } else if options && takes_a_value(text) {
                i += 1;
            } else if options && text.len() > 1 && text.starts_with(['-', '+']) {
                call.flags(text);
            } else {
                options = false;
                call.operands.push(arg);
            }
        }
        call
    }

    fn redirect(&mut self, operator: &str, target: Option<&'w Word>) {
        if operator == "<<<" {
            self.here_string = target;
        } else if operator == "<" {
            self.piped |= target.is_some_and(is_generated);
        }
    }

    fn flags(&mut self, text: &str) {
        if !text.starts_with("--") {
            self.command_mode |= text[1..].contains('c');
            self.stdin_mode |= text[1..].contains('s');
        }
    }

    /// What a POSIX shell runs with these arguments, apart from a script file.
    fn code(self) -> InlineShell<'w> {
        let first = self.operands.first().copied();
        if self.command_mode {
            return first.map_or(InlineShell::None, |script| InlineShell::Code(vec![script]));
        }
        if !self.stdin_mode && first.is_some_and(is_generated) {
            return InlineShell::Hidden;
        }
        let reads_stdin = self.stdin_mode
            || first.is_none_or(|file| matches!(file.as_str(), "/dev/stdin" | "/dev/fd/0"));
        match (reads_stdin, self.here_string) {
            (true, Some(word)) => InlineShell::Code(vec![word]),
            (true, None) if self.piped => InlineShell::Hidden,
            _ => InlineShell::None,
        }
    }
}

/// Whether the shell option takes the next argument as its value.
fn takes_a_value(option: &str) -> bool {
    matches!(
        option,
        "-o" | "+o" | "-O" | "+O" | "--rcfile" | "--init-file"
    )
}

/// Whether another program writes what the word stands for.
fn is_generated(word: &Word) -> bool {
    let raw = word.raw_str();
    raw.starts_with("<(") || raw.contains("$(") || raw.contains('`')
}

fn inline_shell(words: &[Word], piped: bool) -> InlineShell<'_> {
    let (program, args) = shell_program(words);
    let call = ShellCall::parse(args, program != "eval", piped);
    if program == "eval" {
        InlineShell::Code(call.operands)
    } else if POSIX_SHELLS.contains(&program) {
        call.code()
    } else {
        InlineShell::None
    }
}

/// Reads the code a shell runs from its arguments as statements of their own, within the
/// substitution depth and walk budgets. Returns whether the statement runs such code.
fn push_inline_shell(stmt: &ShellStmt, depth: usize, out: &mut ShellAnalysis<'_>) -> bool {
    let words = match inline_shell(&stmt.words, stmt.piped) {
        InlineShell::None => return false,
        InlineShell::Hidden => {
            out.lost = true;
            return true;
        }
        InlineShell::Code(words) => words,
    };
    let mut script = String::new();
    for word in words {
        match expand_shell_word(&stmt.dir, word.raw_str(), true) {
            Some(expanded) if !expanded.flags.unresolved => {
                if !script.is_empty() {
                    script.push(' ');
                }
                script.push_str(&expanded.text);
            }
            _ => {
                out.unseen_code = true;
                return true;
            }
        }
    }
    if depth + 1 >= MAX_SHELL_EXPANSION_DEPTH || !scan_statements(&script).1 {
        out.lost = true;
        return true;
    }
    let root = out.root.clone();
    let scope = ShellScope {
        cwd: &stmt.dir,
        uncertain: stmt.uncertain,
        depth: depth + 1,
        walk_budget: out.walk_budget.get(),
    };
    let inner = analyze_shell_at(&root, &scope, &script);
    out.walk_budget.set(inner.walk_budget.get());
    // The inner code inherits the pipe, so a shell in it may read the piped script.
    out.lost |= stmt.piped
        && inner
            .statements
            .iter()
            .any(|inner| matches!(inline_shell(&inner.words, true), InlineShell::Hidden));
    out.statements.extend(inner.statements);
    out.patches
        .extend(inner.patches.into_iter().map(|patch| ShellPatch {
            dir: patch.dir,
            uncertain: patch.uncertain,
            text: Cow::Owned(patch.text.into_owned()),
        }));
    out.body_targets.extend(inner.body_targets);
    out.stdin_code_targets.extend(inner.stdin_code_targets);
    out.runs_script |= inner.runs_script;
    out.unseen_code |= inner.unseen_code;
    out.lost |= inner.lost;
    true
}

/// The scanner keeps `$(...)`, `<(...)`, `>(...)` and backticks inside one word, so the commands
/// they run are read here. Each runs in a subshell, so a `cd` inside one does not leak out.
fn push_substitution_statements(
    raw: &str,
    dir: &Path,
    uncertain: bool,
    depth: usize,
    out: &mut ShellAnalysis<'_>,
) {
    if depth >= MAX_SHELL_EXPANSION_DEPTH {
        push_flattened_statements(raw, dir, uncertain, out);
        return;
    }
    for body in substitution_bodies(raw) {
        let body = without_data_heredocs(body, dir, uncertain, depth, out);
        let mut sub = DirState::new(dir.to_path_buf());
        sub.uncertain = uncertain;
        let mut subshells = Vec::new();
        for stmt in shell_statements_with_ends(&body) {
            match subshell_marker(&stmt.words) {
                Some("(") => {
                    subshells.push(sub.clone());
                    continue;
                }
                Some(_) => {
                    if let Some(outer) = subshells.pop() {
                        sub = outer;
                    }
                    continue;
                }
                None => {}
            }
            let (stmt_dir, uncertain) = sub.step(&stmt);
            let stmt = ShellStmt {
                dir: stmt_dir,
                uncertain,
                piped: stmt.before == Sep::Pipe,
                inlined: false,
                words: stmt.words,
            };
            push_statement(stmt, depth + 1, out);
        }
    }
}

/// A substitution body without the heredoc bodies that a data program such as `cat` only reads,
/// as in `git commit -m "$(cat <<'EOF' ... EOF)"`. An unquoted body still runs its own
/// substitutions, so those are read here.
fn without_data_heredocs<'b>(
    body: &'b str,
    dir: &Path,
    uncertain: bool,
    depth: usize,
    out: &mut ShellAnalysis<'_>,
) -> Cow<'b, str> {
    let spans = find_heredocs(body, false);
    if !spans.iter().any(|span| span.role.unrun_body().is_some()) {
        return Cow::Borrowed(body);
    }
    let mut kept = String::with_capacity(body.len());
    let mut cursor = 0;
    for span in spans {
        let Some(quoted) = span.role.unrun_body() else {
            continue;
        };
        out.unseen_code |= matches!(span.role, HeredocRole::Code { .. });
        out.lost |= matches!(span.role, HeredocRole::Remote { .. });
        let text = &body[span.body_start..span.body_end];
        if let HeredocRole::Code {
            stdin_program: true,
            moves_dir,
            ..
        } = span.role
        {
            stdin_program_targets(text, dir, uncertain || moves_dir, out);
        }
        if !quoted {
            push_substitution_statements(
                &text.replace(['\'', '"'], " "),
                dir,
                uncertain,
                depth + 1,
                out,
            );
        }
        kept.push_str(&body[cursor..span.body_start.max(cursor)]);
        cursor = span.after_delim.unwrap_or(span.body_end).max(cursor);
    }
    kept.push_str(&body[cursor..]);
    Cow::Owned(kept)
}

/// Past the nesting limit every paren and backtick becomes a statement break, so the deepest
/// commands are still checked. Subshell scope is lost here, so a statement after any directory
/// change counts as uncertain.
fn push_flattened_statements(raw: &str, dir: &Path, uncertain: bool, out: &mut ShellAnalysis<'_>) {
    let flat = raw.replace(['(', ')', '`'], "\n");
    let mut state = DirState::new(dir.to_path_buf());
    state.uncertain = uncertain;
    for stmt in shell_statements_with_ends(&flat) {
        let (stmt_dir, stmt_uncertain) = state.step(&stmt);
        let stmt = ShellStmt {
            uncertain: stmt_uncertain || stmt_dir != dir,
            dir: stmt_dir,
            piped: stmt.before == Sep::Pipe,
            inlined: false,
            words: stmt.words,
        };
        push_patch_args(&stmt, out);
        out.lost |= !matches!(inline_shell(&stmt.words, stmt.piped), InlineShell::None);
        out.statements.push(stmt);
    }
}

fn step_subst_escape_or_single_quote(
    bytes: &[u8],
    i: &mut usize,
    quote: &mut Option<u8>,
    ansi: &mut bool,
) -> bool {
    let byte = bytes[*i];
    if byte == b'\\' && (*quote != Some(b'\'') || *ansi) {
        *i += 2;
        return true;
    }
    if *quote == Some(b'\'') {
        if byte == b'\'' {
            *quote = None;
            *ansi = false;
        }
        *i += 1;
        return true;
    }
    false
}

/// Bodies of the command and process substitutions in one word's raw text. A word that starts
/// with `(` is the body of a process substitution whose `<` or `>` the scanner read as a redirect.
fn substitution_bodies(raw: &str) -> Vec<&str> {
    let bytes = raw.as_bytes();
    let mut bodies = Vec::new();
    let mut quote: Option<u8> = None;
    let mut ansi = false;
    let mut i = 0;
    while i < bytes.len() {
        if step_subst_escape_or_single_quote(bytes, &mut i, &mut quote, &mut ansi) {
            continue;
        }
        let byte = bytes[i];
        let opens_paren = (i == 0 && byte == b'(')
            || (byte == b'(' && i > 0 && matches!(bytes[i - 1], b'$' | b'<' | b'>'));
        if opens_paren {
            let end = matching_paren(bytes, i + 1);
            bodies.push(&raw[i + 1..end]);
            i = end + 1;
        } else if byte == b'`' {
            let end = closing_backtick(bytes, i + 1);
            bodies.push(&raw[i + 1..end]);
            i = end + 1;
        } else {
            if byte == b'"' {
                quote = if quote == Some(b'"') {
                    None
                } else {
                    Some(b'"')
                };
            } else if byte == b'\'' && quote.is_none() {
                ansi = opens_ansi_quote(bytes, i);
                quote = Some(b'\'');
            }
            i += 1;
        }
    }
    bodies
}

/// Offset of the `)` that closes a paren whose body starts at `i`, or the end of `bytes`.
fn matching_paren(bytes: &[u8], mut i: usize) -> usize {
    let mut depth = 1usize;
    let mut quote: Option<u8> = None;
    while i < bytes.len() {
        let byte = bytes[i];
        if byte == b'\\' && quote != Some(b'\'') {
            i += 2;
            continue;
        }
        match (quote, byte) {
            (Some(q), _) if byte == q => quote = None,
            (None, b'\'' | b'"') => quote = Some(byte),
            (None, b'(') => depth += 1,
            (None, b')') => {
                depth -= 1;
                if depth == 0 {
                    return i;
                }
            }
            _ => {}
        }
        i += 1;
    }
    bytes.len()
}

fn closing_backtick(bytes: &[u8], mut i: usize) -> usize {
    while i < bytes.len() {
        match bytes[i] {
            b'\\' => i += 2,
            b'`' => return i,
            _ => i += 1,
        }
    }
    bytes.len()
}

fn header_runs_interpreter(
    cmd: &str,
    base_off: usize,
    op_pos: usize,
    out: &mut ShellAnalysis<'_>,
) -> bool {
    if let Some((line, answer)) = &out.header_line
        && line.contains(&(base_off + op_pos))
    {
        return *answer;
    }
    let line_start = cmd[..op_pos].rfind('\n').map_or(0, |pos| pos + 1);
    let line_end = cmd[op_pos..]
        .find('\n')
        .map_or(cmd.len(), |rel| op_pos + rel);
    let header = &cmd[line_start..line_end];
    let answer = ["python", "node", "ruby", "perl"]
        .iter()
        .any(|program| header.contains(program));
    out.header_line = Some(((base_off + line_start)..(base_off + line_end), answer));
    answer
}

fn header_script_targets(
    root: &Path,
    header_dir: &DirState,
    cmd: &str,
    base_off: usize,
    span: &HeredocSpan,
    out: &mut ShellAnalysis<'_>,
) {
    let body = &cmd[span.body_start..span.body_end];
    if let HeredocRole::Code {
        stdin_program: true,
        moves_dir,
        ..
    } = span.role
    {
        stdin_program_targets(
            body,
            &header_dir.path,
            header_dir.uncertain || moves_dir,
            out,
        );
        return;
    }
    if !inline_script_writes(body) || !header_runs_interpreter(cmd, base_off, span.op_pos, out) {
        return;
    }
    out.runs_script = true;
    let targets: Vec<_> = script_paths(body)
        .flat_map(|name| resolve_literal(root, &header_dir.path, name, &out.walk_budget).targets)
        .collect();
    out.body_targets.extend(targets);
}

/// Reads a program an interpreter takes from a heredoc the way `python3 -c` code is read: a
/// literal path it writes is a proven target. A relative path from a directory the hook lost
/// track of, or a loose glob match, is only a question.
fn stdin_program_targets(body: &str, dir: &Path, uncertain: bool, out: &mut ShellAnalysis<'_>) {
    if !inline_script_writes(body) {
        return;
    }
    out.runs_script = true;
    for name in script_paths(body) {
        let resolved = resolve_literal(&out.root, dir, name, &out.walk_budget);
        let lost_dir = uncertain && Path::new(name).is_relative();
        if resolved.approximate || lost_dir {
            out.body_targets.extend(resolved.targets);
        } else {
            out.stdin_code_targets.extend(resolved.targets);
        }
    }
}

struct ShellWalkCtx<'r, 'a, 'b> {
    root: &'r Path,
    base_off: usize,
    depth: usize,
    dir_checkpoints: &'b mut Vec<DirCheckpoint>,
    covered: &'b mut Vec<Range<usize>>,
    body_bounds: &'b mut [Vec<Range<usize>>; MAX_HEREDOC_NESTING + 1],
    out: &'b mut ShellAnalysis<'a>,
}

impl ShellWalkCtx<'_, '_, '_> {
    fn cover(&mut self, span: &HeredocSpan) {
        self.covered
            .push((self.base_off + span.body_start)..(self.base_off + span.body_end));
    }
}

fn analyze_safe_patch_span<'a>(
    cmd: &'a str,
    dir: &mut DirState,
    span: &HeredocSpan,
    cursor: usize,
    ctx: &mut ShellWalkCtx<'_, 'a, '_>,
) -> usize {
    analyze_chunk_stmts(
        cmd,
        ctx.base_off,
        dir,
        cursor..span.op_pos,
        ctx.dir_checkpoints,
        ctx.out,
    );
    let header_dir = dir.clone();
    let op_end = span.op_end.max(cursor);
    let body_start = span.body_start.max(op_end);
    analyze_chunk_stmts(
        cmd,
        ctx.base_off,
        dir,
        op_end..body_start,
        ctx.dir_checkpoints,
        ctx.out,
    );
    ctx.cover(span);
    ctx.out.patches.push(ShellPatch {
        dir: header_dir.path,
        uncertain: header_dir.uncertain,
        text: Cow::Borrowed(&cmd[span.body_start..span.body_end]),
    });
    span.after_delim.unwrap_or(span.body_end).max(body_start)
}

/// The directory a heredoc body starts in. A program the hook does not know may run it from
/// anywhere, so the body's relative paths are uncertain.
fn foreign_body_dir(role: HeredocRole, mut dir: DirState, out: &mut ShellAnalysis<'_>) -> DirState {
    if role == HeredocRole::Foreign {
        dir.uncertain = true;
        out.unseen_code = true;
    }
    dir
}

/// Reads a heredoc body as the commands it may run.
fn analyze_heredoc_body<'a>(
    cmd: &'a str,
    dir: &mut DirState,
    header_dir: DirState,
    has_patch_override: bool,
    span: &HeredocSpan,
    ctx: &mut ShellWalkCtx<'_, 'a, '_>,
) {
    let body = &cmd[span.body_start..span.body_end];
    match span.role {
        // A program that only reads its input never runs a quoted body. An unquoted body still
        // expands its substitutions, and a quote there is an ordinary character.
        HeredocRole::Data { quoted }
        | HeredocRole::Code { quoted, .. }
        | HeredocRole::Remote { quoted } => {
            ctx.cover(span);
            ctx.out.unseen_code |= matches!(span.role, HeredocRole::Code { .. });
            ctx.out.lost |= matches!(span.role, HeredocRole::Remote { .. });
            if !quoted {
                let text = body.replace(['\'', '"'], " ");
                let depth = ctx.out.base_depth;
                push_substitution_statements(
                    &text,
                    &header_dir.path,
                    header_dir.uncertain,
                    depth,
                    ctx.out,
                );
            }
        }
        _ if ctx.depth >= MAX_HEREDOC_NESTING => {
            // Past the nesting limit, read the body as plain statements instead of skipping it.
            let mut body_dir = foreign_body_dir(span.role, header_dir, ctx.out);
            analyze_chunk_stmts(
                cmd,
                ctx.base_off,
                &mut body_dir,
                span.body_start..span.body_end,
                ctx.dir_checkpoints,
                ctx.out,
            );
        }
        _ if span.body_start < span.body_end => {
            let mut nested = ShellWalkCtx {
                root: ctx.root,
                base_off: ctx.base_off + span.body_start,
                depth: ctx.depth + 1,
                dir_checkpoints: ctx.dir_checkpoints,
                covered: ctx.covered,
                body_bounds: ctx.body_bounds,
                out: ctx.out,
            };
            if span.role == HeredocRole::DotSource {
                analyze_shell_inner(body, dir, has_patch_override, &mut nested);
            } else {
                let mut body_dir = foreign_body_dir(span.role, header_dir, nested.out);
                analyze_shell_inner(body, &mut body_dir, has_patch_override, &mut nested);
                let body_end = span.after_delim.unwrap_or(span.body_end);
                nested.dir_checkpoints.push((
                    ctx.base_off + body_end,
                    dir.path.clone(),
                    dir.uncertain,
                ));
            }
        }
        _ => {}
    }
}

fn analyze_nested_heredoc_span<'a>(
    cmd: &'a str,
    dir: &mut DirState,
    has_patch_override: bool,
    span: &HeredocSpan,
    cursor: usize,
    ctx: &mut ShellWalkCtx<'_, 'a, '_>,
) -> usize {
    let body_start = span.body_start.max(cursor);
    let body_end = span.after_delim.unwrap_or(span.body_end).max(body_start);
    analyze_chunk_stmts(
        cmd,
        ctx.base_off,
        dir,
        cursor..body_start,
        ctx.dir_checkpoints,
        ctx.out,
    );
    let header_dir = dir.clone();
    if matches!(span.role, HeredocRole::SafePatch | HeredocRole::UnsafePatch) {
        ctx.cover(span);
        ctx.out.patches.push(ShellPatch {
            dir: header_dir.path.clone(),
            uncertain: header_dir.uncertain,
            text: Cow::Borrowed(&cmd[span.body_start..span.body_end]),
        });
    }
    ctx.body_bounds[ctx.depth]
        .push((ctx.base_off + span.body_start)..(ctx.base_off + span.body_end));
    header_script_targets(ctx.root, &header_dir, cmd, ctx.base_off, span, ctx.out);
    analyze_heredoc_body(cmd, dir, header_dir, has_patch_override, span, ctx);
    body_end
}

fn analyze_shell_inner<'a>(
    cmd: &'a str,
    dir: &mut DirState,
    has_patch_override: bool,
    ctx: &mut ShellWalkCtx<'_, 'a, '_>,
) {
    let spans = find_heredocs(cmd, has_patch_override);
    let mut cursor = 0usize;
    for span in spans {
        cursor = if is_closed_safe_patch(cmd, &span) {
            analyze_safe_patch_span(cmd, dir, &span, cursor, ctx)
        } else {
            analyze_nested_heredoc_span(cmd, dir, has_patch_override, &span, cursor, ctx)
        };
    }
    analyze_chunk_stmts(
        cmd,
        ctx.base_off,
        dir,
        cursor..cmd.len(),
        ctx.dir_checkpoints,
        ctx.out,
    );
}

fn range_contains_offset(ranges: &[Range<usize>], off: usize) -> Option<usize> {
    let idx = ranges.partition_point(|r| r.start <= off);
    idx.checked_sub(1)
        .filter(|&i| ranges[i].end > off)
        .map(|i| ranges[i].end)
}

fn merge_sorted_ranges(ranges: &mut Vec<Range<usize>>) {
    ranges.sort_by_key(|r| r.start);
    let mut write = 0usize;
    for read in 0..ranges.len() {
        let range = ranges[read].clone();
        if range.start >= range.end {
            continue;
        }
        if write > 0 && range.start <= ranges[write - 1].end {
            ranges[write - 1].end = ranges[write - 1].end.max(range.end);
        } else {
            ranges[write] = range;
            write += 1;
        }
    }
    ranges.truncate(write);
}

fn collect_residual_patches<'a>(
    command: &'a str,
    dir_checkpoints: &[DirCheckpoint],
    covered: &mut Vec<Range<usize>>,
    body_bounds: &[Vec<Range<usize>>; MAX_HEREDOC_NESTING + 1],
    out: &mut ShellAnalysis<'a>,
) {
    if !command.contains("apply_patch") && !command.contains("applypatch") {
        return;
    }
    merge_sorted_ranges(covered);
    let mut last_end = 0usize;
    for (off, _) in command.match_indices("*** Begin Patch") {
        if off < last_end || range_contains_offset(covered, off).is_some() {
            continue;
        }
        let enclosing_end = (0..=MAX_HEREDOC_NESTING)
            .rev()
            .find_map(|d| range_contains_offset(&body_bounds[d], off));
        let limit = enclosing_end.unwrap_or(command.len());
        let end = enclosing_end
            .or_else(|| {
                command[off..limit]
                    .find("\n*** End Patch")
                    .map(|rel| off + rel + "\n*** End Patch".len())
            })
            .unwrap_or(limit);
        last_end = end;
        let dir_idx = dir_checkpoints.partition_point(|(pos, ..)| *pos <= off);
        let (_, dir, uncertain) = &dir_checkpoints[dir_idx.saturating_sub(1)];
        out.patches.push(ShellPatch {
            dir: dir.clone(),
            uncertain: *uncertain,
            text: Cow::Borrowed(&command[off..end]),
        });
    }
}

fn script_overrides_patch(command: &str) -> bool {
    if !command.contains("apply_patch") && !command.contains("applypatch") {
        return false;
    }
    // Any way to rebind the name: a shell function, an alias, a hashed path or a new PATH.
    command.contains("alias ")
        || command.contains("function ")
        || command.contains("hash ")
        || command.contains("PATH=")
        || command.contains("apply_patch(")
        || command.contains("apply_patch (")
        || command.contains("applypatch(")
        || command.contains("applypatch (")
}

pub(super) fn analyze_shell<'a>(root: &Path, cwd: &Path, command: &'a str) -> ShellAnalysis<'a> {
    let scope = ShellScope {
        cwd,
        uncertain: false,
        depth: 0,
        walk_budget: MAX_OPERAND_WALK_ENTRIES,
    };
    analyze_shell_at(root, &scope, command)
}

/// Where a piece of shell code starts: its directory, whether that directory is certain, its
/// substitution depth and the walk budget left.
struct ShellScope<'p> {
    cwd: &'p Path,
    uncertain: bool,
    depth: usize,
    walk_budget: usize,
}

fn analyze_shell_at<'a>(
    root: &Path,
    scope: &ShellScope<'_>,
    command: &'a str,
) -> ShellAnalysis<'a> {
    let cwd = scope.cwd;
    let mut dir = DirState::new(cwd.to_path_buf());
    dir.uncertain = scope.uncertain;
    let mut dir_checkpoints = vec![(0usize, cwd.to_path_buf(), scope.uncertain)];
    let mut covered = Vec::new();
    let mut body_bounds: [Vec<Range<usize>>; MAX_HEREDOC_NESTING + 1] = Default::default();
    let mut out = ShellAnalysis {
        root: root.to_path_buf(),
        base_depth: scope.depth,
        statements: Vec::new(),
        patches: Vec::new(),
        body_targets: Vec::new(),
        stdin_code_targets: Vec::new(),
        runs_script: false,
        unseen_code: false,
        lost: false,
        header_line: None,
        walk_budget: Cell::new(scope.walk_budget),
    };
    let has_patch_override = script_overrides_patch(command);
    {
        let mut ctx = ShellWalkCtx {
            root,
            base_off: 0,
            depth: 0,
            dir_checkpoints: &mut dir_checkpoints,
            covered: &mut covered,
            body_bounds: &mut body_bounds,
            out: &mut out,
        };
        analyze_shell_inner(command, &mut dir, has_patch_override, &mut ctx);
    }
    collect_residual_patches(
        command,
        &dir_checkpoints,
        &mut covered,
        &body_bounds,
        &mut out,
    );
    out
}

/// Variables the command sets, as in `D=formal; rm $D/x`. The hook reads variables from its own
/// environment, which does not hold the command's assignments, so a path using one is unknown.
pub(super) fn assigned_vars(statements: &[ShellStmt]) -> Vec<&str> {
    let mut assigned: Vec<&str> = Vec::new();
    for stmt in statements {
        let program_at = shell_program_word_index(&stmt.words).unwrap_or(stmt.words.len());
        let (program, args) = shell_program(&stmt.words);
        let prefix = stmt.words[..program_at].iter();
        let declared: Box<dyn Iterator<Item = &Word>> = match program {
            "export" | "declare" | "typeset" | "local" | "readonly" | "read" => {
                Box::new(args.iter().filter(|arg| !arg.as_str().starts_with('-')))
            }
            "for" => Box::new(args.iter().take(1)),
            _ => Box::new(std::iter::empty()),
        };
        assigned.extend(prefix.chain(declared).filter_map(|word| {
            let name = word.as_str().split('=').next()?;
            is_shell_var_name(name).then_some(name)
        }));
    }
    assigned
}

pub(super) fn uses_var(raw: &str, names: &[&str]) -> bool {
    names.iter().any(|name| {
        (*name == "HOME" && raw.starts_with('~'))
            || raw.match_indices('$').any(|(at, _)| {
                let rest = raw[at + 1..].strip_prefix('{').unwrap_or(&raw[at + 1..]);
                rest.strip_prefix(name).is_some_and(|tail| {
                    !tail.starts_with(|ch: char| ch.is_ascii_alphanumeric() || ch == '_')
                })
            })
    })
}
