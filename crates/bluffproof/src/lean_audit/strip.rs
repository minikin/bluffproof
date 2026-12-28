use super::tokens::{is_ident_char, is_lean_id_first};

#[derive(Clone, Copy, PartialEq, Eq)]
enum LiteralFrame {
    Plain,
    Raw { hashes: usize },
    Interp { depth: usize },
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Word {
    Name,
    Number,
}

/// What one step of the scan passed over.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Piece {
    Code,
    /// A name in «».
    Name,
    /// A part of a string or character literal.
    Literal,
    Comment,
}

struct StripState<'a> {
    src: &'a str,
    i: usize,
    block_depth: usize,
    frames: Vec<LiteralFrame>,
    /// Whether the character before `i` is part of a word, and of one that is a name. A `'` in a
    /// name belongs to it, and one after a number starts a character literal.
    word: Option<Word>,
    unterminated_ident: bool,
    out: String,
}

impl<'a> StripState<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            src,
            i: 0,
            block_depth: 0,
            frames: Vec::new(),
            word: None,
            unterminated_ident: false,
            out: String::with_capacity(src.len()),
        }
    }

    fn rest(&self) -> &'a str {
        &self.src[self.i..]
    }

    fn in_name(&self) -> bool {
        self.word == Some(Word::Name)
    }

    /// Passes over `len` bytes of ASCII and leaves blanks in their place.
    fn blank(&mut self, len: usize) {
        self.out.extend(std::iter::repeat_n(' ', len));
        self.i += len;
    }

    /// Passes over one character and leaves blanks in its place.
    fn blank_char(&mut self, ch: char) {
        self.push_blank_char(ch);
        self.i += ch.len_utf8();
    }

    /// Passes over one character of code.
    fn keep_char(&mut self, ch: char) {
        self.word = if !is_ident_char(ch) {
            None
        } else if self.word.is_none() && !is_lean_id_first(ch) {
            Some(Word::Number)
        } else {
            self.word.or(Some(Word::Name))
        };
        self.out.push(ch);
        self.i += ch.len_utf8();
    }

    fn next_char(&self) -> Option<char> {
        self.rest().chars().next()
    }

    fn push_blank_char(&mut self, ch: char) {
        if ch == '\n' {
            self.out.push('\n');
        } else {
            self.out.extend(std::iter::repeat_n(' ', ch.len_utf8()));
        }
    }

    fn step_block_comment(&mut self) -> bool {
        if self.block_depth == 0 {
            return false;
        }
        let rest = self.rest();
        if rest.starts_with("/-") {
            self.block_depth += 1;
            self.blank(2);
        } else if rest.starts_with("-/") {
            self.block_depth -= 1;
            self.blank(2);
        } else if let Some(ch) = self.next_char() {
            self.blank_char(ch);
        }
        true
    }

    fn in_non_code_literal(&self) -> bool {
        matches!(
            self.frames.last(),
            Some(
                LiteralFrame::Plain | LiteralFrame::Raw { .. } | LiteralFrame::Interp { depth: 0 }
            )
        )
    }

    fn step_raw_string(&mut self, hashes: usize) -> bool {
        let closes = self.rest().strip_prefix('"').is_some_and(|after| {
            let after = after.as_bytes().get(..hashes);
            after.is_some_and(|hashes| hashes.iter().all(|&byte| byte == b'#'))
        });
        if closes {
            self.frames.pop();
            self.blank(1 + hashes);
        } else if let Some(ch) = self.next_char() {
            self.blank_char(ch);
        }
        true
    }

    fn step_quoted_literal_char(&mut self, ch: char) {
        self.blank_char(ch);
        if ch == '\\' {
            if let Some(escaped) = self.next_char() {
                self.blank_char(escaped);
            }
        } else if ch == '"' {
            self.frames.pop();
        } else if ch == '{'
            && let Some(LiteralFrame::Interp { depth }) = self.frames.last_mut()
        {
            *depth = 1;
        }
    }

    fn step_non_code_literal(&mut self) -> bool {
        let Some(&frame) = self.frames.last() else {
            return false;
        };
        if let LiteralFrame::Raw { hashes } = frame {
            return self.step_raw_string(hashes);
        }
        if !self.in_non_code_literal() {
            return false;
        }
        let Some(ch) = self.next_char() else {
            return false;
        };
        self.step_quoted_literal_char(ch);
        true
    }

    fn step_escaped_ident(&mut self, rest: &str) {
        let open_len = '«'.len_utf8();
        let body = &rest[open_len..];
        if let Some(end) = body.find('»') {
            self.out.push('«');
            for ch in body[..end].chars() {
                if is_ident_char(ch) {
                    self.out.push(ch);
                } else {
                    self.push_blank_char(ch);
                }
            }
            self.out.push('»');
            self.i += open_len + end + '»'.len_utf8();
        } else {
            self.unterminated_ident = true;
            for ch in rest.chars() {
                self.push_blank_char(ch);
            }
            self.i = self.src.len();
        }
    }

    fn step_line_comment(&mut self) {
        while let Some(ch) = self.next_char().filter(|&ch| ch != '\n') {
            self.blank_char(ch);
        }
    }

    /// The frame and the length of a string that starts here.
    fn string_open(&self) -> Option<(LiteralFrame, usize)> {
        let rest = self.rest();
        if rest.starts_with('"') {
            return Some((LiteralFrame::Plain, 1));
        }
        if self.in_name() {
            return None;
        }
        if rest.starts_with("s!\"") {
            return Some((LiteralFrame::Interp { depth: 0 }, 3));
        }
        match_raw_string_open(rest).map(|hashes| (LiteralFrame::Raw { hashes }, 2 + hashes))
    }

    /// Passes over the start of a string or over a whole character literal.
    fn step_literal_open(&mut self) -> bool {
        if let Some((frame, len)) = self.string_open() {
            self.frames.push(frame);
            self.blank(len);
            return true;
        }
        if !self.in_name()
            && let Some((len, _)) = match_char_literal(self.rest())
        {
            self.blank(len);
            return true;
        }
        false
    }

    fn step_code(&mut self) -> Piece {
        let rest = self.rest();
        let piece = if rest.starts_with("--") {
            self.step_line_comment();
            Piece::Comment
        } else if rest.starts_with("/-") {
            self.block_depth = 1;
            self.blank(2);
            Piece::Comment
        } else if rest.starts_with('«') {
            self.step_escaped_ident(rest);
            Piece::Name
        } else if self.step_literal_open() {
            Piece::Literal
        } else {
            self.step_code_char();
            return Piece::Code;
        };
        self.word = None;
        piece
    }

    fn step_code_char(&mut self) {
        let Some(ch) = self.next_char() else {
            return;
        };
        if let Some(LiteralFrame::Interp { depth }) = self.frames.last_mut() {
            match ch {
                '{' => *depth += 1,
                '}' => *depth -= 1,
                _ => {}
            }
        }
        self.keep_char(ch);
    }

    fn step(&mut self) -> Piece {
        if self.step_block_comment() {
            Piece::Comment
        } else if self.step_non_code_literal() {
            Piece::Literal
        } else {
            self.step_code()
        }
    }
}

fn match_raw_string_open(rest: &str) -> Option<usize> {
    let after_r = rest.strip_prefix('r')?;
    let hashes = after_r.bytes().take_while(|&b| b == b'#').count();
    after_r[hashes..].starts_with('"').then_some(hashes)
}

fn match_escaped_char_literal(chars: std::str::CharIndices<'_>) -> Option<(usize, usize)> {
    let mut count = 2_usize;
    for (idx, ch) in chars {
        if ch == '\n' || count > 10 {
            return None;
        }
        count += 1;
        if ch == '\'' {
            return Some((idx + 1, count));
        }
    }
    None
}

fn match_char_literal(rest: &str) -> Option<(usize, usize)> {
    let mut chars = rest.char_indices();
    if chars.next()?.1 != '\'' {
        return None;
    }
    let (_, first) = chars.next()?;
    if first == '\\' {
        return match_escaped_char_literal(chars);
    }
    let (close_idx, close) = chars.next()?;
    (first != '\'' && first != '\n' && close == '\'').then_some((close_idx + 1, 3))
}

// Preserve code inside `s!"...{...}..."` interpolations because arbitrary Lean expressions run there.
pub(crate) fn strip_lean_comments_and_literals(src: &str) -> Result<String, String> {
    strip_lean(src, |_, _, _| {})
}

pub(crate) fn strip_lean_comments(src: &str) -> Result<String, String> {
    let mut text = String::with_capacity(src.len());
    strip_lean(src, |piece, range, blanked| {
        let literal = piece == Piece::Literal;
        text.push_str(if literal { &src[range] } else { blanked });
    })?;
    Ok(text)
}

/// Lean source without its comments, for a comparison that ignores how the code is laid out.
pub(crate) struct LeanText {
    text: String,
    /// For each byte of `text`, whether it only separates words. A blank in a literal or in «»
    /// does not.
    layout: Vec<bool>,
}

impl LeanText {
    pub(crate) fn read(src: &str) -> Result<Self, String> {
        let mut text = String::with_capacity(src.len());
        let mut layout = Vec::with_capacity(src.len());
        strip_lean(src, |piece, range, blanked| {
            let source = &src[range];
            let blank = match piece {
                Piece::Comment => true,
                Piece::Code => source.chars().all(char::is_whitespace),
                Piece::Name | Piece::Literal => false,
            };
            text.push_str(if piece == Piece::Comment {
                blanked
            } else {
                source
            });
            layout.resize(text.len(), blank);
        })?;
        Ok(Self { text, layout })
    }

    /// The part at `range` with one space for each stretch of layout.
    pub(crate) fn collapsed(&self, range: std::ops::Range<usize>) -> String {
        let mut out = String::with_capacity(range.len());
        let mut space = false;
        for (at, ch) in self.text[range.clone()].char_indices() {
            if self.layout[range.start + at] {
                space = !out.is_empty();
                continue;
            }
            if std::mem::take(&mut space) {
                out.push(' ');
            }
            out.push(ch);
        }
        out
    }

    pub(crate) fn all(&self) -> String {
        self.collapsed(0..self.text.len())
    }
}

/// Replaces comments, literals and the special characters in «» with blanks, so every offset
/// stays. `visit` gets each piece with its place in `src` and what replaces it.
pub(super) fn strip_lean(
    src: &str,
    mut visit: impl FnMut(Piece, std::ops::Range<usize>, &str),
) -> Result<String, String> {
    let mut state = StripState::new(src);
    while state.i < src.len() {
        let start = state.i;
        let piece = state.step();
        visit(piece, start..state.i, &state.out[start..]);
    }
    debug_assert_eq!(state.out.len(), state.src.len());
    if state.unterminated_ident {
        return Err(String::from("unterminated Lean escaped identifier"));
    }
    if state.block_depth > 0 {
        return Err(String::from("unterminated Lean block comment"));
    }
    if !state.frames.is_empty() {
        return Err(String::from("unterminated Lean string literal"));
    }
    Ok(state.out)
}

pub(crate) fn restore_escaped_idents(raw: &str, stripped: &str) -> String {
    debug_assert_eq!(raw.len(), stripped.len());
    let mut restored = stripped.to_owned();
    let mut i = 0;
    while i < stripped.len() {
        let rest = &stripped[i..];
        let Some(rel_start) = rest.find('«') else {
            break;
        };
        let start = i + rel_start;
        let after_open = start + '«'.len_utf8();
        let Some(rel_end) = stripped[after_open..].find('»') else {
            break;
        };
        let end = after_open + rel_end + '»'.len_utf8();
        restored.replace_range(start..end, &raw[start..end]);
        i = end;
    }
    restored
}

pub(crate) fn line_offsets(source: &str) -> impl Iterator<Item = (usize, &str)> {
    source.split_inclusive('\n').scan(0, |offset, line| {
        let start = *offset;
        *offset += line.len();
        Some((start, line))
    })
}
