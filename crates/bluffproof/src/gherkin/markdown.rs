use std::borrow::Cow;

use super::{atx_heading, error, is_thematic_break};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum FenceOrigin {
    Standalone,
    Bullet,
    ListItem,
}

pub(super) enum MdItem {
    Blank,
    Indented {
        line: usize,
        text: String,
    },
    Fence {
        line: usize,
        info: String,
        body: Vec<(usize, String)>,
        origin: FenceOrigin,
    },
    Line {
        line: usize,
        top_block: bool,
        bullet: Option<String>,
        text: String,
    },
}

#[derive(Clone, Copy)]
pub(super) struct Fence {
    pub(super) marker: u8,
    pub(super) length: usize,
}

impl Fence {
    pub(super) fn opening(text: &str) -> Option<(Self, &str)> {
        let marker = *text.as_bytes().first()?;
        if !matches!(marker, b'`' | b'~') {
            return None;
        }
        let length = text.bytes().take_while(|&byte| byte == marker).count();
        let info = trim_md(&text[length..]);
        // CommonMark 4.5: a backtick fence's info string cannot contain a backtick.
        (length >= 3 && !(marker == b'`' && info.contains('`')))
            .then_some((Self { marker, length }, info))
    }

    pub(super) fn closes(self, text: &str) -> bool {
        let end = text.trim_start_matches(char::from(self.marker));
        text.len() - end.len() >= self.length && trim_md(end).is_empty()
    }
}

struct OpenFence {
    fence: Fence,
    base: usize,
    line: usize,
    info: String,
    body: Vec<(usize, String)>,
    origin: FenceOrigin,
}

#[derive(Clone, Copy)]
struct ListMarker<'a> {
    is_bullet: bool,
    starts_at_one: bool,
    content_col: usize,
    indented_code: bool,
    item: &'a str,
}

#[derive(Clone, Copy)]
struct ListLevel {
    content_col: usize,
    has_content: bool,
}

/// Scans `CommonMark` blocks, lists, fences, and HTML comments in a single pass.
/// Keeps Markdown block rules consistent between slug discovery and feature parsing.
pub(super) struct Scanner<'a> {
    lines: std::iter::Enumerate<std::str::Lines<'a>>,
    comment: Option<usize>,
    fence: Option<OpenFence>,
    list_stack: Vec<ListLevel>,
    paragraph: bool,
    finished: bool,
}

impl<'a> Scanner<'a> {
    pub(super) fn new(source: &'a str) -> Self {
        Self {
            lines: source.lines().enumerate(),
            comment: None,
            fence: None,
            list_stack: Vec::new(),
            paragraph: false,
            finished: false,
        }
    }

    fn step(&mut self, line: usize, raw: &str) -> Result<Option<MdItem>, String> {
        if let Some(open) = self.fence.take() {
            return self.step_fence(line, raw, open);
        }
        if trim_md(raw).is_empty() {
            if self.comment.is_some() {
                return Ok(None);
            }
            pop_empty_list_items(&mut self.list_stack);
            self.paragraph = false;
            return Ok(Some(MdItem::Blank));
        }
        let (col, byte_idx) = indent_columns(raw);
        let was_in_comment = self.comment.is_some();
        let after_indent = &raw[byte_idx..];
        let open_paragraph = self.paragraph && !was_in_comment;
        if open_paragraph
            && col < active_list_base(&self.list_stack)
            && !starts_block_after_list_exit(&self.list_stack, after_indent, col)
        {
            return self.step_lazy(line, raw);
        }
        // Only a paragraph that every list item on this line still contains restricts which
        // list markers may interrupt it (CommonMark 5.2).
        let paragraph_is_container = open_paragraph && col >= active_list_base(&self.list_stack);
        pop_dedented(&mut self.list_stack, col);
        let active_base = active_list_base(&self.list_stack);
        if !was_in_comment && col - active_base > 3 {
            // CommonMark 4.4: indented code cannot interrupt a paragraph. Pipe rows stay code so
            // an over-indented table row is not read as part of the step above it.
            if open_paragraph && !after_indent.starts_with('|') {
                return self.step_lazy(line, raw);
            }
            mark_list_content(&mut self.list_stack);
            self.paragraph = false;
            return Ok(Some(MdItem::Indented {
                line,
                text: trim_md(after_indent).to_owned(),
            }));
        }
        if !was_in_comment
            && let Some(first) = parse_list_marker(after_indent, col)
            && (!paragraph_is_container || first.can_interrupt_paragraph())
        {
            return self.step_list_item(line, after_indent, first);
        }
        let starts_with_comment = was_in_comment || after_indent.starts_with("<!--");
        if !was_in_comment && starts_with_comment {
            // CommonMark 4.6: an HTML block of type 2 interrupts and closes the paragraph.
            self.paragraph = false;
        }
        let stripped = strip_html_comments(raw, line, &mut self.comment)?;
        mark_list_content(&mut self.list_stack);
        if self.comment.is_some() && (was_in_comment || trim_md(&stripped).is_empty()) {
            return Ok((!was_in_comment).then_some(MdItem::Blank));
        }
        if trim_md(&stripped).is_empty() {
            return Ok(Some(MdItem::Blank));
        }
        // Preserve the original container indent before a closed multi-line comment when
        // checking whether the trailing content still sits inside the active list level.
        let (adjusted, fence_source) = if starts_with_comment {
            let adjusted = format!("{}{}", &raw[..byte_idx], trim_md_start(&stripped));
            (Cow::Owned(adjusted), None)
        } else {
            (stripped, Some(trim_md(after_indent)))
        };
        self.step_visible(line, &adjusted, fence_source)
    }

    /// A paragraph continuation line below the list's content column stays inside the list
    /// item (`CommonMark` 5.2, lazy continuation), so the list stack is kept.
    fn step_lazy(&mut self, line: usize, raw: &str) -> Result<Option<MdItem>, String> {
        let stripped = strip_html_comments(raw, line, &mut self.comment)?;
        // A continuation line cannot start an HTML block, and a later ATX heading would end the
        // paragraph, so an unclosed inline comment here must not swallow the lines below it.
        if self.comment.take().is_some() {
            return Err(error(line, "unterminated HTML comment"));
        }
        mark_list_content(&mut self.list_stack);
        let text = trim_md(&stripped);
        if text.is_empty() {
            return Ok(Some(MdItem::Blank));
        }
        Ok(Some(MdItem::Line {
            line,
            top_block: false,
            bullet: None,
            text: text.to_owned(),
        }))
    }

    fn step_fence(
        &mut self,
        line: usize,
        raw: &str,
        mut open: OpenFence,
    ) -> Result<Option<MdItem>, String> {
        let trimmed = trim_md(raw);
        if trimmed.is_empty() {
            open.body.push((line, String::new()));
        } else {
            let (col, _) = indent_columns(raw);
            if col < open.base {
                return Err(error(open.line, "unterminated code fence"));
            }
            if col - open.base <= 3 && open.fence.closes(trimmed) {
                return Ok(Some(MdItem::Fence {
                    line: open.line,
                    info: open.info,
                    body: open.body,
                    origin: open.origin,
                }));
            }
            open.body.push((line, trimmed.to_owned()));
        }
        self.fence = Some(open);
        Ok(None)
    }

    /// `fence_source` is the line before comment removal, or `None` when the line starts inside
    /// or with an HTML comment, which `CommonMark` 4.6 reads as an HTML block and never a fence.
    fn step_visible(
        &mut self,
        line: usize,
        stripped: &str,
        fence_source: Option<&str>,
    ) -> Result<Option<MdItem>, String> {
        let trimmed = trim_md(stripped);
        let (col_after, idx_after) = indent_columns(stripped);
        pop_dedented(&mut self.list_stack, col_after);
        let active_base = active_list_base(&self.list_stack);
        if col_after - active_base > 3 {
            self.paragraph = false;
            return Ok(Some(MdItem::Indented {
                line,
                text: trim_md(&stripped[idx_after..]).to_owned(),
            }));
        }
        if let Some((fence, info)) = fence_source
            .map(|raw| raw_fence(raw, line))
            .transpose()?
            .flatten()
        {
            self.fence = Some(OpenFence {
                fence,
                base: active_base,
                line,
                info,
                body: Vec::new(),
                origin: FenceOrigin::Standalone,
            });
            self.paragraph = false;
            return Ok(None);
        }
        // A setext underline turns the open paragraph into a heading, which closes it.
        self.paragraph =
            !(self.paragraph && is_setext_underline(trimmed)) && opens_paragraph(trimmed);
        Ok(Some(MdItem::Line {
            line,
            top_block: self.list_stack.is_empty(),
            bullet: None,
            text: trimmed.to_owned(),
        }))
    }

    fn step_list_item(
        &mut self,
        line: usize,
        raw_after_indent: &str,
        first: ListMarker<'_>,
    ) -> Result<Option<MdItem>, String> {
        // Compute CommonMark list container columns from raw markers before comment removal so
        // inline comments neither shrink marker padding nor leak into indented code blocks.
        let top_block = self.list_stack.is_empty();
        mark_list_content(&mut self.list_stack);
        let mut levels = vec![ListLevel {
            content_col: first.content_col,
            has_content: !trim_md(first.item).is_empty(),
        }];
        let mut cur_item = first.item;
        let mut cur_col = first.content_col;
        let mut cur_indented = first.indented_code;
        while !cur_indented && !trim_md(cur_item).is_empty() {
            let Some(next) = parse_list_marker(cur_item, cur_col) else {
                break;
            };
            if let Some(prev) = levels.last_mut() {
                prev.has_content = true;
            }
            levels.push(ListLevel {
                content_col: next.content_col,
                has_content: !trim_md(next.item).is_empty(),
            });
            cur_col = next.content_col;
            cur_indented = next.indented_code;
            cur_item = next.item;
        }
        let depth = levels.len();
        self.list_stack.extend(levels);
        self.paragraph = false;
        if cur_indented {
            return Ok(Some(MdItem::Line {
                line,
                top_block,
                bullet: None,
                text: trim_md(raw_after_indent).to_owned(),
            }));
        }
        let stripped_item = strip_html_comments(cur_item, line, &mut self.comment)?;
        let item = trim_md(&stripped_item);
        if let Some((fence, info)) = raw_fence(trim_md(cur_item), line)? {
            mark_list_content(&mut self.list_stack);
            let origin = if depth == 1 && first.is_bullet && top_block {
                FenceOrigin::Bullet
            } else {
                FenceOrigin::ListItem
            };
            self.fence = Some(OpenFence {
                fence,
                base: cur_col,
                line,
                info,
                body: Vec::new(),
                origin,
            });
            return Ok(None);
        }
        let first_prefix = &first.item[..first.item.len() - cur_item.len()];
        let first_visible = format!("{first_prefix}{stripped_item}");
        let raw_prefix = &raw_after_indent[..raw_after_indent.len() - cur_item.len()];
        let text = trim_md(&format!("{raw_prefix}{stripped_item}")).to_owned();
        let bullet =
            (first.is_bullet && top_block).then(|| normalize_bullet_step(trim_md(&first_visible)));
        self.paragraph = opens_paragraph(item);
        Ok(Some(MdItem::Line {
            line,
            top_block,
            bullet,
            text,
        }))
    }
}

/// Classifies a fence opener from the line as written, because removing an HTML comment can
/// drop a backtick from the info string or join marker runs into a fence `CommonMark` 4.5 never
/// opens. The comment is removed from the info string only.
fn raw_fence(raw: &str, line: usize) -> Result<Option<(Fence, String)>, String> {
    let Some((fence, info)) = Fence::opening(raw) else {
        return Ok(None);
    };
    let info = strip_html_comments(info, line, &mut None)?;
    Ok(Some((fence, trim_md(&info).to_owned())))
}

fn normalize_bullet_step(raw_item: &str) -> String {
    if let Some(rest) = raw_item.strip_prefix("\\*")
        && rest.starts_with([' ', '\t'])
    {
        format!("*{rest}")
    } else {
        raw_item.to_owned()
    }
}

impl Iterator for Scanner<'_> {
    type Item = Result<MdItem, String>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.finished {
            return None;
        }
        loop {
            if let Some((index, raw)) = self.lines.next() {
                match self.step(index + 1, raw) {
                    Ok(Some(item)) => return Some(Ok(item)),
                    Ok(None) => {}
                    Err(err) => {
                        self.finished = true;
                        return Some(Err(err));
                    }
                }
            } else {
                self.finished = true;
                if let Some(open) = self.fence.take() {
                    return Some(Err(error(open.line, "unterminated code fence")));
                }
                if let Some(open_line) = self.comment.take() {
                    return Some(Err(error(open_line, "unterminated HTML comment")));
                }
                return None;
            }
        }
    }
}

pub(super) fn scan_markdown_prefix(source: &str) -> (Vec<MdItem>, Option<String>) {
    let mut items = Vec::new();
    for step in Scanner::new(source) {
        match step {
            Ok(item) => items.push(item),
            Err(err) => return (items, Some(err)),
        }
    }
    (items, None)
}

fn active_list_base(stack: &[ListLevel]) -> usize {
    stack.last().map_or(0, |level| level.content_col)
}

fn mark_list_content(stack: &mut [ListLevel]) {
    for level in stack.iter_mut() {
        level.has_content = true;
    }
}

// CommonMark section 5.2: an empty list item ends as soon as a blank line follows it before any content.
fn pop_empty_list_items(stack: &mut Vec<ListLevel>) {
    while stack.last().is_some_and(|level| !level.has_content) {
        stack.pop();
    }
}

fn pop_dedented(stack: &mut Vec<ListLevel>, col: usize) {
    while stack.last().is_some_and(|level| col < level.content_col) {
        stack.pop();
    }
}

impl ListMarker<'_> {
    /// `CommonMark` 5.2: an empty item, or an ordered item not starting at 1, cannot interrupt a
    /// paragraph.
    fn can_interrupt_paragraph(&self) -> bool {
        self.starts_at_one && !trim_md(self.item).is_empty()
    }
}

fn opens_paragraph(text: &str) -> bool {
    !text.is_empty()
        && atx_heading(text).is_none()
        && !is_thematic_break(text)
        && !text.starts_with('|')
}

fn is_setext_underline(text: &str) -> bool {
    let marker = text.bytes().next();
    matches!(marker, Some(b'-' | b'=')) && trim_md(text).bytes().all(|byte| Some(byte) == marker)
}

/// Whether a line that the open list item no longer contains starts a block of its own instead
/// of lazily continuing the item's paragraph. Pipe rows are kept out of lazy continuation, as
/// GFM reads them as table rows rather than paragraph text.
fn starts_block_after_list_exit(stack: &[ListLevel], after_indent: &str, col: usize) -> bool {
    let container_base = stack
        .iter()
        .rev()
        .map(|level| level.content_col)
        .find(|&content_col| content_col <= col)
        .unwrap_or(0);
    if col - container_base > 3 {
        return false;
    }
    let text = trim_md(after_indent);
    atx_heading(text).is_some()
        || is_thematic_break(text)
        || Fence::opening(text).is_some()
        || text.starts_with("<!--")
        || text.starts_with('>')
        || text.starts_with('|')
        || parse_list_marker(after_indent, col).is_some()
}

fn indent_columns(raw: &str) -> (usize, usize) {
    let mut col = 0;
    for (idx, ch) in raw.char_indices() {
        match ch {
            ' ' => col += 1,
            '\t' => col += 4 - (col % 4),
            _ => return (col, idx),
        }
    }
    (col, raw.len())
}

fn parse_list_marker(after_indent: &str, col: usize) -> Option<ListMarker<'_>> {
    if is_thematic_break(trim_md(after_indent)) {
        return None;
    }
    let bytes = after_indent.as_bytes();
    let (is_bullet, starts_at_one, marker_len) =
        if matches!(bytes.first(), Some(b'-' | b'*' | b'+')) {
            (true, true, 1)
        } else {
            let digits = bytes
                .iter()
                .take_while(|byte| byte.is_ascii_digit())
                .count();
            if (1..=9).contains(&digits) && matches!(bytes.get(digits), Some(b'.' | b')')) {
                (
                    false,
                    after_indent[..digits].parse() == Ok(1u32),
                    digits + 1,
                )
            } else {
                return None;
            }
        };
    let rest = &after_indent[marker_len..];
    if trim_md(rest).is_empty() {
        return Some(ListMarker {
            is_bullet,
            starts_at_one,
            content_col: col + marker_len + 1,
            indented_code: false,
            item: "",
        });
    }
    let mut after_ws_col = col + marker_len;
    let mut ws_bytes = 0;
    for (idx, ch) in rest.char_indices() {
        match ch {
            ' ' => after_ws_col += 1,
            '\t' => after_ws_col += 4 - (after_ws_col % 4),
            _ => {
                ws_bytes = idx;
                break;
            }
        }
    }
    let pad = after_ws_col - (col + marker_len);
    if pad == 0 {
        return None;
    }
    let indented_code = pad >= 5;
    Some(ListMarker {
        is_bullet,
        starts_at_one,
        content_col: if indented_code {
            col + marker_len + 1
        } else {
            after_ws_col
        },
        indented_code,
        item: &rest[ws_bytes..],
    })
}

fn closing_quote(text: &str) -> Option<usize> {
    let mut escaped = false;
    for (index, ch) in text.char_indices() {
        if escaped {
            escaped = false;
        } else if ch == '\\' {
            escaped = true;
        } else if ch == '"' {
            return Some(index + 1);
        }
    }
    None
}

fn closing_backtick_span(text: &str) -> Option<usize> {
    let ticks = text.bytes().take_while(|&byte| byte == b'`').count();
    let mut index = ticks;
    while index < text.len() {
        index += text[index..].find('`')?;
        let run = text[index..]
            .bytes()
            .take_while(|&byte| byte == b'`')
            .count();
        index += run;
        if run == ticks {
            return Some(index);
        }
    }
    None
}

fn strip_html_comments<'a>(
    text: &'a str,
    line: usize,
    comment: &mut Option<usize>,
) -> Result<Cow<'a, str>, String> {
    let mut index = 0;
    let mut visible = String::new();
    let mut changed = false;
    while index < text.len() {
        if comment.is_some() {
            let Some(end) = text[index..].find("-->") else {
                return Ok(Cow::Borrowed(""));
            };
            *comment = None;
            index += end + 3;
            changed = true;
            continue;
        }
        let rest = &text[index..];
        let Some(next) = scan_comment_stop(rest) else {
            return Ok(if changed {
                visible.push_str(rest);
                Cow::Owned(visible)
            } else {
                Cow::Borrowed(text)
            });
        };
        if next > 0 {
            if changed {
                visible.push_str(&rest[..next]);
            }
            index += next;
            continue;
        }
        // CommonMark 2.4: a backslash-escaped `<` cannot open a comment, and `\\` leaves the
        // next `<` live.
        if let Some(escaped) = rest.strip_prefix('\\') {
            let step = if escaped.starts_with(|ch: char| ch.is_ascii_punctuation()) {
                2
            } else {
                1
            };
            if changed {
                visible.push_str(&rest[..step]);
            }
            index += step;
            continue;
        }
        if rest.starts_with('"')
            && let Some(end) = closing_quote(&rest[1..])
        {
            if changed {
                visible.push_str(&rest[..=end]);
            }
            index += end + 1;
            continue;
        }
        if rest.starts_with('`') {
            let span_len = closing_backtick_span(rest)
                .unwrap_or_else(|| rest.bytes().take_while(|&byte| byte == b'`').count());
            if changed {
                visible.push_str(&rest[..span_len]);
            }
            index += span_len;
            continue;
        }
        if rest.starts_with("<!--") {
            if !changed {
                visible.push_str(&text[..index]);
                changed = true;
            }
            // CommonMark 0.31 closes `<!-->` and `<!--->` on the spot, so the search for `-->`
            // starts inside the opener.
            if let Some(end) = rest[2..].find("-->") {
                index += 2 + end + 3;
            } else if trim_md(&visible).is_empty() {
                *comment = Some(line);
                return Ok(Cow::Owned(visible));
            } else {
                return Err(error(line, "unterminated HTML comment"));
            }
            continue;
        }
        let step = rest.chars().next().map_or(1, char::len_utf8);
        if changed {
            visible.push_str(&rest[..step]);
        }
        index += step;
    }
    Ok(if changed {
        Cow::Owned(visible)
    } else {
        Cow::Borrowed(text)
    })
}

fn scan_comment_stop(rest: &str) -> Option<usize> {
    for (offset, &byte) in rest.as_bytes().iter().enumerate() {
        if matches!(byte, b'"' | b'`' | b'\\')
            || (byte == b'<' && rest[offset..].starts_with("<!--"))
        {
            return Some(offset);
        }
    }
    None
}

/// `CommonMark` treats only space and tab as whitespace in block structure, so U+00A0 and other
/// Unicode spaces stay part of the line content.
pub(super) fn trim_md(text: &str) -> &str {
    text.trim_matches([' ', '\t'])
}

fn trim_md_start(text: &str) -> &str {
    text.trim_start_matches([' ', '\t'])
}

/// A line that opens a backtick fence apart from a backtick in its info string, which
/// `CommonMark` 4.5 reads as paragraph text instead.
pub(super) fn has_backtick_info(text: &str) -> bool {
    let ticks = text.bytes().take_while(|&byte| byte == b'`').count();
    ticks >= 3 && text[ticks..].contains('`')
}

/// Whether `text` holds struck-through text outside code spans: two runs of one or two `~`,
/// the first before a character other than a space and the second after one.
pub(super) fn is_struck(text: &str) -> bool {
    let mut open = [false; 2];
    let mut in_code = false;
    let mut previous = ' ';
    let mut chars = text.chars().peekable();
    while let Some(ch) = chars.next() {
        in_code ^= ch == '`';
        if ch != '~' || in_code {
            previous = ch;
            continue;
        }
        let mut length = 1;
        while chars.next_if_eq(&'~').is_some() {
            length += 1;
        }
        if let Some(open) = open.get_mut(length - 1) {
            if *open && !previous.is_whitespace() {
                return true;
            }
            *open |= chars.peek().is_some_and(|next| !next.is_whitespace());
        }
        previous = ch;
    }
    false
}
