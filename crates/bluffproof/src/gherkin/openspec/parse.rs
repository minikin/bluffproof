//! Reads `OpenSpec` Markdown: main specs, change deltas, and the scenario bullets of both.
//!
//! The structure rules follow the `OpenSpec` CLI, so both tools see the same requirements.
//! Anything that reads as a requirement, scenario or step to a person but not to these rules is
//! an error, because it would otherwise go unverified without a word.

use std::fmt::Write as _;
use std::path::PathBuf;

use super::Text;

use super::super::{
    Attachment, Block, Case, Clause, Dialect, FILE_LINES, Feature, FeatureSpec, STRUCK_HEADING,
    Step, error, finish_block, finish_feature, is_gfm_delimiter_row, is_named_tag_prefix,
    is_struck, is_table_header, is_unicode_blank, parse_markdown_tags, parse_row,
    strip_list_marker, title,
    values::{binding, dropped_value, split_bindings},
    without_invisible,
};

/// The files read so far, in the order their line numbers were handed out.
#[derive(Default)]
pub(super) struct Sources(Vec<PathBuf>, pub(super) Vec<String>);

impl Sources {
    fn add(&mut self, path: PathBuf) -> usize {
        self.0.push(path);
        (self.0.len() - 1) * FILE_LINES
    }

    /// Turns the `line N: ` prefix of `message` into the file and the line in it.
    pub(super) fn locate(&self, message: &str) -> String {
        let located = message
            .strip_prefix("line ")
            .and_then(|rest| rest.split_once(": "))
            .and_then(|(line, rest)| Some((line.parse::<usize>().ok()?, rest)))
            .and_then(|(line, rest)| Some((self.0.get(line / FILE_LINES)?, line, rest)));
        located.map_or_else(
            || message.to_owned(),
            |(path, line, rest)| {
                let rest = self.locate_other(rest, path);
                format!("{}: line {}: {rest}", path.display(), line % FILE_LINES)
            },
        )
    }

    /// Turns a final `on line N`, the second place a message names, into its line in its file.
    fn locate_other(&self, message: &str, first: &PathBuf) -> String {
        let other = message.rsplit_once(" on line ").and_then(|(text, line)| {
            let line: usize = line.parse().ok()?;
            Some((text, self.0.get(line / FILE_LINES)?, line % FILE_LINES))
        });
        match other {
            Some((text, path, line)) if path == first => format!("{text} on line {line}"),
            Some((text, path, line)) => format!("{text} on line {line} of {}", path.display()),
            None => message.to_owned(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Fence {
    Open(String),
    Body,
    Close,
}

#[derive(Clone, Debug)]
struct Line {
    at: usize,
    text: String,
    fence: Option<Fence>,
    /// The line lies wholly in an HTML comment.
    hidden: bool,
    /// The line holds both visible text and an HTML comment.
    mixed: bool,
}

impl Line {
    /// The text that structure is read from. Fenced and commented-out lines have none.
    fn live(&self) -> &str {
        if self.fence.is_some() || self.hidden {
            ""
        } else {
            &self.text
        }
    }
}

/// One `### Requirement:` block, up to the next requirement or the end of its section.
#[derive(Clone, Debug)]
pub(super) struct Requirement {
    name: String,
    lines: Vec<Line>,
}

impl Requirement {
    fn at(&self) -> usize {
        self.lines.first().map_or(1, |line| line.at)
    }

    /// The block's text without its trailing blank lines, as `openspec archive` compares it.
    fn raw(&self) -> String {
        let text: Vec<_> = self.lines.iter().map(|line| line.text.as_str()).collect();
        text.join("\n").trim().to_owned()
    }

    fn scenario_names(&self) -> Vec<&str> {
        self.lines
            .iter()
            .filter_map(|line| heading(line.live()))
            .filter(|(level, _)| *level == 4)
            .map(|(_, text)| labelled(text, "Scenario").unwrap_or(text))
            .collect()
    }
}

/// The parts of a main spec that verification reads.
#[derive(Clone, Debug, Default)]
pub(super) struct Spec {
    /// Tag lines from the Purpose section.
    tags: Vec<Line>,
    requirements: Vec<Requirement>,
    /// The visible text outside the Requirements section.
    context: String,
    /// The line errors about the whole spec point at.
    at: usize,
}

impl Spec {
    pub(super) fn is_empty(&self) -> bool {
        self.requirements.is_empty()
    }

    pub(super) fn text(&self) -> Text {
        let mut enums: Vec<&str> = self.tags.iter().map(|tag| tag.text.as_str()).collect();
        let mut requirements = Vec::new();
        for requirement in &self.requirements {
            let above = requirement.lines[1..]
                .iter()
                .take_while(|line| heading(line.live()).is_none());
            let (tags, prose): (Vec<&Line>, Vec<&Line>) = above.partition(|line| is_tag(line));
            enums.extend(tags.iter().map(|tag| tag.text.as_str()));
            requirements.push((requirement.name.clone(), visible(prose)));
        }
        let enums = enums
            .iter()
            .flat_map(|line| line.split("@enum(").skip(1))
            .filter_map(|tag| tag.split_once(')')?.0.split_once(':'))
            .map(|(field, variants)| {
                let variants: Vec<_> = variants.split(',').map(str::trim).collect();
                (field.trim().to_owned(), variants.join(", "))
            })
            .collect();
        // Archiving a change may only reflow blank lines, so whitespace does not count.
        let mut verified = visible(&self.tags);
        for requirement in &self.requirements {
            let _ = write!(
                verified,
                "\n{}\n{}",
                requirement.name,
                visible(&requirement.lines[1..])
            );
        }
        Text {
            requirements,
            enums,
            verified,
            context: self.context.clone(),
        }
    }
}

#[derive(Default)]
struct Delta {
    tags: Vec<Line>,
    /// The Purpose holds an HTML comment, so archive replaces it with a placeholder.
    purpose_dropped: bool,
    added: Vec<Requirement>,
    modified: Vec<Requirement>,
    removed: Vec<(usize, String)>,
    renamed: Vec<Rename>,
}

struct Rename {
    at: usize,
    from: String,
    to: String,
}

/// Splits `source` into lines and marks the fenced and commented-out ones.
fn scan(source: &str, base: usize) -> Result<Vec<Line>, String> {
    let source = source.strip_prefix('\u{feff}').unwrap_or(source);
    let source = source.replace("\r\n", "\n").replace('\r', "\n");
    let mut lines: Vec<Line> = source
        .split('\n')
        .enumerate()
        .map(|(index, text)| Line {
            at: base + index + 1,
            text: text.to_owned(),
            fence: None,
            hidden: false,
            mixed: false,
        })
        .collect();
    if lines.len() >= FILE_LINES {
        return Err(error(base + 1, "the file has too many lines"));
    }
    mark_fences(&mut lines)?;
    mark_comments(&mut lines)?;
    Ok(lines)
}

/// Leading `CommonMark` indentation columns (4-column tab stops) and the rest of `text`.
fn leading_indent(text: &str) -> (usize, &str) {
    let mut columns = 0;
    for (index, byte) in text.bytes().enumerate() {
        match byte {
            b' ' => columns += 1,
            b'\t' => columns = (columns / 4 + 1) * 4,
            _ => return (columns, &text[index..]),
        }
    }
    (columns, "")
}

/// The marker, its length and the info string of a trimmed line that opens a code fence.
fn fence_marker(trimmed: &str) -> Option<(char, usize, &str)> {
    let marker = trimmed
        .chars()
        .next()
        .filter(|ch| matches!(ch, '`' | '~'))?;
    let length = trimmed.chars().take_while(|&ch| ch == marker).count();
    let info = &trimmed[length..];
    (length >= 3 && !(marker == '`' && info.contains('`'))).then_some((
        marker,
        length,
        info.trim_matches([' ', '\t']),
    ))
}

fn mark_fences(lines: &mut [Line]) -> Result<(), String> {
    struct OpenFence {
        at: usize,
        marker: char,
        length: usize,
        indent: usize,
    }
    let mut open: Option<OpenFence> = None;
    for line in lines {
        let (indent, trimmed) = leading_indent(&line.text);
        let marker = fence_marker(trimmed);
        let Some(fence) = &open else {
            if let Some((marker, length, info)) = marker {
                line.fence = Some(Fence::Open(info.to_ascii_lowercase()));
                open = Some(OpenFence {
                    at: line.at,
                    marker,
                    length,
                    indent,
                });
            }
            continue;
        };
        // A list item, an indented code block, and any fence inside them end at a less-indented
        // line, so a reader sees this line outside the fence although OpenSpec skips it.
        if !trimmed.is_empty() && indent < fence.indent {
            return Err(error(
                line.at,
                "this line sits inside an indented code fence without its indentation, so a reader sees it outside the fence while OpenSpec skips it; close the fence first, or indent the line",
            ));
        }
        if marker.is_some_and(|(marker, length, info)| {
            marker == fence.marker && length >= fence.length && info.is_empty()
        }) {
            if indent > fence.indent + 3 {
                return Err(error(
                    line.at,
                    "this closing code fence is indented by 4 or more spaces, so CommonMark keeps the fence open while OpenSpec closes it; align it with the opening fence",
                ));
            }
            line.fence = Some(Fence::Close);
            open = None;
            continue;
        }
        line.fence = Some(Fence::Body);
    }
    open.map_or(Ok(()), |fence| {
        Err(error(
            fence.at,
            "this code fence is never closed, so it hides the rest of the file; close it",
        ))
    })
}

/// The byte ranges of `text` inside an HTML comment, and whether one is still open at the end.
fn comment_spans(text: &str, open: bool) -> (Vec<(usize, usize)>, bool) {
    let mut spans = Vec::new();
    // Where the current comment starts, and where its end may first appear.
    let mut comment = open.then_some((0, 0));
    let mut index = 0;
    loop {
        let Some((start, body)) = comment
            .take()
            .or_else(|| next_comment(text, index).map(|at| (at, at + "<!--".len())))
        else {
            return (spans, false);
        };
        let close = ["-->", "--!>"]
            .iter()
            .filter_map(|end| text[body..].find(end).map(|at| body + at + end.len()))
            .min();
        let Some(close) = close else {
            spans.push((start, text.len()));
            return (spans, true);
        };
        spans.push((start, close));
        index = close;
    }
}

/// The next `<!--` from `index` that is not inside an inline code span.
fn next_comment(text: &str, mut index: usize) -> Option<usize> {
    while index < text.len() {
        let rest = &text[index..];
        if rest.starts_with("<!--") {
            return Some(index);
        }
        let ticks = rest.bytes().take_while(|&byte| byte == b'`').count();
        if ticks == 0 {
            index += rest.chars().next().map_or(1, char::len_utf8);
            continue;
        }
        index += ticks;
        let mut after = index;
        while let Some(found) = text[after..].find('`') {
            let at = after + found;
            let run = text[at..].bytes().take_while(|&byte| byte == b'`').count();
            after = at + run;
            if run == ticks {
                index = after;
                break;
            }
        }
    }
    None
}

fn mark_comments(lines: &mut [Line]) -> Result<(), String> {
    let mut open: Option<usize> = None;
    for line in lines {
        if line.fence.is_some() {
            if let Some(at) = open {
                return Err(error(
                    line.at,
                    format!(
                        "a code fence inside the HTML comment from line {} hides different lines from OpenSpec than from a reader; delete the comment",
                        at % FILE_LINES
                    ),
                ));
            }
            continue;
        }
        let (spans, still_open) = comment_spans(&line.text, open.is_some());
        let mut visible = String::new();
        let mut pieces = Vec::new();
        let mut last = 0;
        for &(start, end) in &spans {
            visible.push_str(&line.text[last..start]);
            pieces.push(&line.text[last..start]);
            pieces.push(line.text[start..end].trim_start_matches("<!--"));
            last = end;
        }
        visible.push_str(&line.text[last..]);
        pieces.push(&line.text[last..]);
        if !spans.is_empty() {
            line.hidden = visible.trim().is_empty();
            line.mixed = !line.hidden;
            if pieces.into_iter().any(|piece| {
                looks_like(piece).is_some()
                    || step(piece).is_some()
                    || piece.trim_start().starts_with('|')
            }) {
                return Err(error(
                    line.at,
                    "an HTML comment hides or shares this line with a requirement, scenario, step or table row; delete the comment or move it to its own line",
                ));
            }
        }
        open = match (still_open, open) {
            (true, None) => Some(line.at),
            (true, at) => at,
            (false, _) => None,
        };
    }
    open.map_or(Ok(()), |at| {
        Err(error(
            at,
            "this HTML comment is never closed, so it hides the rest of the file; close it with -->",
        ))
    })
}

/// An unindented ATX heading, with its closing hashes removed.
fn heading(text: &str) -> Option<(usize, &str)> {
    let level = text.bytes().take_while(|&byte| byte == b'#').count();
    let rest = &text[level..];
    if !(1..=6).contains(&level) || !(rest.is_empty() || rest.starts_with([' ', '\t'])) {
        return None;
    }
    let rest = rest.trim();
    let open = rest.trim_end_matches('#');
    Some((
        level,
        if open.is_empty() || open.ends_with([' ', '\t']) {
            open.trim()
        } else {
            rest
        },
    ))
}

/// The name after `label:` in a heading such as `Requirement: Orders ship once`.
fn labelled<'a>(text: &'a str, label: &str) -> Option<&'a str> {
    let head = text.get(..label.len())?;
    head.eq_ignore_ascii_case(label)
        .then(|| text[label.len()..].strip_prefix(':').map(str::trim))
        .flatten()
}

/// The name of a `### Requirement:` heading in the one spelling every `OpenSpec` reader accepts.
fn requirement_name(line: &Line) -> Option<&str> {
    heading(line.live())
        .filter(|(level, _)| *level == 3)
        .and_then(|(_, text)| labelled(text, "Requirement"))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Lookalike {
    Requirement,
    Scenario,
    DeltaSection,
    Tag,
}

impl Lookalike {
    fn advice(self) -> &'static str {
        match self {
            Self::Requirement => {
                "this reads as a requirement but is not one OpenSpec verifies here; write `### Requirement: <name>`, unindented, inside the Requirements section"
            }
            Self::Scenario => {
                "this reads as a scenario but is not one OpenSpec verifies here; write `#### Scenario: <name>`, unindented, under a requirement"
            }
            Self::DeltaSection => {
                "a delta heading belongs only in openspec/changes/<change>/specs/; a main spec uses `## Requirements`"
            }
            Self::Tag => {
                "write `@enum(field: first, second)`, `@int(field)`, `@optional(field)`, `@range(field, 0..100)` or `@stateful` on its own line, in backticks, in the Purpose or in a requirement's text before its first scenario; the capability path replaces @slug"
            }
        }
    }
}

const TAG_CALLS: [&str; 5] = ["@enum(", "@slug(", "@int(", "@optional(", "@range("];

/// Whether a line reads as a requirement or scenario heading once the decoration around it is
/// ignored: indentation, quote and list markers, emphasis, HTML tags, a wrong heading level, a
/// missing space or colon, and characters that render as nothing.
fn looks_like(text: &str) -> Option<Lookalike> {
    // An escaped or entity-encoded hash still shows as `### Requirement:` to a reader.
    let visible = without_invisible(text).replace("&#35;", "#");
    let mut rest = visible.as_str();
    let mut hashes = 0;
    loop {
        let trimmed = rest.trim_start_matches(|ch| is_unicode_blank(ch) || ">*_`\\".contains(ch));
        let next = if let Some(after) = trimmed.strip_prefix('#') {
            hashes += 1;
            after
        } else if let Some(after) = strip_list_marker(trimmed) {
            after
        } else if let Some((_, after)) = trimmed
            .strip_prefix('<')
            .and_then(|tag| tag.split_once('>'))
        {
            after
        } else {
            rest = trimmed;
            break;
        };
        rest = next;
    }
    let lower = rest.to_lowercase();
    let mut tags = ["@enum", "@stateful"].iter().chain(&TAG_CALLS);
    if tags.any(|tag| lower.starts_with(tag)) {
        return Some(Lookalike::Tag);
    }
    if hashes > 0
        && ["added", "modified", "removed", "renamed"]
            .iter()
            .any(|word| {
                lower
                    .strip_prefix(word)
                    .is_some_and(|rest| rest.trim_start().starts_with("requirement"))
            })
    {
        return Some(Lookalike::DeltaSection);
    }
    for (word, kind) in [
        ("requirement", Lookalike::Requirement),
        ("scenario", Lookalike::Scenario),
    ] {
        let Some(after) = lower.strip_prefix(word) else {
            continue;
        };
        // A single `#` is the document title, which may well name scenarios.
        if hashes > 1 && !after.starts_with(|ch: char| ch.is_alphanumeric() && ch != 's') {
            return Some(kind);
        }
        let after = after
            .strip_prefix(" outline")
            .or_else(|| after.strip_prefix(" template"))
            .unwrap_or(after);
        let after = after.trim_start_matches(|ch: char| {
            is_unicode_blank(ch) || ch.is_ascii_digit() || "*_`#.".contains(ch)
        });
        if after.starts_with([':', '\u{ff1a}']) {
            return Some(kind);
        }
    }
    // A tag anywhere else on the line would be dropped.
    (TAG_CALLS.iter().any(|tag| lower.contains(tag))).then_some(Lookalike::Tag)
}

struct Keyword<'a> {
    name: &'static str,
    text: &'a str,
    bullet: bool,
    bold: bool,
}

/// The keyword and text of a step: bold in any case (`**WHEN**`, `**Given:**`), or bare and
/// uppercase in a list item. A bare word that opens a paragraph is requirement prose.
fn step(text: &str) -> Option<Keyword<'_>> {
    const KEYWORDS: [&str; 5] = ["GIVEN", "WHEN", "THEN", "AND", "BUT"];
    let text = text.trim_start_matches(is_unicode_blank);
    let (text, bullet) = strip_list_marker(text).map_or((text, false), |rest| {
        (rest.trim_start_matches(is_unicode_blank), true)
    });
    let bold = ["**", "__"].into_iter().find(|mark| text.starts_with(mark));
    let word = &text[bold.map_or(0, str::len)..];
    let end = word
        .find(|ch: char| !ch.is_ascii_alphabetic())
        .unwrap_or(word.len());
    let name = KEYWORDS.into_iter().find(|keyword| {
        if bold.is_some() {
            keyword.eq_ignore_ascii_case(&word[..end])
        } else {
            *keyword == &word[..end]
        }
    })?;
    let mut rest = &word[end..];
    if let Some(mark) = bold {
        rest = rest.strip_prefix(':').unwrap_or(rest).strip_prefix(mark)?;
    }
    let rest = rest.strip_prefix(':').unwrap_or(rest);
    if !(rest.is_empty() || rest.starts_with(is_unicode_blank)) {
        return None;
    }
    let bold = bold.is_some();
    (bullet || bold).then(|| Keyword {
        name,
        text: rest.trim(),
        bullet,
        bold,
    })
}

fn check_prose(line: &Line) -> Result<(), String> {
    let text = line.live();
    if let Some(kind) = looks_like(text) {
        return Err(error(line.at, kind.advice()));
    }
    // Requirement prose may list `- WHEN ...` conditions in bare capitals.
    if step(text).is_some_and(|step| step.bold) {
        return Err(error(
            line.at,
            "this step is outside every scenario, so nothing checks it; put it under a `#### Scenario: <name>` heading",
        ));
    }
    Ok(())
}

/// A paragraph line that a setext underline turns into a `Requirement` heading is caught by its
/// text already, so only the underlined section titles need the next line.
fn check_setext(lines: &[Line]) -> Result<(), String> {
    for pair in lines.windows(2) {
        let underline = pair[1].live().trim();
        if !underline.is_empty()
            && (underline.bytes().all(|byte| byte == b'=')
                || underline.bytes().all(|byte| byte == b'-'))
            && pair[0]
                .live()
                .trim()
                .to_lowercase()
                .ends_with("requirements")
        {
            return Err(error(
                pair[0].at,
                "OpenSpec does not read an underlined heading; write it with `## `",
            ));
        }
    }
    Ok(())
}

fn is_tag(line: &Line) -> bool {
    is_named_tag_prefix(line.live().trim().trim_start_matches('`').trim_start())
}

/// The words a reader sees in `lines`, fenced code included.
fn visible<'a>(lines: impl IntoIterator<Item = &'a Line>) -> String {
    let words: Vec<&str> = lines
        .into_iter()
        .filter(|line| !line.hidden)
        .flat_map(|line| line.text.split_whitespace())
        .collect();
    words.join(" ")
}

/// Collects a tag line, or checks that a prose line hides nothing.
fn tag_or_prose(line: &Line, tags: &mut Vec<Line>) -> Result<(), String> {
    let text = line.live().trim();
    if is_tag(line) {
        if text.contains("@slug") || line.mixed {
            return Err(error(line.at, Lookalike::Tag.advice()));
        }
        tags.push(line.clone());
        return Ok(());
    }
    check_prose(line)
}

fn check_struck(at: usize, title: &str) -> Result<(), String> {
    if is_struck(title) {
        return Err(error(at, STRUCK_HEADING));
    }
    Ok(())
}

/// Splits a section body into requirement blocks. Lines before the first go to `preamble`.
fn blocks(
    lines: &[Line],
    mut preamble: impl FnMut(&Line) -> Result<(), String>,
) -> Result<Vec<Requirement>, String> {
    let mut found: Vec<Requirement> = Vec::new();
    for line in lines {
        if let Some(name) = requirement_name(line) {
            if name.is_empty() {
                return Err(error(line.at, "`### Requirement:` needs a name"));
            }
            check_struck(line.at, name)?;
            found.push(Requirement {
                name: name.to_owned(),
                lines: vec![line.clone()],
            });
            continue;
        }
        if let Some(block) = found.last_mut() {
            block.lines.push(line.clone());
        } else if heading(line.live()).is_some() {
            return Err(error(
                line.at,
                "unexpected heading before the first requirement; write `### Requirement: <name>`",
            ));
        } else {
            preamble(line)?;
        }
    }
    Ok(found)
}

/// A `## ` heading line, its text, and the lines up to the next one.
type Section<'a> = (&'a Line, &'a str, &'a [Line]);

/// The `## ` sections of a file, after the lines above the first one.
fn sections(lines: &[Line]) -> (&[Line], Vec<Section<'_>>) {
    let starts: Vec<usize> = lines
        .iter()
        .enumerate()
        .filter(|(_, line)| heading(line.live()).is_some_and(|(level, _)| level == 2))
        .map(|(index, _)| index)
        .collect();
    let sections = starts
        .iter()
        .enumerate()
        .map(|(nth, &start)| {
            let end = starts.get(nth + 1).copied().unwrap_or(lines.len());
            let name = heading(&lines[start].text).map_or("", |(_, name)| name);
            (&lines[start], name, &lines[start + 1..end])
        })
        .collect();
    (
        &lines[..starts.first().copied().unwrap_or(lines.len())],
        sections,
    )
}

/// Case and spacing folded away, the way `openspec archive` spots a mistyped header.
fn fold(name: &str) -> String {
    name.split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
        .to_lowercase()
}

pub(super) fn parse_main(
    sources: &mut Sources,
    path: PathBuf,
    source: &str,
) -> Result<Spec, String> {
    let base = sources.add(path);
    read_main(source, base).map_err(|message| sources.locate(&message))
}

/// Reads the `## ` sections into `spec` and `context`, and returns the lines of the `Purpose` and
/// `Requirements` headers.
fn read_main_sections<'a>(
    sections: Vec<Section<'a>>,
    spec: &mut Spec,
    context: &mut Vec<&'a Line>,
) -> Result<[Option<usize>; 2], String> {
    let mut purpose = None;
    let mut requirements = None;
    for (header, name, body) in sections {
        let seen = match name.to_ascii_lowercase().as_str() {
            "purpose" => {
                read_purpose(body, &mut spec.tags, context)?;
                &mut purpose
            }
            "requirements" => {
                spec.requirements = blocks(body, check_prose)?;
                spec.at = header.at;
                &mut requirements
            }
            _ => {
                check_prose(header)?;
                body.iter().try_for_each(check_prose)?;
                context.push(header);
                context.extend(body);
                continue;
            }
        };
        check_first(seen.replace(header.at), header, name)?;
    }
    Ok([purpose, requirements])
}

fn read_main(source: &str, base: usize) -> Result<Spec, String> {
    let lines = scan(source, base)?;
    check_setext(&lines)?;
    let (preamble, sections) = sections(&lines);
    preamble.iter().try_for_each(check_prose)?;
    let mut spec = Spec {
        at: base + 1,
        ..Spec::default()
    };
    let mut context: Vec<&Line> = preamble.iter().collect();
    let [purpose, requirements] = read_main_sections(sections, &mut spec, &mut context)?;
    spec.context = visible(context);
    check_present(base, [("Purpose", purpose), ("Requirements", requirements)])?;
    check_unique_names(&spec.requirements)?;
    Ok(spec)
}

/// The Purpose holds tags and prose, and the prose is part of the context.
fn read_purpose<'a>(
    body: &'a [Line],
    tags: &mut Vec<Line>,
    context: &mut Vec<&'a Line>,
) -> Result<(), String> {
    for line in body {
        tag_or_prose(line, tags)?;
    }
    context.extend(body.iter().filter(|line| !is_tag(line)));
    Ok(())
}

/// `earlier` is the line of the same section seen before, which there must not be.
fn check_first(earlier: Option<usize>, header: &Line, name: &str) -> Result<(), String> {
    earlier.map_or(Ok(()), |first| {
        Err(error(
            header.at,
            format!(
                "a second `## {name}` section after the one on line {}; OpenSpec reads only the first",
                first % FILE_LINES
            ),
        ))
    })
}

/// Each section has the line it was found on.
fn check_present(base: usize, sections: [(&str, Option<usize>); 2]) -> Result<(), String> {
    for (name, found) in sections {
        if found.is_none() {
            return Err(error(base + 1, format!("missing `## {name}` section")));
        }
    }
    Ok(())
}

fn check_unique_names(requirements: &[Requirement]) -> Result<(), String> {
    for (index, requirement) in requirements.iter().enumerate() {
        if let Some(first) = requirements[..index]
            .iter()
            .find(|first| fold(&first.name) == fold(&requirement.name))
        {
            return Err(error(
                requirement.at(),
                format!(
                    "requirement {:?} repeats the one on line {}; give each requirement its own name",
                    requirement.name,
                    first.at() % FILE_LINES
                ),
            ));
        }
    }
    Ok(())
}

fn read_delta(source: &str, base: usize) -> Result<Delta, String> {
    let lines = scan(source, base)?;
    check_setext(&lines)?;
    let (preamble, sections) = sections(&lines);
    preamble.iter().try_for_each(check_prose)?;
    let mut delta = Delta::default();
    for section in sections {
        read_delta_section(&mut delta, section)?;
    }
    if delta.added.is_empty()
        && delta.modified.is_empty()
        && delta.removed.is_empty()
        && delta.renamed.is_empty()
    {
        return Err(error(
            base + 1,
            "no requirement changes found; add them under `## ADDED Requirements`, `## MODIFIED Requirements`, `## REMOVED Requirements` or `## RENAMED Requirements`",
        ));
    }
    Ok(delta)
}

fn read_delta_section(delta: &mut Delta, (header, name, body): Section<'_>) -> Result<(), String> {
    match name.to_lowercase().as_str() {
        "purpose" => read_delta_purpose(delta, body)?,
        "added requirements" => delta.added.extend(blocks(body, check_prose)?),
        "modified requirements" => delta.modified.extend(blocks(body, check_prose)?),
        "removed requirements" => read_removed(body, &mut delta.removed)?,
        "renamed requirements" => read_renamed(body, &mut delta.renamed)?,
        other => read_other_section(header, other, body)?,
    }
    Ok(())
}

/// A section that no operation reads, which must not look like one that does.
fn read_other_section(header: &Line, name: &str, body: &[Line]) -> Result<(), String> {
    if fold(name).ends_with("requirements") || fold(name).ends_with("requirement") {
        return Err(error(
            header.at,
            "not a delta section, so nothing under it would be applied; use `## ADDED Requirements`, `## MODIFIED Requirements`, `## REMOVED Requirements` or `## RENAMED Requirements`",
        ));
    }
    check_prose(header)?;
    body.iter().try_for_each(check_prose)
}

fn read_delta_purpose(delta: &mut Delta, body: &[Line]) -> Result<(), String> {
    delta.purpose_dropped |= body.iter().any(|line| line.hidden || line.mixed);
    for line in body {
        tag_or_prose(line, &mut delta.tags)?;
    }
    Ok(())
}

/// The requirement name in a heading quoted inside a list item, `` `### Requirement: Name` ``.
fn quoted_requirement(text: &str) -> Option<String> {
    let text = text.trim();
    let text = text.strip_prefix('`').unwrap_or(text);
    let text = text.strip_suffix('`').unwrap_or(text);
    let name = heading(text)
        .filter(|(level, _)| *level == 3)
        .and_then(|(_, text)| text.strip_prefix("Requirement:"))?
        .trim();
    (!name.is_empty()).then(|| name.to_owned())
}

fn bullet(text: &str) -> Option<&str> {
    let text = text.trim_start();
    text.strip_prefix(['-', '*', '+'])
}

fn read_removed(body: &[Line], removed: &mut Vec<(usize, String)>) -> Result<(), String> {
    for line in body {
        let text = line.live();
        let name = requirement_name(line)
            .map(str::to_owned)
            .or_else(|| bullet(text).and_then(quoted_requirement));
        match name {
            Some(name) if name.is_empty() => {
                return Err(error(line.at, "`### Requirement:` needs a name"));
            }
            Some(name) => {
                check_struck(line.at, &name)?;
                removed.push((line.at, name));
            }
            None if matches!(looks_like(text), Some(Lookalike::Requirement)) => {
                return Err(error(
                    line.at,
                    "OpenSpec does not read this as a removal; write `### Requirement: <name>`",
                ));
            }
            None => {}
        }
    }
    Ok(())
}

fn read_renamed(body: &[Line], renamed: &mut Vec<Rename>) -> Result<(), String> {
    const PAIR: &str = "write each rename as a `- FROM: `### Requirement: <old>`` line followed by its `- TO: `### Requirement: <new>`` line";
    let mut from: Option<(usize, String)> = None;
    for line in body {
        let text = line.live();
        let item = bullet(text).unwrap_or(text).trim_start();
        let side = |label: &str| item.strip_prefix(label).and_then(quoted_requirement);
        if let Some(name) = side("FROM:") {
            if from.replace((line.at, name)).is_some() {
                return Err(error(line.at, PAIR));
            }
        } else if let Some(to) = side("TO:") {
            let (at, from) = from.take().ok_or_else(|| error(line.at, PAIR))?;
            renamed.push(Rename { at, from, to });
        } else {
            let lower = text.to_lowercase();
            if lower.contains("requirement:") || lower.contains("from:") || lower.contains("to:") {
                return Err(error(line.at, PAIR));
            }
        }
    }
    from.map_or(Ok(()), |(at, _)| Err(error(at, PAIR)))
}

/// Applies a change's delta to `spec` with the rules of `openspec archive`: renames, then
/// removals, modifications and additions. `None` is a capability the change creates.
pub(super) fn overlay(
    sources: &mut Sources,
    spec: Option<Spec>,
    path: PathBuf,
    source: &str,
) -> Result<Spec, String> {
    let base = sources.add(path);
    let mut warnings = Vec::new();
    let spec = read_delta(source, base)
        .and_then(|delta| apply(spec, delta, base, &mut warnings))
        .map_err(|message| sources.locate(&message))?;
    let warnings: Vec<_> = warnings.iter().map(|text| sources.locate(text)).collect();
    sources.1.extend(warnings);
    Ok(spec)
}

fn check_delta(delta: &Delta) -> Result<(), String> {
    let names = |list: &[Requirement]| -> Vec<(usize, String)> {
        list.iter()
            .map(|requirement| (requirement.at(), requirement.name.clone()))
            .collect()
    };
    let from: Vec<_> = delta
        .renamed
        .iter()
        .map(|r| (r.at, r.from.clone()))
        .collect();
    let to: Vec<_> = delta.renamed.iter().map(|r| (r.at, r.to.clone())).collect();
    let (added, modified) = (names(&delta.added), names(&delta.modified));
    for (list, section) in [
        (&added, "ADDED"),
        (&modified, "MODIFIED"),
        (&delta.removed, "REMOVED"),
        (&from, "RENAMED FROM"),
        (&to, "RENAMED TO"),
    ] {
        for (index, (at, name)) in list.iter().enumerate() {
            if list[..index].iter().any(|(_, first)| first == name) {
                return Err(error(
                    *at,
                    format!("requirement {name:?} appears twice in {section}"),
                ));
            }
        }
    }
    let clash = |a: &[(usize, String)], b: &[(usize, String)], advice: &str| {
        a.iter()
            .find(|(_, name)| b.iter().any(|(_, other)| other == name))
            .map_or(Ok(()), |(at, name)| {
                Err(error(*at, format!("requirement {name:?} {advice}")))
            })
    };
    clash(&modified, &delta.removed, "is both MODIFIED and REMOVED")?;
    clash(&added, &modified, "is both ADDED and MODIFIED")?;
    clash(&added, &delta.removed, "is both ADDED and REMOVED")?;
    if let Some((at, name)) = from.iter().find(|(_, name)| {
        delta
            .removed
            .iter()
            .any(|(_, gone)| fold(gone) == fold(name))
    }) {
        return Err(error(
            *at,
            format!("requirement {name:?} is both RENAMED and REMOVED"),
        ));
    }
    if let Some((at, name)) = modified
        .iter()
        .find(|(_, name)| from.iter().any(|(_, old)| old == name))
    {
        return Err(error(
            *at,
            format!(
                "requirement {name:?} is renamed in this change; MODIFIED must use the new name"
            ),
        ));
    }
    clash(
        &added,
        &to,
        "is both ADDED and the new name of a RENAMED requirement",
    )
}

fn apply(
    spec: Option<Spec>,
    mut delta: Delta,
    base: usize,
    warnings: &mut Vec<String>,
) -> Result<Spec, String> {
    check_delta(&delta)?;
    let created = spec.is_none();
    let mut spec = if let Some(spec) = spec {
        if let Some(tag) = delta.tags.iter().find(|tag| {
            !spec
                .tags
                .iter()
                .any(|kept| kept.text.trim() == tag.text.trim())
        }) {
            return Err(error(
                tag.at,
                "`openspec archive` keeps the Purpose of an existing capability, so this tag would be lost; move it into the text of a requirement in this change",
            ));
        }
        spec
    } else {
        if let Some(at) = delta
            .modified
            .first()
            .map(Requirement::at)
            .or_else(|| delta.renamed.first().map(|rename| rename.at))
        {
            return Err(error(
                at,
                "this capability has no main spec yet, so a change can only use `## ADDED Requirements`",
            ));
        }
        if delta.purpose_dropped
            && let Some(tag) = delta.tags.first()
        {
            return Err(error(
                tag.at,
                "`openspec archive` drops a Purpose that holds an HTML comment, and this tag with it; delete the comment",
            ));
        }
        Spec {
            tags: std::mem::take(&mut delta.tags),
            at: base + 1,
            ..Spec::default()
        }
    };
    merge(&mut spec.requirements, delta, created, warnings)?;
    Ok(spec)
}

/// Applies the operations in the order `openspec archive` does. `created` is a new capability,
/// for which a removal means nothing.
fn merge(
    list: &mut Vec<Requirement>,
    delta: Delta,
    created: bool,
    warnings: &mut Vec<String>,
) -> Result<(), String> {
    for rename in delta.renamed {
        apply_rename(list, rename)?;
    }
    for (at, name) in delta.removed {
        remove(list, at, &name, created, warnings)?;
    }
    for modified in delta.modified {
        modify(list, modified)?;
    }
    for added in delta.added {
        add(list, added)?;
    }
    Ok(())
}

fn remove(
    list: &mut Vec<Requirement>,
    at: usize,
    name: &str,
    created: bool,
    warnings: &mut Vec<String>,
) -> Result<(), String> {
    if let Some(index) = position(list, name) {
        list.remove(index);
        return Ok(());
    }
    if !created && let Some(near) = near_miss(list, name, None) {
        return Err(misspelt(at, name, near));
    }
    let known: Vec<_> = list
        .iter()
        .map(|requirement| format!("{:?}", requirement.name))
        .collect();
    let known = if known.is_empty() {
        "it has none".to_owned()
    } else {
        format!("it has {}", known.join(", "))
    };
    warnings.push(error(
        at,
        format!(
            "REMOVED requirement {name:?} is not in the main spec, so nothing is removed; check its name, {known}"
        ),
    ));
    Ok(())
}

/// Replaces a requirement by its new text, which must keep every scenario.
fn modify(list: &mut [Requirement], modified: Requirement) -> Result<(), String> {
    let Some(index) = position(list, &modified.name) else {
        return Err(near_miss(list, &modified.name, None).map_or_else(
            || {
                error(
                    modified.at(),
                    format!(
                        "MODIFIED requirement {:?} is not in the main spec",
                        modified.name
                    ),
                )
            },
            |near| misspelt(modified.at(), &modified.name, near),
        ));
    };
    let mut incoming = modified.scenario_names();
    let mut missing = String::new();
    for name in list[index].scenario_names() {
        if let Some(at) = incoming.iter().position(|kept| *kept == name) {
            incoming.swap_remove(at);
        } else {
            let _ = write!(
                missing,
                "{}{name:?}",
                if missing.is_empty() { "" } else { ", " }
            );
        }
    }
    if !missing.is_empty() {
        return Err(error(
            modified.at(),
            format!(
                "MODIFIED replaces the whole requirement and would drop these scenarios: {missing}; copy them into the change"
            ),
        ));
    }
    list[index] = modified;
    Ok(())
}

fn add(list: &mut Vec<Requirement>, added: Requirement) -> Result<(), String> {
    if let Some(index) = position(list, &added.name) {
        // The main spec already holds this text, as after an early sync.
        if list[index].raw() == added.raw() {
            return Ok(());
        }
        return Err(error(
            added.at(),
            format!(
                "ADDED requirement {:?} already exists; use MODIFIED",
                added.name
            ),
        ));
    }
    if let Some(near) = near_miss(list, &added.name, None) {
        return Err(misspelt(added.at(), &added.name, near));
    }
    list.push(added);
    Ok(())
}

fn position(list: &[Requirement], name: &str) -> Option<usize> {
    list.iter().position(|requirement| requirement.name == name)
}

fn near_miss<'a>(list: &'a [Requirement], name: &str, except: Option<&str>) -> Option<&'a str> {
    list.iter()
        .map(|requirement| requirement.name.as_str())
        .find(|known| Some(*known) != except && fold(known) == fold(name))
}

fn misspelt(at: usize, name: &str, near: &str) -> String {
    error(
        at,
        format!(
            "requirement {name:?} differs only in case or spacing from {near:?}; use one spelling"
        ),
    )
}

fn apply_rename(list: &mut [Requirement], rename: Rename) -> Result<(), String> {
    let Rename { at, from, to } = rename;
    let Some(index) = position(list, &from) else {
        // The main spec already has the new name, as after an early sync.
        if position(list, &to).is_some() {
            return near_miss(list, &from, Some(&to))
                .map_or(Ok(()), |near| Err(misspelt(at, &from, near)));
        }
        return Err(error(
            at,
            format!("RENAMED requirement {from:?} is not in the main spec"),
        ));
    };
    if position(list, &to).is_some() {
        return Err(error(at, format!("requirement {to:?} already exists")));
    }
    if let Some(near) = near_miss(list, &to, Some(&from)) {
        return Err(misspelt(at, &to, near));
    }
    let requirement = &mut list[index];
    requirement.lines[0].text = format!("### Requirement: {to}");
    requirement.name = to;
    Ok(())
}

struct Bullet {
    at: usize,
    clause: Clause,
    text: String,
    table: Vec<(usize, String)>,
    json: Option<Vec<(usize, String)>>,
}

impl Bullet {
    fn attached(&self) -> bool {
        !self.table.is_empty() || self.json.is_some()
    }
}

struct Scenario {
    at: usize,
    title: String,
    bullets: Vec<Bullet>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Previous {
    /// The bullet's paragraph, which the next line may continue.
    Text,
    Table,
    Other,
}

fn read_scenario(
    header: &Line,
    title: &str,
    body: &[Line],
    stateful: bool,
) -> Result<Scenario, String> {
    let mut reader = BulletReader {
        bullets: Vec::new(),
        previous: Previous::Other,
    };
    for line in body {
        reader.read(line)?;
    }
    let mut scenario = Scenario {
        at: header.at,
        title: title.to_owned(),
        bullets: reader.bullets,
    };
    if stateful {
        check_sequence(&scenario)?;
    } else {
        check_values(&mut scenario)?;
    }
    Ok(scenario)
}

/// The steps of one scenario, read line by line.
struct BulletReader {
    bullets: Vec<Bullet>,
    previous: Previous,
}

impl BulletReader {
    fn read(&mut self, line: &Line) -> Result<(), String> {
        if let Some(fence) = &line.fence {
            self.previous = Previous::Other;
            return read_fence(&mut self.bullets, line, fence);
        }
        if line.hidden {
            return Ok(());
        }
        let at = line.at;
        let text = line.text.trim();
        if text.is_empty() {
            self.previous = Previous::Other;
            return Ok(());
        }
        if line.mixed {
            return Err(error(
                at,
                "move the HTML comment to its own line; text in a scenario is read as values",
            ));
        }
        if text.starts_with('|') {
            self.table_row(at, text)
        } else if let Some(keyword) = step(text) {
            self.step(at, text, &keyword)
        } else {
            self.continuation(at, text)
        }
    }

    fn table_row(&mut self, at: usize, text: &str) -> Result<(), String> {
        let bullet = self
            .bullets
            .last_mut()
            .ok_or_else(|| error(at, "this table has no step above it"))?;
        if bullet.json.is_some() || (!bullet.table.is_empty() && self.previous != Previous::Table) {
            return Err(error(
                at,
                "a step takes one table or one JSON code fence; join them, or add an `- **AND**` step",
            ));
        }
        bullet.table.push((at, text.to_owned()));
        self.previous = Previous::Table;
        Ok(())
    }

    /// A line that opens with a keyword, `keyword`.
    fn step(&mut self, at: usize, text: &str, keyword: &Keyword<'_>) -> Result<(), String> {
        let Keyword {
            name: keyword,
            text: rest,
            bullet: is_bullet,
            ..
        } = *keyword;
        if !is_bullet || text.starts_with(|ch: char| ch.is_ascii_digit()) {
            return Err(error(
                at,
                format!("write this step as a bullet: `- **{keyword}** ...`"),
            ));
        }
        let clause = match keyword {
            "GIVEN" => Clause::Given,
            "WHEN" => Clause::When,
            "THEN" => Clause::Then,
            _ => self
                .bullets
                .last()
                .map(|bullet| bullet.clause)
                .ok_or_else(|| {
                    error(
                        at,
                        format!("{keyword} has no GIVEN, WHEN or THEN before it"),
                    )
                })?,
        };
        self.bullets.push(Bullet {
            at,
            clause,
            text: rest.to_owned(),
            table: Vec::new(),
            json: None,
        });
        self.previous = Previous::Text;
        Ok(())
    }

    /// A line without a keyword, which only the paragraph of the step above may hold.
    fn continuation(&mut self, at: usize, text: &str) -> Result<(), String> {
        if let Some(kind) = looks_like(text) {
            return Err(error(at, kind.advice()));
        }
        let continues = self.previous == Previous::Text && continues_paragraph(text);
        let bullet = self.bullets.last_mut().filter(|_| continues).ok_or_else(|| {
            error(
                at,
                "unexpected text in a scenario; start a step with `- **GIVEN**`, `- **WHEN**`, `- **THEN**` or `- **AND**`, or move the note into the requirement's text",
            )
        })?;
        if !bullet.text.is_empty() {
            bullet.text.push(' ');
        }
        bullet.text.push_str(text);
        Ok(())
    }
}

/// Whether `text` goes on the paragraph above it and opens no other Markdown block.
fn continues_paragraph(text: &str) -> bool {
    !text.starts_with(['#', '>', '<'])
        && strip_list_marker(text).is_none()
        && !super::super::is_thematic_break(text)
        && !text.bytes().all(|byte| matches!(byte, b'=' | b'-'))
}

fn read_fence(bullets: &mut [Bullet], line: &Line, fence: &Fence) -> Result<(), String> {
    let bullet = bullets
        .last_mut()
        .ok_or_else(|| error(line.at, "this code fence has no step above it"))?;
    match fence {
        Fence::Open(info) => {
            if !matches!(info.as_str(), "" | "json") {
                return Err(error(
                    line.at,
                    "a code fence in a scenario holds a step's values; use a `json` fence",
                ));
            }
            if bullet.attached() {
                return Err(error(
                    line.at,
                    "a step takes one table or one JSON code fence; join them, or add an `- **AND**` step",
                ));
            }
            bullet.json = Some(Vec::new());
        }
        Fence::Body => {
            if let Some(body) = &mut bullet.json {
                body.push((line.at, line.text.clone()));
            }
        }
        Fence::Close => {
            if bullet
                .json
                .as_ref()
                .is_none_or(|body| body.iter().all(|(_, text)| text.trim().is_empty()))
            {
                return Err(error(line.at, "this JSON code fence is empty"));
            }
        }
    }
    Ok(())
}

/// Checks what only `OpenSpec` files can get wrong in a sequence of commands. The steps
/// themselves are read as in a feature file.
fn check_sequence(scenario: &Scenario) -> Result<(), String> {
    let mut tables = scenario.bullets.iter().filter(|b| !b.table.is_empty());
    tables.try_for_each(|bullet| check_table(&bullet.table))?;
    for (clause, missing) in [
        (Clause::When, "WHEN step, so it runs no command"),
        (Clause::Then, "THEN step, so it checks nothing"),
    ] {
        if scenario
            .bullets
            .iter()
            .all(|bullet| bullet.clause != clause)
        {
            let title = &scenario.title;
            return Err(error(
                scenario.at,
                format!("scenario {title:?} has no {missing}"),
            ));
        }
    }
    Ok(())
}

fn check_values(scenario: &mut Scenario) -> Result<(), String> {
    for bullet in &mut scenario.bullets {
        check_bullet(bullet)?;
    }
    let has = |clause| {
        scenario
            .bullets
            .iter()
            .any(|bullet| bullet.clause == clause)
    };
    if !has(Clause::Then) {
        return Err(error(
            scenario.at,
            format!(
                "scenario {:?} has no THEN step, so it checks nothing",
                scenario.title
            ),
        ));
    }
    if !has(Clause::Given) {
        return Err(error(
            scenario.at,
            format!(
                "scenario {:?} has no input values; add a `- **GIVEN** key is value` bullet, {ATTACH}",
                scenario.title
            ),
        ));
    }
    Ok(())
}

const ATTACH: &str =
    "or put the values in a `| field | value |` table or a JSON code fence under the bullet";

/// Checks that a step holds the values its keyword promises.
fn check_bullet(bullet: &mut Bullet) -> Result<(), String> {
    if bullet.attached() {
        return check_attached(bullet);
    }
    if bullet.clause == Clause::When {
        return check_action(bullet);
    }
    let name = match bullet.clause {
        Clause::Given => "GIVEN",
        Clause::When => "WHEN",
        Clause::Then => "THEN",
    };
    if split_bindings(&bullet.text)
        .into_iter()
        .any(|part| binding(part).is_none())
    {
        return Err(error(
            bullet.at,
            format!(
                "{name} has no typed value in {:?}; write `key is value` with a camelCase key, as in `- **{name}** retryCount is 3 and active is true`, {ATTACH}",
                bullet.text
            ),
        ));
    }
    Ok(())
}

/// A step with a table or JSON under it, which alone holds its values.
fn check_attached(bullet: &mut Bullet) -> Result<(), String> {
    if let Some(lost) = dropped_value(&bullet.text, true) {
        return Err(error(
            bullet.at,
            format!(
                "`{lost}` reads as a value, but this step takes its values from the table or JSON under it; move it there, or reword the text"
            ),
        ));
    }
    if bullet.json.is_none() {
        check_table(&bullet.table)?;
    }
    // Input that arrives with the action is still input.
    if bullet.clause == Clause::When {
        bullet.clause = Clause::Given;
    }
    Ok(())
}

/// A `WHEN` step, whose text is not checked and so must hold no value.
fn check_action(bullet: &Bullet) -> Result<(), String> {
    if bullet.text.is_empty() {
        return Err(error(bullet.at, "WHEN has no text"));
    }
    if let Some(lost) = dropped_value(&bullet.text, false) {
        return Err(error(
            bullet.at,
            format!(
                "`{lost}` reads as a value, but WHEN text is not checked; move it to a `- **GIVEN**` bullet, {ATTACH}. If it is not a value, reword it, as in `the {lost}`"
            ),
        ));
    }
    Ok(())
}

fn check_table(rows: &[(usize, String)]) -> Result<(), String> {
    let is_header =
        |text: &str| parse_row((1, text)).is_ok_and(|(_, cells)| is_table_header(&cells));
    let at = rows.first().map_or(1, |(at, _)| *at);
    if !rows.first().is_some_and(|(_, text)| is_header(text)) {
        return Err(error(
            at,
            "a table in a scenario starts with `| field | value |` and `| --- | --- |`, and each row below them is one field; write a list as JSON, as in `{\"items\": [{\"sku\": \"a1\", \"count\": 3}]}`",
        ));
    }
    let ruled = rows.get(1).is_some_and(|(_, text)| {
        parse_row((1, text)).is_ok_and(|(_, cells)| is_gfm_delimiter_row(&cells, 2))
    });
    if !ruled || rows.len() < 3 {
        return Err(error(
            at,
            "this table needs a `| --- | --- |` row and at least one value",
        ));
    }
    Ok(())
}

/// The scenarios of `requirement`, with any tag lines from its text added to `tags`.
fn read_requirement(
    requirement: &Requirement,
    tags: &mut Vec<Line>,
    stateful: bool,
) -> Result<Vec<Scenario>, String> {
    let lines = &requirement.lines[1..];
    let mut headers = Vec::new();
    for (index, line) in lines.iter().enumerate() {
        let Some((level, text)) = heading(line.live()) else {
            if headers.is_empty() {
                tag_or_prose(line, tags)?;
            }
            continue;
        };
        if line.mixed {
            return Err(error(line.at, "move the HTML comment out of this heading"));
        }
        match labelled(text, "Scenario") {
            Some(title) if level == 4 && !title.is_empty() => {
                check_struck(line.at, title)?;
                headers.push((index, title));
            }
            Some(_) if level == 4 => {
                return Err(error(line.at, "`#### Scenario:` needs a name"));
            }
            _ if level == 4 => {
                return Err(error(
                    line.at,
                    format!(
                        "OpenSpec counts this heading as a scenario; write `#### Scenario: {text}`"
                    ),
                ));
            }
            _ => {
                let advice = looks_like(line.live()).map_or(
                    "unexpected heading inside a requirement; write `### Requirement: <name>` or `#### Scenario: <name>`, or move the note above `## Requirements`",
                    Lookalike::advice,
                );
                return Err(error(line.at, advice));
            }
        }
    }
    if headers.is_empty() {
        return Err(error(
            requirement.at(),
            format!(
                "requirement {:?} has no scenario; add `#### Scenario: <name>` with GIVEN, WHEN and THEN bullets",
                requirement.name
            ),
        ));
    }
    headers
        .iter()
        .enumerate()
        .map(|(nth, &(start, title))| {
            let end = headers.get(nth + 1).map_or(lines.len(), |&(next, _)| next);
            read_scenario(&lines[start], title, &lines[start + 1..end], stateful)
        })
        .collect()
}

/// Turns a parsed capability into the feature its Lean module and parity tests come from: each
/// requirement is a rule and each scenario a scenario.
pub(super) fn to_feature(
    sources: &Sources,
    id: &str,
    slug: &str,
    spec: &Spec,
) -> Result<FeatureSpec, String> {
    let mut feature = build(id, slug, spec).map_err(|message| sources.locate(&message))?;
    feature.lines.files.clone_from(&sources.0);
    Ok(feature)
}

fn build(id: &str, slug: &str, spec: &Spec) -> Result<FeatureSpec, String> {
    let mut tags = spec.tags.clone();
    let is_stateful = |tag: &Line| tag.text.contains("@stateful");
    let stateful = tags.iter().any(is_stateful);
    let purpose = tags.len();
    let mut rules = Vec::new();
    for requirement in &spec.requirements {
        let scenarios = read_requirement(requirement, &mut tags, stateful)?;
        rules.push((requirement, scenarios));
    }
    if let Some(tag) = tags[purpose..].iter().find(|tag| is_stateful(tag)) {
        return Err(error(
            tag.at,
            "`@stateful` changes how every requirement is read, so write it in the Purpose",
        ));
    }
    let mut feature = Feature {
        slug: Some(slug),
        title: Some((spec.at, id)),
        ..Feature::default()
    };
    for tag in &tags {
        parse_markdown_tags(&mut feature, (tag.at, tag.text.trim()))?;
    }
    for (requirement, scenarios) in &rules {
        feature
            .rules
            .push(title(requirement.at(), &requirement.name)?.to_owned());
        feature.rule_lines.push(requirement.at());
        for scenario in scenarios {
            let steps = scenario
                .bullets
                .iter()
                .map(to_step)
                .collect::<Result<_, String>>()?;
            let case = Case {
                title: &scenario.title,
                line: scenario.at,
                outline: false,
                steps,
                examples: Vec::new(),
                examples_closed: None,
            };
            finish_block(&mut feature, Block::Scenario(case), Dialect::Markdown)?;
        }
    }
    finish_feature(feature, None, "the capability has no name")
}

fn to_step(bullet: &Bullet) -> Result<Step<'_>, String> {
    let attachment = if let Some(body) = &bullet.json {
        Attachment::Json(body.iter().map(|(at, text)| (*at, text.as_str())).collect())
    } else if bullet.table.is_empty() {
        Attachment::None
    } else {
        Attachment::Table(
            bullet
                .table
                .iter()
                .map(|(at, text)| parse_row((*at, text)))
                .collect::<Result<_, _>>()?,
        )
    };
    Ok(Step {
        clause: bullet.clause,
        text: (bullet.at, &bullet.text),
        attachment,
    })
}

#[cfg(test)]
mod tests {
    use super::{Sources, overlay, parse_main, to_feature};
    use crate::gherkin::{FeatureSpec, SourceLines};

    const SPEC: &str = "\
# Shipping

## Purpose

Price orders by weight.

## Requirements

### Requirement: Light orders cost less

The system SHALL charge less for light orders.
WHEN an order is light the system SHALL say so.

#### Scenario: Light

- **GIVEN** weightGrams is 500
- **AND** express is false
- **WHEN** a quote is requested
- **THEN** cents is 900
";

    fn compile(source: &str) -> Result<FeatureSpec, String> {
        let mut sources = Sources::default();
        let spec = parse_main(&mut sources, "spec.md".into(), source)?;
        to_feature(&sources, "shipping", "shipping", &spec)
    }

    fn shown(source: &str) -> String {
        describe(compile(source).expect("valid spec"))
    }

    /// Everything compile reads from a feature. A line number only serves error messages.
    fn describe(mut feature: FeatureSpec) -> String {
        for scenario in &mut feature.scenarios {
            scenario.line = 0;
        }
        feature.lines = SourceLines::default();
        format!("{feature:?}")
    }

    #[track_caller]
    fn refused(source: &str, line: usize, message: &str) {
        let err = compile(source).expect_err(source);
        assert!(
            err.starts_with(&format!("spec.md: line {line}: ")) && err.contains(message),
            "{err}"
        );
    }

    /// `SPEC` with `from` replaced, which must be there.
    fn edited(from: &str, to: &str) -> String {
        assert!(SPEC.contains(from), "{from}");
        SPEC.replacen(from, to, 1)
    }

    #[test]
    fn requirements_become_rules_and_scenarios_examples() {
        let feature = compile(SPEC).expect("valid spec");
        assert_eq!(feature.rules, ["Light orders cost less"]);
        assert_eq!(feature.scenarios.len(), 1);
        assert_eq!((&*feature.slug, &*feature.module), ("shipping", "Shipping"));
    }

    #[test]
    fn harmless_variants_parse_alike() {
        let expected = shown(SPEC);
        for variant in [
            SPEC.replace('\n', "\r\n"),
            SPEC.replace('\n', "\r"),
            format!("\u{feff}{SPEC}"),
            edited("## Requirements", "## REQUIREMENTS ##"),
            edited("## Purpose", "##   purpose"),
            edited("### Requirement: Light", "### requirement:   Light"),
            edited("#### Scenario: Light", "#### SCENARIO: Light ####"),
            edited("- **WHEN** a quote", "* __when:__ a quote"),
            edited("- **THEN** cents is 900", "+ THEN cents = 900"),
            edited("- **AND** express is false\n", ""),
            edited(
                "#### Scenario",
                "<!-- a note\nover two lines -->\n\n#### Scenario",
            ),
            edited(
                "Price orders by weight.",
                "```markdown\n## Requirements\n### Requirement: Hidden\n#### Scenario: Hidden\n```",
            ),
        ]
        .iter()
        .map(|variant| {
            // The one variant without `express` differs only by that field.
            if variant.contains("express") {
                variant.clone()
            } else {
                variant.replace(
                    "weightGrams is 500",
                    "weightGrams is 500 and express is false",
                )
            }
        }) {
            assert_eq!(shown(&variant), expected, "{variant}");
        }
    }

    #[test]
    fn tables_json_and_enums_carry_typed_values() {
        let expected = shown(&edited("- **GIVEN**", "- **GIVEN**"));
        for (from, to) in [
            (
                "- **GIVEN** weightGrams is 500\n- **AND** express is false\n- **WHEN** a quote is requested\n",
                "- **WHEN** a quote is requested for:\n\n  | field | value |\n  | --- | --- |\n  | weightGrams | 500 |\n  | express | false |\n",
            ),
            (
                "- **GIVEN** weightGrams is 500\n- **AND** express is false\n",
                "- **GIVEN** an order\n  ```json\n  {\"weightGrams\": 500, \"express\": false}\n  ```\n",
            ),
        ] {
            assert_eq!(shown(&edited(from, to)), expected);
        }
        let tagged = edited("- **AND** express is false", "- **AND** zone is home").replace(
            "Price orders",
            "`@enum(zone: home, abroad)`\n\nPrice orders",
        );
        assert!(shown(&tagged).contains("abroad"));
        let in_requirement = edited("- **AND** express is false", "- **AND** zone is home")
            .replace(
                "WHEN an order",
                "\n`@enum(zone: home, abroad)`\n\nWHEN an order",
            );
        assert!(shown(&in_requirement).contains("abroad"));
    }

    #[test]
    fn type_tags_make_values_signed_and_optional() {
        let source = edited("weightGrams is 500", "weightGrams is -500")
            .replace("express is false", "express is null")
            .replace(
                "Price orders",
                "`@int(weightGrams)`\n`@optional(express)`\n\nPrice orders",
            );
        let light = source[source.find("#### Scenario").expect("scenario")..].to_owned();
        let second = light
            .replace("#### Scenario: ", "#### Scenario: Another ")
            .replace("weightGrams is -500", "weightGrams is 1")
            .replace("express is null", "express is true");
        let shown = shown(&format!("{source}\n{second}"));
        assert!(shown.contains("\"weightGrams\": Int"), "{shown}");
        assert!(shown.contains("\"express\": Option(Bool)"), "{shown}");
        refused(
            &edited("weightGrams is 500", "weightGrams is -500"),
            16,
            "declare the field with `@int(weightGrams)`",
        );
        for tag in ["@int(weightGrams)", "@optional(express)"] {
            refused(
                &edited(
                    "Price orders by",
                    &format!("Use `{tag}` to price orders by"),
                ),
                5,
                "on its own line",
            );
        }
    }

    #[test]
    fn a_range_is_read_in_the_purpose_and_in_a_requirement() {
        let purpose = |tag: &str| edited("Price orders", &format!("{tag}\n\nPrice orders"));
        let requirement = |tag: &str| edited("WHEN an order", &format!("\n{tag}\n\nWHEN an order"));
        let whole = shown(&purpose("`@range(weightGrams, 0..30000)`"));
        assert!(whole.contains("30000"), "{whole}");
        assert_eq!(
            whole,
            shown(&requirement("`@range(weightGrams, 0..30000)`"))
        );
        assert_eq!(whole, shown(&purpose("@range(weightGrams, 0..30000)")));
        for (source, line, message) in [
            (
                purpose("- `@range(weightGrams, 0..30000)`"),
                5,
                "on its own line",
            ),
            (purpose("`@range(weightGrams, 0..499)`"), 18, "500"),
            (purpose("`@range(weightGrams, 9..1)`"), 5, "9..1"),
            (
                edited(
                    "Price orders by",
                    "Use `@range(weightGrams, 0..9)` to price orders by",
                ),
                5,
                "on its own line",
            ),
        ] {
            refused(&source, line, message);
        }
    }

    #[test]
    fn incomplete_requirements_and_scenarios_are_refused() {
        let scenario = &SPEC[SPEC.find("#### Scenario").expect("scenario")..];
        refused(&SPEC.replace(scenario, ""), 9, "has no scenario");
        refused(&edited("- **THEN** cents is 900\n", ""), 14, "has no THEN");
        refused(
            &edited(
                "- **GIVEN** weightGrams is 500\n- **AND** express is false\n",
                "",
            ),
            14,
            "has no input values",
        );
        refused(
            &edited("cents is 900", "the price is shown"),
            19,
            "THEN has no typed value",
        );
        refused(
            &edited("weightGrams is 500", "a light order"),
            16,
            "GIVEN has no typed value",
        );
        refused(
            &edited("a quote is requested", "express is true"),
            18,
            "WHEN text is not checked",
        );
        refused(
            &edited("a quote is requested", "the weight is 7 kg"),
            18,
            "WHEN text is not checked",
        );
        refused(
            &edited("## Purpose", "## Overview"),
            1,
            "missing `## Purpose`",
        );
        refused(
            &edited("## Requirements", "## Rules"),
            9,
            "reads as a requirement",
        );
        refused(
            &edited("cents is 900", "cents is 900 and the customer is told"),
            19,
            "THEN has no typed value",
        );
    }

    #[test]
    fn requirement_lookalikes_are_refused() {
        for header in [
            "## Requirement: Extra",
            "#### Requirement: Extra",
            "###Requirement: Extra",
            " ### Requirement: Extra",
            "### Requirement Extra",
            "### Requirements: Extra",
            "### **Requirement:** Extra",
            "- ### Requirement: Extra",
            "\\### Requirement: Extra",
            "&#35;## Requirement: Extra",
            "> ### Requirement: Extra",
            "**Requirement: Extra**",
            "<h3>Requirement: Extra</h3>",
            "### \u{200b}Requirement: Extra",
            "Requirement: Extra\n---",
            "<!-- ### Requirement: Extra -->",
            "### Requirement: Extra <!-- draft -->",
            "### Extra",
        ] {
            let source = format!("{SPEC}\n{header}\n");
            assert!(compile(&source).is_err(), "{header}");
        }
    }

    #[test]
    fn scenario_lookalikes_are_refused() {
        for header in [
            "### Scenario: Extra",
            "##### Scenario: Extra",
            "####Scenario: Extra",
            "  #### Scenario: Extra",
            "#### Extra",
            "#### Scenario Outline: Extra",
            "**Scenario: Extra**",
            "Scenario: Extra",
            "<!--\n#### Scenario: Extra\n-->",
        ] {
            let source = format!("{SPEC}\n{header}\n\n- **GIVEN** weightGrams is 1\n");
            assert!(compile(&source).is_err(), "{header}");
        }
    }

    #[test]
    fn stray_scenario_text_is_refused() {
        for extra in [
            "cents is 900 too",
            "- cents is 900",
            "- **OTHERWISE** cents is 1",
            "**THEN** cents is 1",
            "1. **THEN** cents is 1",
            "| cents | 900 |",
            "```json\n```",
            "```json\n{\"cents\": 900}\n```\n```json\n{\"cents\": 900}\n```",
            "```python\ncents = 900\n```",
            "- **THEN** cents is 900 <!-- or 800 -->",
            "<!-- - **THEN** cents is 1 -->",
        ] {
            assert!(compile(&format!("{SPEC}\n{extra}\n")).is_err(), "{extra}");
        }
        let nested = edited(
            "- **THEN** cents is 900",
            "- **THEN** cents is 900\n  - nested",
        );
        refused(&nested, 20, "unexpected text in a scenario");
        refused(
            &edited("Price orders", "- **THEN** cents is 1\n\nPrice orders"),
            5,
            "outside every scenario",
        );
    }

    #[test]
    fn hidden_structure_is_refused() {
        refused(&format!("{SPEC}\n```\ntext\n"), 21, "never closed");
        refused(&format!("{SPEC}\n<!-- text\n"), 21, "never closed");
        refused(
            &format!("{SPEC}\n<!--\n```\n-->\n```\n"),
            22,
            "inside the HTML comment",
        );
        refused(
            &format!("{SPEC}\n  ```json\n### Requirement: Swallowed\n  ```\n"),
            22,
            "inside an indented code fence",
        );
        for swallowed in [
            "`@range(weightGrams, 0..499)`",
            "  `@range(weightGrams, 0..499)`",
            "`@int(weightGrams)`",
            "`@enum(zone: a, b)`",
            "`@stateful`",
            "- **GIVEN** weightGrams is 1",
        ] {
            let source = edited(
                "Price orders by weight.",
                &format!("    ```\n    prose\n{swallowed}\n    ```"),
            );
            refused(&source, 7, "inside an indented code fence");
        }
        refused(
            &edited(
                "Price orders by weight.",
                "```\ncode\n    ```\n### Requirement: Hidden\n```",
            ),
            7,
            "closing code fence",
        );
        refused(
            &format!("{SPEC}\n## Requirements\n"),
            21,
            "second `## Requirements`",
        );
        refused(
            &format!("{SPEC}\n### Requirement: light  orders cost less\n"),
            21,
            "repeats the one on line 9",
        );
        refused(
            &format!("{SPEC}\n## ADDED Requirements\n"),
            21,
            "delta heading",
        );
        refused(
            &edited(
                "Price orders by",
                "Use `@enum(zone: a, b)` to price orders by",
            ),
            5,
            "on its own line",
        );
    }

    fn fixture(case: &str, file: &str) -> Option<String> {
        std::fs::read_to_string(
            std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("tests/fixtures/openspec")
                .join(case)
                .join(file),
        )
        .ok()
    }

    /// Each fixture directory holds a main spec, a delta, and the main spec that the `OpenSpec`
    /// 2.4.2 CLI wrote for `openspec archive`. A `bad-` case is one the CLI refused.
    #[test]
    fn overlays_match_what_openspec_archive_writes() {
        let cases =
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/openspec");
        let mut seen = 0;
        for entry in std::fs::read_dir(cases).expect("fixtures") {
            let case = entry
                .expect("fixture")
                .file_name()
                .into_string()
                .expect("name");
            let mut sources = Sources::default();
            let main = fixture(&case, "main.md")
                .map(|source| parse_main(&mut sources, "main.md".into(), &source).expect("main"));
            let delta = fixture(&case, "delta.md").expect("delta");
            let result = overlay(&mut sources, main, "delta.md".into(), &delta);
            seen += 1;
            let Some(archived) = fixture(&case, "archived.md") else {
                assert!(case.starts_with("bad-"), "{case}");
                let err = result.expect_err(&case);
                assert!(err.starts_with("delta.md: line "), "{case}: {err}");
                continue;
            };
            let spec = result.unwrap_or_else(|err| panic!("{case}: {err}"));
            assert_eq!(
                spec.text().verified,
                parse_main(&mut sources, "archived.md".into(), &archived)
                    .expect("archived")
                    .text()
                    .verified,
                "{case}"
            );
            let overlaid = to_feature(&sources, "shipping", "shipping", &spec);
            assert_eq!(
                describe(overlaid.unwrap_or_else(|err| panic!("{case}: {err}"))),
                shown(&archived),
                "{case}"
            );
        }
        assert_eq!(seen, 25);
    }

    #[test]
    fn delta_tags_that_archive_would_lose_are_refused() {
        let delta = "## Purpose\n\n`@enum(zone: a, b)`\n\n## REMOVED Requirements\n\n### Requirement: Light orders cost less\n";
        let mut sources = Sources::default();
        let main = parse_main(&mut sources, "spec.md".into(), SPEC).expect("main");
        let err = overlay(&mut sources, Some(main), "delta.md".into(), delta).unwrap_err();
        assert!(
            err.starts_with("delta.md: line 3: ") && err.contains("would be lost"),
            "{err}"
        );
    }
}
