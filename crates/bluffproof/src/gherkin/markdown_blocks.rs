use std::borrow::Cow;

use super::markdown::{self, FenceOrigin, MdItem};
use super::parse::{
    check_unused_rule_background, finish_block, finish_feature, parse_block_line, start_block,
    step_keyword, tag,
};
use super::types::{
    Attachment, Block, Dialect, Feature, FeatureSpec, Line, Row, Step, TableBoundary,
    UNSUPPORTED_TAG, error, heading_title,
};

pub(in crate::gherkin) const SECTION_KEYWORDS: [&str; 8] = [
    "Feature",
    "Rule",
    "Background",
    "Scenario",
    "Scenario Outline",
    "Scenario Template",
    "Examples",
    "Scenarios",
];
pub(in crate::gherkin) const STEP_KEYWORDS: [&str; 5] = ["Given", "When", "Then", "And", "But"];

pub(in crate::gherkin) const MARKDOWN_SYNTAX: &str =
    "in .feature.md, prefix headings with '#' and steps with '-' or '*'";
pub(in crate::gherkin) const EXPECTED_MARKDOWN_CLAUSE: &str =
    "expected a step, attachment, or section heading";
pub(in crate::gherkin) const UNICODE_SPACE_HEADING: &str =
    "a Gherkin section heading must use ASCII spaces around its keyword";
pub(in crate::gherkin) const INVISIBLE_KEYWORD: &str =
    "a Gherkin keyword must not contain invisible characters";
pub(in crate::gherkin) const HIDDEN_SECTION_HEADING: &str = "a Gherkin section heading must be a top-level Markdown heading with ASCII spaces, not inside a paragraph, list item, or blockquote";

#[derive(Clone, Copy)]
struct MdFence<'a> {
    line: usize,
    info: &'a str,
    origin: FenceOrigin,
    body: &'a [(usize, String)],
}

#[derive(Clone, Copy)]
struct MdLine<'a> {
    line: usize,
    top_block: bool,
    bullet: Option<&'a str>,
    text: &'a str,
}

pub(in crate::gherkin) fn close_tables_on_blank_line(
    block: &mut Block<'_>,
    attachment_closed: &mut Option<TableBoundary>,
) {
    let steps = match block {
        Block::Description => return,
        Block::Background(_, steps) => steps.as_slice(),
        Block::Scenario(case) => {
            if case.examples.last().is_some_and(|rows| rows.len() >= 2)
                && case.examples_closed.is_none()
            {
                case.examples_closed = Some(TableBoundary::BlankLine);
            }
            if !case.examples.is_empty() {
                return;
            }
            case.steps.as_slice()
        }
    };
    if steps
        .last()
        .is_some_and(|step| matches!(&step.attachment, Attachment::Table(rows) if !rows.is_empty()))
        && attachment_closed.is_none()
    {
        *attachment_closed = Some(TableBoundary::BlankLine);
    }
}

pub(in crate::gherkin) fn parse_markdown_items(
    slug_hint: Option<&str>,
    items: &[MdItem],
    scanner_err: Option<String>,
) -> Result<FeatureSpec, String> {
    let mut feature = Feature::default();
    let mut block = Block::Description;
    let mut attachment_closed = None;
    for item in items {
        process_markdown_item(&mut feature, &mut block, &mut attachment_closed, item)?;
    }
    if let Some(err) = scanner_err {
        return Err(err);
    }
    finish_block(&mut feature, block, Dialect::Markdown)?;
    check_unused_rule_background(&feature)?;
    finish_feature(feature, slug_hint, "expected # Feature:")
}

fn process_markdown_item<'a>(
    feature: &mut Feature<'a>,
    block: &mut Block<'a>,
    attachment_closed: &mut Option<TableBoundary>,
    item: &'a MdItem,
) -> Result<(), String> {
    match item {
        MdItem::Blank => close_tables_on_blank_line(block, attachment_closed),
        MdItem::Indented { line, text } => {
            parse_markdown_indented(feature, block, (*line, text))?;
        }
        MdItem::Fence {
            line,
            info,
            body,
            origin,
        } => {
            parse_markdown_fence(
                feature,
                block,
                *attachment_closed,
                MdFence {
                    line: *line,
                    info: info.as_str(),
                    origin: *origin,
                    body,
                },
            )?;
        }
        MdItem::Line {
            line,
            top_block,
            bullet,
            text,
        } => {
            let md_line = MdLine {
                line: *line,
                top_block: *top_block,
                bullet: bullet.as_deref(),
                text: text.as_str(),
            };
            if let Some(clause) = parse_markdown_line(feature, block, attachment_closed, md_line)? {
                parse_markdown_clause(feature, block, attachment_closed, (*line, clause))?;
            }
        }
    }
    Ok(())
}

/// A heading, step or table row that the Markdown around it was taken off.
fn parse_markdown_clause<'a>(
    feature: &mut Feature<'a>,
    block: &mut Block<'a>,
    attachment_closed: &mut Option<TableBoundary>,
    (line, clause): Line<'a>,
) -> Result<(), String> {
    if feature.title.is_none() {
        let Some(name) = clause.strip_prefix("Feature:") else {
            return Err(error(line, "expected # Feature:"));
        };
        feature.title = Some((line, heading_title(line, name, Dialect::Markdown)?));
    } else if let Some(next) = start_block(feature, block, (line, clause), Dialect::Markdown)? {
        *block = next;
        *attachment_closed = None;
    } else {
        parse_block_line(
            block,
            (line, clause),
            attachment_closed,
            &mut std::iter::empty(),
        )?;
    }
    Ok(())
}

fn parse_markdown_indented(
    feature: &Feature<'_>,
    block: &Block<'_>,
    (line, text): Line<'_>,
) -> Result<(), String> {
    if feature.title.is_some() && matches!(block, Block::Description) {
        return Ok(());
    }
    if section_heading(text) || step_keyword(text).is_some_and(|(keyword, _)| keyword != "*") {
        return Err(error(line, MARKDOWN_SYNTAX));
    }
    if feature.title.is_none() {
        return Err(error(line, "expected # Feature:"));
    }
    match block {
        Block::Scenario(case) if !case.examples.is_empty() => {
            Err(error(line, "expected a pipe-delimited table row"))
        }
        _ => Err(error(line, EXPECTED_MARKDOWN_CLAUSE)),
    }
}

fn parse_markdown_fence<'a>(
    feature: &Feature<'a>,
    block: &mut Block<'a>,
    attachment_closed: Option<TableBoundary>,
    fence: MdFence<'a>,
) -> Result<(), String> {
    let Some(steps) = fence_steps_mut(feature, block, attachment_closed, fence)? else {
        return Ok(());
    };
    attach_json_fence(steps, fence)
}

fn fence_steps_mut<'a, 'b>(
    feature: &Feature<'a>,
    block: &'b mut Block<'a>,
    attachment_closed: Option<TableBoundary>,
    fence: MdFence<'a>,
) -> Result<Option<&'b mut Vec<Step<'a>>>, String> {
    if !check_fence_position(feature, block, attachment_closed, fence)? {
        return Ok(None);
    }
    match block {
        Block::Description => Ok(None),
        Block::Background(_, steps) => Ok(Some(steps)),
        Block::Scenario(case) => Ok(Some(&mut case.steps)),
    }
}

fn check_fence_position(
    feature: &Feature<'_>,
    block: &Block<'_>,
    attachment_closed: Option<TableBoundary>,
    fence: MdFence<'_>,
) -> Result<bool, String> {
    let line = fence.line;
    if feature.title.is_none() {
        return Err(error(line, "expected # Feature:"));
    }
    if matches!(block, Block::Description) {
        return Ok(false);
    }
    if fence.origin == FenceOrigin::Standalone
        && attachment_closed == Some(TableBoundary::ThematicBreak)
    {
        return Err(error(line, "unexpected attachment after thematic break"));
    }
    if matches!(block, Block::Scenario(case) if !case.examples.is_empty()) {
        return Err(error(line, "expected a pipe-delimited table row"));
    }
    match fence.origin {
        FenceOrigin::Standalone => Ok(true),
        FenceOrigin::Bullet => Err(error(
            line,
            "expected Given, When, Then, And, or But after list marker",
        )),
        FenceOrigin::ListItem => Err(error(line, EXPECTED_MARKDOWN_CLAUSE)),
    }
}

fn attach_json_fence<'a>(steps: &mut [Step<'a>], fence: MdFence<'a>) -> Result<(), String> {
    let MdFence {
        line, info, body, ..
    } = fence;
    let step = steps
        .last_mut()
        .ok_or_else(|| error(line, "code fence has no step"))?;
    if !matches!(info, "" | "json") {
        return Err(error(line, "expected a json code fence"));
    }
    if !matches!(step.attachment, Attachment::None) {
        return Err(error(line, "step already has an attachment"));
    }
    if body.iter().all(|(_, text)| text.is_empty()) {
        return Err(error(line, "empty JSON code fence"));
    }
    let lines = body.iter().map(|(n, s)| (*n, s.as_str())).collect();
    step.attachment = Attachment::Json(lines);
    Ok(())
}

/// Whether the line is a thematic break, not the separator a table is waiting for.
fn ends_at_thematic_break(block: &Block<'_>, top_block: bool, text: &str) -> bool {
    top_block && is_thematic_break(text) && !awaits_table_separator(block)
}

/// Tags belong above the Feature heading.
fn read_markdown_tag_line<'a>(
    feature: &mut Feature<'a>,
    (line, text): Line<'a>,
) -> Result<(), String> {
    if feature.title.is_some() {
        return Err(error(line, "tags must appear before the Feature heading"));
    }
    parse_markdown_tags(feature, (line, text))
}

fn parse_markdown_line<'a>(
    feature: &mut Feature<'a>,
    block: &mut Block<'a>,
    attachment_closed: &mut Option<TableBoundary>,
    line_item: MdLine<'a>,
) -> Result<Option<&'a str>, String> {
    if matches!(block, Block::Description) && feature.title.is_some() {
        return markdown_description_line(block, line_item);
    }
    let MdLine {
        line,
        top_block,
        bullet,
        text,
    } = line_item;
    if top_block && is_markdown_tag_position(feature, text) {
        read_markdown_tag_line(feature, (line, text))?;
        return Ok(None);
    }
    if top_block && let Some(heading) = atx_heading(text) {
        return markdown_heading_clause(block, feature.title.is_some(), (line, heading));
    }
    check_markdown_body_line(feature.title.is_some(), (line, text))?;
    if ends_at_thematic_break(block, top_block, text) {
        close_at_thematic_break(block, attachment_closed);
        return Ok(None);
    }
    if let Some(item) = bullet {
        *attachment_closed = None;
        return markdown_list_clause(block, (line, item));
    }
    markdown_plain_line(block, (line, text))
}

/// Whether `text` reads as a tag line, which after the heading takes a stricter reading.
fn is_markdown_tag_position(feature: &Feature<'_>, text: &str) -> bool {
    if feature.title.is_some() {
        is_misplaced_markdown_tag(text)
    } else {
        markdown_tag_line(text)
    }
}

/// A line of a block that is no heading and no list item: a table row, or a mistake.
fn markdown_plain_line<'a>(
    block: &Block<'a>,
    (line, text): Line<'a>,
) -> Result<Option<&'a str>, String> {
    if text.starts_with('|') {
        return Ok(Some(text));
    }
    match block {
        Block::Scenario(case) if !case.examples.is_empty() => {
            Err(error(line, "expected a pipe-delimited table row"))
        }
        _ => Err(error(line, EXPECTED_MARKDOWN_CLAUSE)),
    }
}

/// A line under the feature heading and before the first block, where prose is allowed.
fn markdown_description_line<'a>(
    block: &Block<'a>,
    MdLine {
        line,
        top_block,
        bullet,
        text,
    }: MdLine<'a>,
) -> Result<Option<&'a str>, String> {
    if top_block && is_misplaced_markdown_tag(text) {
        return Err(error(line, "tags must appear before the Feature heading"));
    }
    if top_block && is_tag_list(text) {
        return Err(error(line, UNSUPPORTED_TAG));
    }
    if top_block && let Some(heading) = atx_heading(text) {
        return markdown_heading_clause(block, true, (line, heading));
    }
    check_description_syntax((line, text))?;
    if let Some(item) = bullet {
        return markdown_list_clause(block, (line, item));
    }
    Ok(None)
}

fn check_description_syntax((line, text): Line<'_>) -> Result<(), String> {
    if hidden_section_heading(text) {
        return Err(error(line, HIDDEN_SECTION_HEADING));
    }
    let emphasized = text.trim_start_matches(['*', '_']);
    if bare_gherkin_line(text) || (emphasized != text && section_heading(emphasized)) {
        return Err(error(line, MARKDOWN_SYNTAX));
    }
    Ok(())
}

/// Refuses the text that is neither a tag nor a heading and may never stand in a feature.
fn check_markdown_body_line(has_feature: bool, (line, text): Line<'_>) -> Result<(), String> {
    if bare_gherkin_line(text) {
        return Err(error(line, MARKDOWN_SYNTAX));
    }
    if !has_feature {
        return Err(error(line, "expected # Feature:"));
    }
    if hidden_section_heading(text) {
        return Err(error(line, HIDDEN_SECTION_HEADING));
    }
    if markdown::has_backtick_info(text) {
        return Err(error(
            line,
            "backticks are not allowed in a backtick fence info string",
        ));
    }
    Ok(())
}

/// Whether the last `Examples:` table is still short of its second row, so that `---` is read as
/// part of it.
fn awaits_table_separator(block: &Block<'_>) -> bool {
    matches!(block, Block::Scenario(case) if case.examples.last().is_some_and(|rows| rows.len() < 2))
}

fn close_at_thematic_break(block: &mut Block<'_>, attachment_closed: &mut Option<TableBoundary>) {
    *attachment_closed = Some(TableBoundary::ThematicBreak);
    if let Block::Scenario(case) = block
        && !case.examples.is_empty()
    {
        case.examples_closed = Some(TableBoundary::ThematicBreak);
    }
}

pub(in crate::gherkin) fn is_thematic_break(text: &str) -> bool {
    let mut chars = text.bytes().filter(|byte| !matches!(byte, b' ' | b'\t'));
    let Some(marker) = chars.next() else {
        return false;
    };
    matches!(marker, b'-' | b'*' | b'_')
        && chars.clone().all(|byte| byte == marker)
        && chars.count() >= 2
}

fn is_tag_name(name: &str) -> bool {
    matches!(
        name,
        "@slug" | "@enum" | "@int" | "@optional" | "@range" | "@stateful"
    )
}

fn starts_with_tag_call(text: &str) -> bool {
    let name = text.split_once('(').map(|(name, _)| name.trim_end());
    name.is_some_and(is_tag_name) || is_tag_name(text.trim())
}

pub(in crate::gherkin) fn is_named_tag_prefix(text: &str) -> bool {
    let name = text.split(['(', '`']).next().unwrap_or(text).trim_end();
    is_tag_name(name)
}

pub(in crate::gherkin) fn markdown_tag_line(text: &str) -> bool {
    if let Some(span) = text.strip_prefix('`') {
        return span.trim_start().starts_with('@');
    }
    is_named_tag_prefix(text)
}

fn is_misplaced_markdown_tag(text: &str) -> bool {
    if let Some(span) = text.strip_prefix('`') {
        let Some((body, rest)) = span.split_once('`') else {
            return false;
        };
        let body = body.trim();
        return starts_with_tag_call(body) && (body.contains('(') || rest.trim().is_empty());
    }
    starts_with_tag_call(text)
}

pub(in crate::gherkin) fn parse_markdown_tags<'a>(
    feature: &mut Feature<'a>,
    (line, mut text): Line<'a>,
) -> Result<(), String> {
    if !text.starts_with('`') {
        return tag(feature, (line, text));
    }
    while !text.is_empty() {
        let (body, rest) = text
            .strip_prefix('`')
            .and_then(|text| text.split_once('`'))
            .ok_or_else(|| error(line, "expected a backtick-wrapped tag"))?;
        let body = body.trim();
        if !body.starts_with('@') {
            return Err(error(line, "expected a backtick-wrapped tag"));
        }
        tag(feature, (line, body))?;
        text = rest.trim_start();
    }
    Ok(())
}

/// `CommonMark` 4.2: only a space, a tab or the end of the line may follow the opening hashes.
pub(in crate::gherkin) fn atx_heading(text: &str) -> Option<&str> {
    let length = text.bytes().take_while(|&byte| byte == b'#').count();
    let body = &text[length..];
    if !(1..=6).contains(&length) || !(body.is_empty() || body.starts_with([' ', '\t'])) {
        return None;
    }
    let title = markdown::trim_md(body);
    let before_hashes = title.trim_end_matches('#');
    if before_hashes.is_empty() || before_hashes.ends_with([' ', '\t']) {
        Some(markdown::trim_md(before_hashes))
    } else {
        Some(title)
    }
}

/// Whether a line that is not a top-level heading still reads as a Gherkin section heading once
/// Unicode whitespace, blockquote markers and list markers are ignored. Such a line would
/// otherwise compile to nothing, so it is rejected instead of dropped.
fn hidden_section_heading(text: &str) -> bool {
    let visible = without_invisible(text);
    let mut text = visible.trim_start_matches(is_unicode_blank);
    while let Some(rest) = text.strip_prefix('>').or_else(|| strip_list_marker(text)) {
        text = rest.trim_start_matches(is_unicode_blank);
    }
    let hashes = text.bytes().take_while(|&byte| byte == b'#').count();
    (1..=6).contains(&hashes) && section_heading(text[hashes..].trim_matches(is_unicode_blank))
}

/// A Gherkin keyword line written as Markdown paragraph text. Unicode blanks around a section
/// keyword do not exempt it: a setext underline makes the line a heading that keeps them.
fn bare_gherkin_line(text: &str) -> bool {
    let text = without_invisible(text);
    section_heading(text.trim_matches(is_unicode_blank))
        || step_keyword(&text).is_some_and(|(keyword, _)| keyword != "*")
}

/// Unicode whitespace and the characters that render as nothing. `CommonMark` reads all of them
/// as content, so a heading padded with one is not a keyword heading. The ranges are the Unicode
/// `Default_Ignorable_Code_Point` set, which covers bidi marks, the soft hyphen and the old
/// Mongolian vowel separator as well as the zero-width spaces.
pub(in crate::gherkin) fn is_unicode_blank(ch: char) -> bool {
    ch.is_whitespace()
        || matches!(
            ch,
            '\u{ad}'
                | '\u{34f}'
                | '\u{61c}'
                | '\u{115f}'..='\u{1160}'
                | '\u{17b4}'..='\u{17b5}'
                | '\u{180b}'..='\u{180f}'
                | '\u{200b}'..='\u{200f}'
                | '\u{202a}'..='\u{202e}'
                | '\u{2060}'..='\u{206f}'
                | '\u{3164}'
                | '\u{fe00}'..='\u{fe0f}'
                | '\u{feff}'
                | '\u{ffa0}'
                | '\u{fff0}'..='\u{fff8}'
                | '\u{1bca0}'..='\u{1bca3}'
                | '\u{1d173}'..='\u{1d17a}'
                | '\u{e0000}'..='\u{e0fff}'
        )
}

/// A `Default_Ignorable_Code_Point` or format (Cf) character that is not whitespace. The match
/// arm lists the Cf characters of Unicode 17 that `is_unicode_blank` does not already cover.
pub(crate) fn is_invisible(ch: char) -> bool {
    (is_unicode_blank(ch) && !ch.is_whitespace())
        || matches!(
            ch,
            '\u{600}'..='\u{605}'
                | '\u{6dd}'
                | '\u{70f}'
                | '\u{890}'..='\u{891}'
                | '\u{8e2}'
                | '\u{fff9}'..='\u{fffb}'
                | '\u{110bd}'
                | '\u{110cd}'
                | '\u{13430}'..='\u{1343f}'
        )
}

pub(in crate::gherkin) fn without_invisible(text: &str) -> Cow<'_, str> {
    if text.contains(is_invisible) {
        Cow::Owned(text.chars().filter(|&ch| !is_invisible(ch)).collect())
    } else {
        Cow::Borrowed(text)
    }
}

/// Whether `text` opens with one of `keywords` once invisible characters between two of its
/// letters are skipped, and at least one was skipped. An invisible character at the keyword's
/// edge or beside the space of `Scenario Outline` is left to `UNICODE_SPACE_HEADING`.
fn split_keyword(text: &str, keywords: &[&str]) -> bool {
    let text = text.trim_start_matches(is_unicode_blank);
    keywords.iter().any(|keyword| {
        let mut rest = text;
        let mut split = false;
        let mut previous = ' ';
        for expected in keyword.chars() {
            if previous != ' ' && expected != ' ' {
                let joined = rest.trim_start_matches(is_invisible);
                split |= joined.len() < rest.len();
                rest = joined;
            }
            let Some(next) = rest.strip_prefix(expected) else {
                return false;
            };
            rest = next;
            previous = expected;
        }
        split
            && rest
                .chars()
                .next()
                .is_none_or(|ch| ch == ':' || is_unicode_blank(ch) || is_invisible(ch))
    })
}

/// A `.feature` line that reads as a keyword line only once invisible characters are removed.
/// The classic reader would otherwise take it for description text and drop it.
pub(in crate::gherkin) fn hides_keyword(text: &str) -> bool {
    let Cow::Owned(visible) = without_invisible(text) else {
        return false;
    };
    let visible = visible.trim();
    !section_heading(text)
        && step_keyword(text).is_none()
        && (section_heading(visible)
            || step_keyword(visible).is_some_and(|(keyword, _)| keyword != "*"))
}

/// The section keyword `text` spells in another case, with a space before its colon or with a
/// full-width colon. Read as prose it would drop a rule or a scenario.
fn misspelt_section(text: &str) -> Option<&'static str> {
    let (name, _) = text.split_once([':', '\u{ff1a}'])?;
    let words: Vec<_> = name.split_whitespace().collect();
    let name = words.join(" ");
    SECTION_KEYWORDS
        .into_iter()
        .find(|keyword| keyword.eq_ignore_ascii_case(&name))
        .filter(|_| !section_heading(text))
}

pub(in crate::gherkin) fn check_section_spelling(line: usize, text: &str) -> Result<(), String> {
    misspelt_section(text).map_or(Ok(()), |keyword| {
        Err(error(
            line,
            format!("write the keyword as `{keyword}:`, or reword the line if it is prose"),
        ))
    })
}

/// The step keyword that `text` spells in another case or with a colon.
fn misspelt_step(text: &str) -> Option<&'static str> {
    let word = text.split_whitespace().next()?.trim_end_matches(':');
    STEP_KEYWORDS
        .into_iter()
        .find(|keyword| keyword.eq_ignore_ascii_case(word))
}

/// Why a line inside a scenario is neither a step nor its values.
pub(in crate::gherkin) fn unexpected_text(line: usize, text: &str) -> String {
    let text = strip_list_marker(text).map_or(text, str::trim);
    if let Some(keyword) = misspelt_section(text) {
        return error(line, format!("write the keyword as `{keyword}:`"));
    }
    if let Some(keyword) = misspelt_step(text) {
        return error(line, format!("write the step keyword as `{keyword} `"));
    }
    if text.starts_with('@') {
        return error(line, UNSUPPORTED_TAG);
    }
    error(
        line,
        "expected a step, attachment, or scenario header; put a note on a line that starts with `#`",
    )
}

/// Whether a line after the feature heading holds nothing but tags, such as `@wip @slow`.
pub(in crate::gherkin) fn is_tag_list(text: &str) -> bool {
    text.split_whitespace().all(|word| {
        word.trim_matches('`')
            .strip_prefix('@')
            .is_some_and(|name| {
                !name.is_empty()
                    && name
                        .chars()
                        .all(|ch| ch.is_alphanumeric() || "-_".contains(ch))
            })
    }) && !text.is_empty()
}

/// The section keyword a heading opens with once Unicode blanks are ignored. The keyword must end
/// at a colon, a blank or the end of the text, so `Rule-of-thumb` stays prose.
fn heading_keyword(heading: &str) -> Option<&'static str> {
    let text = heading.trim_start_matches(is_unicode_blank);
    [
        "Feature",
        "Rule",
        "Background",
        "Scenario",
        "Examples",
        "Scenarios",
    ]
    .into_iter()
    .find(|keyword| {
        text.strip_prefix(keyword).is_some_and(|rest| {
            rest.chars()
                .next()
                .is_none_or(|ch| ch == ':' || is_unicode_blank(ch))
        })
    })
}

pub(in crate::gherkin) fn strip_list_marker(text: &str) -> Option<&str> {
    let digits = text.bytes().take_while(u8::is_ascii_digit).count();
    let rest = if digits > 0 {
        text[digits..].strip_prefix(['.', ')'])?
    } else {
        text.strip_prefix(['-', '*', '+'])?
    };
    (rest.is_empty() || rest.starts_with(char::is_whitespace)).then_some(rest)
}

pub(crate) fn section_heading(text: &str) -> bool {
    matches!(
        text.split_once(':').map(|(key, _)| key),
        Some(
            "Feature"
                | "Rule"
                | "Background"
                | "Scenario"
                | "Scenario Outline"
                | "Scenario Template"
                | "Examples"
                | "Scenarios"
        )
    )
}

fn markdown_heading_clause<'a>(
    block: &Block<'a>,
    has_feature: bool,
    (line, heading): Line<'a>,
) -> Result<Option<&'a str>, String> {
    if section_heading(heading) {
        return section_heading_clause(block, has_feature, (line, heading));
    }
    check_heading_keyword(line, heading)?;
    if !has_feature {
        return Err(error(line, "expected # Feature:"));
    }
    check_section_spelling(line, heading)?;
    match block {
        Block::Description => Ok(None),
        _ => Err(error(line, EXPECTED_MARKDOWN_CLAUSE)),
    }
}

fn section_heading_clause<'a>(
    block: &Block<'a>,
    has_feature: bool,
    (line, heading): Line<'a>,
) -> Result<Option<&'a str>, String> {
    if has_feature && heading.starts_with("Feature:") {
        return Err(error(line, "duplicate Feature heading"));
    }
    if has_feature
        && !matches!(block, Block::Scenario(_))
        && (heading.starts_with("Examples:") || heading.starts_with("Scenarios:"))
    {
        return Err(error(line, "Examples require a Scenario Outline"));
    }
    Ok(Some(heading))
}

/// Refuses a heading that reads as a section heading but is not spelled as one.
fn check_heading_keyword(line: usize, heading: &str) -> Result<(), String> {
    if split_keyword(heading, &SECTION_KEYWORDS) {
        return Err(error(line, INVISIBLE_KEYWORD));
    }
    if heading_keyword(heading).is_some() {
        let keyword_part = heading.split(':').next().unwrap_or(heading);
        let message = if keyword_part
            .chars()
            .any(|ch| !matches!(ch, ' ' | '\t') && is_unicode_blank(ch))
        {
            UNICODE_SPACE_HEADING
        } else {
            "Gherkin section headings require a colon"
        };
        return Err(error(line, message));
    }
    // A format character outside `is_unicode_blank` at the keyword's edge.
    if heading_keyword(&without_invisible(heading)).is_some() {
        return Err(error(line, INVISIBLE_KEYWORD));
    }
    Ok(())
}

fn markdown_list_clause<'a>(
    block: &Block<'a>,
    (line, item): Line<'a>,
) -> Result<Option<&'a str>, String> {
    let item = item.trim_start();
    if split_keyword(item, &STEP_KEYWORDS) {
        return Err(error(line, INVISIBLE_KEYWORD));
    }
    let step = step_keyword(item).filter(|(_, body)| !body.is_empty());
    let visible = without_invisible(item);
    let visible_step =
        step_keyword(&visible).is_some_and(|(keyword, body)| keyword != "*" && !body.is_empty());
    match block {
        Block::Description if visible_step => Err(error(
            line,
            "unexpected Gherkin step outside Scenario or Background",
        )),
        Block::Description => Ok(None),
        Block::Scenario(case) if !case.examples.is_empty() => {
            Err(error(line, "expected a pipe-delimited table row"))
        }
        _ if step.is_some() => Ok(Some(item)),
        _ => Err(error(
            line,
            "expected Given, When, Then, And, or But after list marker",
        )),
    }
}

pub(in crate::gherkin) fn is_gfm_delimiter_row(cells: &[&str], expected_cols: usize) -> bool {
    cells.len() == expected_cols
        && expected_cols > 0
        && cells.iter().all(|cell| {
            let body = cell.strip_prefix(':').unwrap_or(cell);
            let body = body.strip_suffix(':').unwrap_or(body);
            !body.is_empty() && body.bytes().all(|byte| byte == b'-')
        })
}

fn markdown_table_separator(rows: &[Row<'_>]) -> Option<usize> {
    let [(header_line, header), (line, separator), ..] = rows else {
        return None;
    };
    (*line == header_line + 1 && is_gfm_delimiter_row(separator, header.len())).then_some(*line)
}

pub(in crate::gherkin) fn remove_data_table_separators(
    steps: &mut [Step<'_>],
) -> Result<(), String> {
    for step in steps {
        if let Attachment::Table(rows) = &mut step.attachment
            && let Some(line) = markdown_table_separator(rows)
        {
            if !matches!(rows[0].1.as_slice(), [key, value]
                if key.eq_ignore_ascii_case("field") && value.eq_ignore_ascii_case("value"))
            {
                return Err(error(
                    line,
                    "Markdown DataTable header before separator row must be '| field | value |'",
                ));
            }
            rows.remove(1);
        }
    }
    Ok(())
}

pub(in crate::gherkin) fn remove_examples_separators(
    examples: &mut [Vec<Row<'_>>],
) -> Result<(), String> {
    for rows in examples {
        if let Some(line) = rows.first().map(|(line, _)| *line) {
            if markdown_table_separator(rows).is_none() {
                return Err(error(
                    line,
                    "Markdown Examples table requires a '| --- |' separator row",
                ));
            }
            rows.remove(1);
        }
    }
    Ok(())
}
