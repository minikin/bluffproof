pub(crate) mod compiler;
pub(crate) mod harness;

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

use serde_json::{Map, Value};

use crate::verify::{is_valid_slug, strip_numeric_prefix, to_pascal_case};

const MAX_SAFE_INT: u64 = 9_007_199_254_740_991;
type Fields = BTreeMap<String, KnownWireType>;
type InferredFields = BTreeMap<String, WireType>;
type Bindings = Map<String, Value>;

#[derive(Debug, Clone, PartialEq, Eq)]
enum WireType {
    Unknown,
    Nat,
    Bool,
    String,
    Enum {
        name: String,
        variants: Vec<String>,
    },
    Object {
        type_name: String,
        fields: InferredFields,
    },
    Array(Box<Self>),
}

#[derive(Debug, Clone)]
enum KnownWireType {
    Nat,
    Bool,
    String,
    Enum { name: String, variants: Vec<String> },
    Object { type_name: String, fields: Fields },
    Array(Box<Self>),
}

#[derive(Debug)]
pub(crate) struct Scenario {
    line: usize,
    pub(crate) title: String,
    pub(crate) input: Bindings,
    pub(crate) output: Bindings,
}

#[derive(Debug)]
pub(crate) struct FeatureSpec {
    pub(crate) slug: String,
    pub(crate) module: String,
    rules: Vec<String>,
    pub(crate) scenarios: Vec<Scenario>,
    input: Fields,
    output: Fields,
}

type Line<'a> = (usize, &'a str);
type Row<'a> = (usize, Vec<&'a str>);

#[derive(Clone, Copy, PartialEq, Eq)]
enum Clause {
    Given,
    When,
    Then,
}

struct Step<'a> {
    clause: Clause,
    text: Line<'a>,
    attachment: Attachment<'a>,
}

#[derive(Default)]
enum Attachment<'a> {
    #[default]
    None,
    Table(Vec<Row<'a>>),
    Json(Vec<Line<'a>>),
}

struct Case<'a> {
    title: &'a str,
    line: usize,
    outline: bool,
    steps: Vec<Step<'a>>,
    examples: Vec<Vec<Row<'a>>>,
}

#[derive(Default)]
struct Feature<'a> {
    slug: Option<&'a str>,
    enums: BTreeMap<&'a str, Vec<String>>,
    title: Option<Line<'a>>,
    rules: Vec<String>,
    background: Vec<Step<'a>>,
    rule_background: Vec<Step<'a>>,
    scenarios: Vec<Scenario>,
    rule_has_case: bool,
}

enum Block<'a> {
    Description,
    Background(usize, Vec<Step<'a>>),
    Scenario(Case<'a>),
}

fn error(line: usize, message: impl std::fmt::Display) -> String {
    format!("line {line}: {message}")
}

fn key_valid(key: &str) -> bool {
    key.starts_with(|c: char| c.is_ascii_lowercase())
        && key.bytes().all(|c| c.is_ascii_alphanumeric())
        && !matches!(
            key,
            "abbrev"
                | "attribute"
                | "axiom"
                | "by"
                | "calc"
                | "class"
                | "def"
                | "deriving"
                | "do"
                | "else"
                | "end"
                | "example"
                | "export"
                | "false"
                | "for"
                | "from"
                | "fun"
                | "have"
                | "if"
                | "import"
                | "in"
                | "include"
                | "inductive"
                | "infix"
                | "instance"
                | "let"
                | "macro"
                | "match"
                | "mutual"
                | "namespace"
                | "notation"
                | "opaque"
                | "open"
                | "partial"
                | "private"
                | "protected"
                | "return"
                | "section"
                | "show"
                | "syntax"
                | "then"
                | "theorem"
                | "true"
                | "universe"
                | "unsafe"
                | "variable"
                | "where"
                | "while"
                | "with"
                | "forall"
                | "structure"
                | "at"
                | "elab"
                | "extends"
                | "termination"
                | "noncomputable"
                | "public"
                | "scoped"
                | "local"
                | "as"
                | "prefix"
                | "postfix"
                | "builtin_initialize"
                | "initialize"
                | "mk"
                | "rec"
                | "recOn"
                | "casesOn"
                | "brecOn"
                | "below"
                | "ibelow"
                | "noConfusion"
                | "noConfusionType"
                | "ctorIdx"
                | "toCtorIdx"
                | "sizeOf_spec"
        )
}

fn title(line: usize, text: &str) -> Result<&str, String> {
    let text = text.trim();
    if text.is_empty() {
        return Err(error(line, "missing title"));
    }
    Ok(text)
}

fn tag<'a>(feature: &mut Feature<'a>, (line, mut text): Line<'a>) -> Result<(), String> {
    while !text.is_empty() {
        let (kind, body) = text
            .split_once('(')
            .ok_or_else(|| error(line, "expected @slug(...) or @enum(...)"))?;
        let (body, remaining) = body
            .split_once(')')
            .ok_or_else(|| error(line, "unterminated tag"))?;
        text = remaining.trim();
        match kind {
            "@slug" if feature.slug.is_none() => feature.slug = Some(body.trim()),
            "@enum" => {
                let (field, variants) = body
                    .split_once(':')
                    .ok_or_else(|| error(line, "expected @enum(field: first, second)"))?;
                let field = field.trim();
                let variants: Vec<_> = variants.split(',').map(str::trim).collect();
                if !key_valid(field)
                    || variants.iter().any(|v| {
                        v.is_empty()
                            || !v
                                .bytes()
                                .all(|c| c.is_ascii_alphanumeric() || b"-_".contains(&c))
                    })
                    || variants.iter().copied().collect::<BTreeSet<_>>().len() != variants.len()
                    || feature.enums.contains_key(field)
                {
                    return Err(error(line, "invalid or duplicate enum field or variant"));
                }
                feature
                    .enums
                    .insert(field, variants.into_iter().map(str::to_owned).collect());
            }
            _ => return Err(error(line, format!("unexpected or duplicate tag {kind}"))),
        }
    }
    Ok(())
}

pub(crate) fn parse_feature(slug_hint: Option<&str>, source: &str) -> Result<FeatureSpec, String> {
    let mut feature = Feature::default();
    let mut block = Block::Description;
    let mut lines = source.lines().enumerate().map(|(i, s)| (i + 1, s.trim()));
    while let Some((line, text)) = lines.next() {
        if text.is_empty() || text.starts_with('#') {
            continue;
        }
        if feature.title.is_none() {
            if let Some(name) = text.strip_prefix("Feature:") {
                feature.title = Some((line, title(line, name)?));
            } else if text.starts_with('@') {
                tag(&mut feature, (line, text))?;
            } else {
                return Err(error(line, "expected Feature:"));
            }
            continue;
        }
        if let Some(next) = start_block(&mut feature, &mut block, (line, text))? {
            block = next;
            continue;
        }
        parse_block_line(&mut block, (line, text), &mut lines)?;
    }
    finish_block(&mut feature, block)?;
    let (line, name) = feature.title.ok_or_else(|| error(1, "expected Feature:"))?;
    let slug = feature.slug.map_or_else(
        || slug_hint.map_or_else(|| slugify(name, '-'), str::to_owned),
        str::to_owned,
    );
    let module = module_name(&slug).map_err(|message| error(line, message))?;
    let (input, output) = infer_feature(&feature)?;
    let mut expectations = BTreeMap::new();
    for scenario in &feature.scenarios {
        let input =
            serde_json::to_string(&scenario.input).map_err(|err| error(scenario.line, err))?;
        if let Some(previous) = expectations.insert(input, &scenario.output)
            && previous != &scenario.output
        {
            return Err(error(
                scenario.line,
                "the same input has contradictory scenario outputs",
            ));
        }
    }
    Ok(FeatureSpec {
        slug,
        module,
        rules: feature.rules,
        scenarios: feature.scenarios,
        input,
        output,
    })
}

fn module_name(slug: &str) -> Result<String, String> {
    let module = to_pascal_case(strip_numeric_prefix(slug));
    if !is_valid_slug(slug)
        || !module.starts_with(|c: char| c.is_ascii_uppercase())
        || module == "OracleWire"
    {
        return Err(format!("invalid feature slug {slug:?}"));
    }
    Ok(module)
}

pub(crate) fn slugify(text: &str, separator: char) -> String {
    text.split(|c: char| !c.is_ascii_alphanumeric())
        .filter(|part| !part.is_empty())
        .map(str::to_ascii_lowercase)
        .collect::<Vec<_>>()
        .join(&separator.to_string())
}

fn start_block<'a>(
    feature: &mut Feature<'a>,
    block: &mut Block<'a>,
    (line, text): Line<'a>,
) -> Result<Option<Block<'a>>, String> {
    if let Some(name) = text.strip_prefix("Rule:") {
        finish_block(feature, std::mem::replace(block, Block::Description))?;
        feature.rules.push(title(line, name)?.to_owned());
        feature.rule_background.clear();
        feature.rule_has_case = false;
        return Ok(Some(Block::Description));
    }
    if text.starts_with("Background:") {
        finish_block(feature, std::mem::replace(block, Block::Description))?;
        let has_background = if feature.rules.is_empty() {
            !feature.background.is_empty()
        } else {
            !feature.rule_background.is_empty()
        };
        if feature.rule_has_case || has_background {
            return Err(error(
                line,
                "Background must precede scenarios and occur once per scope",
            ));
        }
        return Ok(Some(Block::Background(line, Vec::new())));
    }
    for (prefix, outline) in [
        ("Scenario:", false),
        ("Scenario Outline:", true),
        ("Scenario Template:", true),
    ] {
        if let Some(name) = text.strip_prefix(prefix) {
            finish_block(feature, std::mem::replace(block, Block::Description))?;
            feature.rule_has_case = true;
            return Ok(Some(Block::Scenario(Case {
                title: title(line, name)?,
                line,
                outline,
                steps: Vec::new(),
                examples: Vec::new(),
            })));
        }
    }
    Ok(None)
}

fn parse_block_line<'a>(
    block: &mut Block<'a>,
    (line, text): Line<'a>,
    lines: &mut impl Iterator<Item = Line<'a>>,
) -> Result<(), String> {
    let steps = match block {
        Block::Scenario(case) => {
            if text.starts_with("Examples:") || text.starts_with("Scenarios:") {
                if !case.outline {
                    return Err(error(line, "Examples require a Scenario Outline"));
                }
                case.examples.push(Vec::new());
                return Ok(());
            }
            if let Some(rows) = case.examples.last_mut() {
                rows.push(parse_row((line, text))?);
                return Ok(());
            }
            &mut case.steps
        }
        Block::Background(_, steps) => steps,
        Block::Description => {
            if text.starts_with("Feature:")
                || text.starts_with('@')
                || step_keyword(text).is_some()
                || text.starts_with('|')
                || text.starts_with("Examples:")
                || text.starts_with("Scenarios:")
            {
                return Err(error(line, "unexpected Gherkin clause"));
            }
            return Ok(());
        }
    };
    if let Some((keyword, body)) = step_keyword(text) {
        let clause = match keyword {
            "Given" => Clause::Given,
            "When" => Clause::When,
            "Then" => Clause::Then,
            _ => steps
                .last()
                .map(|step| step.clause)
                .ok_or_else(|| error(line, "step has no preceding Given, When, or Then"))?,
        };
        steps.push(Step {
            clause,
            text: (line, body),
            attachment: Attachment::None,
        });
    } else if text.starts_with('|') {
        let step = steps
            .last_mut()
            .ok_or_else(|| error(line, "DataTable has no step"))?;
        if matches!(step.attachment, Attachment::None) {
            step.attachment = Attachment::Table(Vec::new());
        }
        let Attachment::Table(rows) = &mut step.attachment else {
            return Err(error(line, "step already has a JSON DocString"));
        };
        rows.push(parse_row((line, text))?);
    } else if matches!(text, "\"\"\"" | "\"\"\"json") {
        let step = steps
            .last_mut()
            .ok_or_else(|| error(line, "DocString has no step"))?;
        if !matches!(step.attachment, Attachment::None) {
            return Err(error(line, "step already has an attachment"));
        }
        let mut body = Vec::new();
        loop {
            let item = lines
                .next()
                .ok_or_else(|| error(line, "unterminated JSON DocString"))?;
            if item.1 == "\"\"\"" {
                break;
            }
            body.push(item);
        }
        if body.is_empty() {
            return Err(error(line, "empty JSON DocString"));
        }
        step.attachment = Attachment::Json(body);
    } else if !steps.is_empty() {
        return Err(error(
            line,
            "expected a step, attachment, or scenario header",
        ));
    }
    Ok(())
}

fn step_keyword(text: &str) -> Option<(&str, &str)> {
    let split = text.find(char::is_whitespace).unwrap_or(text.len());
    let keyword = &text[..split];
    matches!(keyword, "Given" | "When" | "Then" | "And" | "But" | "*")
        .then(|| (keyword, text[split..].trim()))
}

fn parse_row((line, text): Line<'_>) -> Result<Row<'_>, String> {
    let body = text
        .strip_prefix('|')
        .and_then(|row| row.strip_suffix('|'))
        .ok_or_else(|| error(line, "expected a pipe-delimited table row"))?;
    let mut cells = Vec::new();
    let mut start = 0;
    let mut escaped = false;
    for (i, ch) in body.char_indices() {
        let separator = ch == '|' && !escaped;
        if separator {
            cells.push(body[start..i].trim());
            start = i + 1;
        }
        escaped = ch == '\\' && !escaped;
    }
    cells.push(body[start..].trim());
    Ok((line, cells))
}

fn cell(text: &str) -> String {
    let mut chars = text.chars().peekable();
    let mut result = String::new();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            match chars.peek() {
                Some('n') => {
                    chars.next();
                    result.push('\n');
                    continue;
                }
                Some('|' | '\\') => {
                    result.extend(chars.next());
                    continue;
                }
                _ => {}
            }
        }
        result.push(ch);
    }
    result
}

fn finish_block<'a>(feature: &mut Feature<'a>, block: Block<'a>) -> Result<(), String> {
    match block {
        Block::Description => {}
        Block::Background(line, steps) => {
            if steps.is_empty() {
                return Err(error(line, "Background requires a step"));
            }
            if feature.rules.is_empty() {
                feature.background = steps;
            } else {
                feature.rule_background = steps;
            }
        }
        Block::Scenario(case) => expand_case(feature, &case)?,
    }
    Ok(())
}

fn expand_case(feature: &mut Feature<'_>, case: &Case<'_>) -> Result<(), String> {
    let steps = || {
        feature
            .background
            .iter()
            .chain(&feature.rule_background)
            .chain(&case.steps)
    };
    if !case.outline {
        feature
            .scenarios
            .push(scenario(case.line, case.title, steps(), None)?);
        return Ok(());
    }
    if case.examples.is_empty() {
        return Err(error(case.line, "Scenario Outline requires Examples"));
    }
    for rows in &case.examples {
        let Some(((line, header), data)) = rows.split_first() else {
            return Err(error(
                case.line,
                "Examples requires a header and at least one row",
            ));
        };
        if data.is_empty()
            || header.iter().any(|col| col.is_empty())
            || header.iter().collect::<BTreeSet<_>>().len() != header.len()
        {
            return Err(error(
                *line,
                "Examples requires distinct columns and at least one row",
            ));
        }
        for (line, row) in data {
            if row.len() != header.len() {
                return Err(error(
                    *line,
                    "Examples row has a different number of columns",
                ));
            }
            let values = header
                .iter()
                .copied()
                .zip(row.iter().map(|value| cell(value)))
                .collect();
            let expanded = scenario(*line, case.title, steps(), Some(&values))?;
            feature.scenarios.push(expanded);
        }
    }
    Ok(())
}

fn substitute<'a>(
    text: &'a str,
    values: Option<&BTreeMap<&str, String>>,
    line: usize,
    json: bool,
) -> Result<Cow<'a, str>, String> {
    let Some(values) = values else {
        return Ok(Cow::Borrowed(text));
    };
    let mut rest = text;
    let mut out = String::new();
    let mut in_string = false;
    let mut escaped = false;
    while let Some((prefix, after)) = rest.split_once('<') {
        out.push_str(prefix);
        if json {
            for ch in prefix.chars() {
                if escaped {
                    escaped = false;
                } else if in_string && ch == '\\' {
                    escaped = true;
                } else if ch == '"' {
                    in_string = !in_string;
                }
            }
        }
        if let Some((name, suffix)) = after.split_once('>')
            && !name.is_empty()
            && name
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || "_- ".contains(c))
        {
            let value = values
                .get(name)
                .ok_or_else(|| error(line, format!("unknown Examples column <{name}>")))?;
            if json && in_string {
                let quoted = Value::String(value.clone()).to_string();
                out.push_str(&quoted[1..quoted.len() - 1]);
            } else {
                out.push_str(value);
            }
            rest = suffix;
        } else {
            out.push('<');
            rest = after;
        }
        escaped = false;
    }
    out.push_str(rest);
    Ok(Cow::Owned(out))
}

fn scenario<'a>(
    line: usize,
    name: &str,
    steps: impl Iterator<Item = &'a Step<'a>>,
    values: Option<&BTreeMap<&str, String>>,
) -> Result<Scenario, String> {
    let title = substitute(name, values, line, false)?.into_owned();
    if title.contains(['\n', '\r']) {
        return Err(error(line, "scenario title must fit on one line"));
    }
    let mut input = Bindings::new();
    let mut output = Bindings::new();
    for step in steps {
        let dest = match step.clause {
            Clause::Given => &mut input,
            Clause::Then => &mut output,
            Clause::When => {
                substitute(step.text.1, values, step.text.0, false)?;
                continue;
            }
        };
        read_bindings(step, values, dest)?;
    }
    if output.is_empty() {
        return Err(error(line, "scenario requires at least one Then binding"));
    }
    Ok(Scenario {
        line,
        title,
        input,
        output,
    })
}

fn read_bindings(
    step: &Step<'_>,
    values: Option<&BTreeMap<&str, String>>,
    dest: &mut Bindings,
) -> Result<(), String> {
    let (line, text) = step.text;
    let text = substitute(text, values, line, false)?;
    match &step.attachment {
        Attachment::None => {
            for binding in split_bindings(&text) {
                let end = binding
                    .find(|c: char| c.is_whitespace() || c == '=')
                    .ok_or_else(|| {
                        error(
                            line,
                            format!("expected a key is value binding, got {binding:?}"),
                        )
                    })?;
                let key = &binding[..end];
                let operation = binding[end..].trim_start();
                let value = operation
                    .strip_prefix('=')
                    .or_else(|| operation.strip_prefix("is "))
                    .ok_or_else(|| {
                        error(
                            line,
                            format!("expected a key is value binding, got {binding:?}"),
                        )
                    })?;
                insert(dest, key, scalar(value.trim(), line)?, line)?;
            }
        }
        Attachment::Table(rows) => {
            for (i, (line, cells)) in rows.iter().enumerate() {
                let [key, value] = cells.as_slice() else {
                    return Err(error(*line, "DataTable requires exactly two columns"));
                };
                if i == 0
                    && key.eq_ignore_ascii_case("field")
                    && value.eq_ignore_ascii_case("value")
                {
                    continue;
                }
                let key = substitute(&cell(key), values, *line, false)?.into_owned();
                let value = substitute(&cell(value), values, *line, false)?.into_owned();
                insert(dest, &key, scalar(&value, *line)?, *line)?;
            }
        }
        Attachment::Json(body) => {
            let source = body
                .iter()
                .map(|(line, s)| substitute(s, values, *line, true))
                .collect::<Result<Vec<_>, _>>()?
                .join("\n");
            let UniqueJson(Value::Object(object)) =
                serde_json::from_str(&source).map_err(|err: serde_json::Error| {
                    error(
                        body.first().map_or(line, |first| first.0) + err.line().saturating_sub(1),
                        err,
                    )
                })?
            else {
                return Err(error(line, "JSON DocString must be an object of bindings"));
            };
            for (key, value) in object {
                insert(dest, &key, value, line)?;
            }
        }
    }
    Ok(())
}

fn split_bindings(text: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut start = 0;
    let mut quoted = false;
    let mut escaped = false;
    for (i, ch) in text.char_indices() {
        if quoted {
            if ch == '"' && !escaped {
                quoted = false;
            }
            escaped = ch == '\\' && !escaped;
        } else if ch == '"' {
            quoted = true;
        } else if i >= start {
            let delimiter = if ch == ',' {
                1
            } else if text[i..].starts_with(" and ") {
                5
            } else {
                0
            };
            if delimiter > 0 {
                parts.push(text[start..i].trim());
                start = i + delimiter;
            }
        }
    }
    parts.push(text[start..].trim());
    parts
}

fn scalar(text: &str, line: usize) -> Result<Value, String> {
    if text.is_empty() {
        return Err(error(line, "missing binding value"));
    }
    if matches!(text, "true" | "false" | "null") || text.starts_with('"') || looks_numeric(text) {
        return serde_json::from_str(text)
            .map_err(|err| error(line, format!("invalid scalar {text:?}: {err}")));
    }
    Ok(Value::String(text.to_owned()))
}

fn looks_numeric(text: &str) -> bool {
    text.bytes().any(|c| c.is_ascii_digit())
        && text
            .bytes()
            .all(|c| c.is_ascii_digit() || b".-+eE".contains(&c))
}

fn insert(dest: &mut Bindings, key: &str, value: Value, line: usize) -> Result<(), String> {
    if !key_valid(key) {
        return Err(error(
            line,
            format!("invalid or reserved Lean field name {key:?}"),
        ));
    }
    if dest.contains_key(key) {
        return Err(error(line, format!("duplicate binding for {key:?}")));
    }
    dest.insert(key.to_owned(), value);
    Ok(())
}

fn infer_feature(feature: &Feature<'_>) -> Result<(Fields, Fields), String> {
    let mut input = WireType::Unknown;
    let mut output = WireType::Unknown;
    let mut seen_enums = BTreeSet::new();
    for scenario in &feature.scenarios {
        let mut infer = |bindings: &Bindings, name: &str| {
            infer_object(bindings, name, feature, &mut seen_enums)
                .map_err(|message| error(scenario.line, message))
        };
        merge(&mut input, infer(&scenario.input, "SpecInput")?, "input")
            .map_err(|message| error(scenario.line, message))?;
        merge(
            &mut output,
            infer(&scenario.output, "SpecOutput")?,
            "output",
        )
        .map_err(|message| error(scenario.line, message))?;
    }
    let (WireType::Object { fields: input, .. }, WireType::Object { fields: output, .. }) =
        (input, output)
    else {
        return Err(error(
            feature.title.map_or(1, |(line, _)| line),
            "Feature requires at least one scenario",
        ));
    };
    let line = feature.scenarios[0].line;
    if output.len() == 1
        && matches!(
            output.get("error"),
            Some(WireType::String | WireType::Enum { .. })
        )
    {
        return Err(error(
            line,
            "single string field \"error\" is reserved for wire rejections",
        ));
    }
    let input = known_fields(input, "").map_err(|message| error(line, message))?;
    let output = known_fields(output, "").map_err(|message| error(line, message))?;
    if let Some(key) = feature.enums.keys().find(|key| !seen_enums.contains(**key)) {
        return Err(error(line, format!("@enum field {key:?} has no binding")));
    }
    Ok((input, output))
}

fn infer_object(
    object: &Bindings,
    name: &str,
    feature: &Feature<'_>,
    seen_enums: &mut BTreeSet<String>,
) -> Result<WireType, String> {
    let mut fields = InferredFields::new();
    for (key, value) in object {
        if !key_valid(key) {
            return Err(format!("invalid or reserved Lean field name {key:?}"));
        }
        let child = format!("{name}_{}", to_pascal_case(key));
        let ty = infer_value(value, key, &child, feature, seen_enums)?;
        fields.insert(key.clone(), ty);
    }
    Ok(WireType::Object {
        type_name: name.to_owned(),
        fields,
    })
}

fn infer_value(
    value: &Value,
    key: &str,
    name: &str,
    feature: &Feature<'_>,
    seen_enums: &mut BTreeSet<String>,
) -> Result<WireType, String> {
    if let Some(variants) = feature.enums.get(key)
        && !value.is_array()
    {
        if !value
            .as_str()
            .is_some_and(|s| variants.iter().any(|v| v == s))
        {
            return Err(format!("{key:?} must be one of {variants:?}"));
        }
        seen_enums.insert(key.to_owned());
        return Ok(WireType::Enum {
            name: format!("{name}_Enum"),
            variants: variants.clone(),
        });
    }

    match value {
        Value::Bool(_) => Ok(WireType::Bool),
        Value::String(_) => Ok(WireType::String),
        Value::Number(n) if n.as_u64().is_some_and(|n| n <= MAX_SAFE_INT) => Ok(WireType::Nat),
        Value::Number(_) | Value::Null => Err(format!(
            "{key:?}: expected a supported value, numbers must be safe unsigned integers (0 through {MAX_SAFE_INT})"
        )),
        Value::Object(object) => infer_object(object, name, feature, seen_enums),
        Value::Array(values) => {
            let mut element = WireType::Unknown;
            for value in values {
                let inferred =
                    infer_value(value, key, &format!("{name}_Item"), feature, seen_enums)?;
                merge(&mut element, inferred, key)?;
            }
            Ok(WireType::Array(Box::new(element)))
        }
    }
}

fn merge(current: &mut WireType, next: WireType, context: &str) -> Result<(), String> {
    match (current, next) {
        (_, WireType::Unknown) => Ok(()),
        (current @ WireType::Unknown, next) => {
            *current = next;
            Ok(())
        }
        (WireType::Array(current), WireType::Array(next)) => merge(current, *next, context),
        (
            WireType::Object {
                fields: current, ..
            },
            WireType::Object { fields: next, .. },
        ) => {
            if current.keys().ne(next.keys()) {
                return Err(format!(
                    "{context}: mismatched field keys, expected {:?}, got {:?}",
                    current.keys().collect::<Vec<_>>(),
                    next.keys().collect::<Vec<_>>()
                ));
            }
            for (key, ty) in next {
                if let Some(existing) = current.get_mut(&key) {
                    merge(existing, ty, &format!("{context}.{key}"))?;
                }
            }
            Ok(())
        }
        (current, next) if *current == next => Ok(()),
        _ => Err(format!("{context}: inconsistent value types")),
    }
}

fn known_fields(fields: InferredFields, prefix: &str) -> Result<Fields, String> {
    fields
        .into_iter()
        .map(|(key, ty)| {
            let known = check_known(ty, &format!("{prefix}{key}"))?;
            Ok((key, known))
        })
        .collect()
}

fn check_known(ty: WireType, context: &str) -> Result<KnownWireType, String> {
    Ok(match ty {
        WireType::Unknown => {
            return Err(format!(
                "{context}: cannot infer the element type of an always-empty array"
            ));
        }
        WireType::Nat => KnownWireType::Nat,
        WireType::Bool => KnownWireType::Bool,
        WireType::String => KnownWireType::String,
        WireType::Enum { name, variants } => KnownWireType::Enum { name, variants },
        WireType::Array(element) => KnownWireType::Array(Box::new(check_known(*element, context)?)),
        WireType::Object { type_name, fields } => KnownWireType::Object {
            type_name,
            fields: known_fields(fields, &format!("{context}."))?,
        },
    })
}

struct UniqueJson(Value);

impl<'de> serde::Deserialize<'de> for UniqueJson {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserializer.deserialize_any(JsonVisitor).map(Self)
    }
}

struct JsonVisitor;

impl<'de> serde::de::Visitor<'de> for JsonVisitor {
    type Value = Value;

    fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("a JSON value with unique object keys")
    }

    fn visit_map<A: serde::de::MapAccess<'de>>(self, mut map: A) -> Result<Value, A::Error> {
        let mut object = Bindings::new();
        while let Some((key, UniqueJson(value))) = map.next_entry::<String, UniqueJson>()? {
            if object.contains_key(&key) {
                return Err(serde::de::Error::custom(format!(
                    "duplicate JSON key {key:?}"
                )));
            }
            object.insert(key, value);
        }
        Ok(Value::Object(object))
    }

    fn visit_seq<A: serde::de::SeqAccess<'de>>(self, mut seq: A) -> Result<Value, A::Error> {
        let mut array = Vec::new();
        while let Some(UniqueJson(value)) = seq.next_element()? {
            array.push(value);
        }
        Ok(Value::Array(array))
    }

    fn visit_str<E: serde::de::Error>(self, value: &str) -> Result<Value, E> {
        Ok(Value::from(value))
    }
    fn visit_u64<E: serde::de::Error>(self, value: u64) -> Result<Value, E> {
        Ok(Value::from(value))
    }
    fn visit_i64<E: serde::de::Error>(self, value: i64) -> Result<Value, E> {
        Ok(Value::from(value))
    }
    fn visit_f64<E: serde::de::Error>(self, value: f64) -> Result<Value, E> {
        Ok(Value::from(value))
    }
    fn visit_bool<E: serde::de::Error>(self, value: bool) -> Result<Value, E> {
        Ok(Value::Bool(value))
    }
    fn visit_unit<E: serde::de::Error>(self) -> Result<Value, E> {
        Ok(Value::Null)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn expands_rule_backgrounds_outlines_tables_and_json() {
        let source = r#"
@slug(01-nested) @enum(mode: safe, dry-run)
Feature: Nested request
  A description of the feature

  Background:
    Given flag is true

  Scenario: Top-level scenario
    Given a request
      """json
      {"request":{"items":[],"mode":"safe"}}
      """
    Then count is 0 and note = "safe is good, and useful"

  Rule: Count items
    A rule description

    Scenario Template: Count <amount>
      Given a request
        """
        {"request":{"items":[{"amount":<amount>,"tag":"<tag>"}],"mode":"<mode>"}}
        """
      When counting <amount>
      And checking the tags
      Then results
        | field | value |
        | count | <amount> |
      But note is "<tag>"

      Scenarios:
        | amount | mode    | tag |
        | 7      | dry-run | a\|b |
      Examples:
        | amount | mode | tag |
        | 1 | safe | value |
"#;
        let feature = parse_feature(Some("unused"), source).expect("parse outlines");
        assert_eq!(feature.slug, "01-nested");
        assert_eq!(feature.module, "Nested");
        assert_eq!(feature.rules, ["Count items"]);
        assert_eq!(feature.scenarios.len(), 3);
        assert_eq!(feature.scenarios[1].title, "Count 7");
        assert_eq!(
            feature.scenarios[1].input["request"]["items"][0]["tag"],
            "a|b"
        );
        assert_eq!(feature.scenarios[1].output["count"], 7);
        let KnownWireType::Object { fields, .. } = &feature.input["request"] else {
            panic!("expected an object");
        };
        assert!(matches!(fields["items"], KnownWireType::Array(_)));
        assert!(matches!(fields["mode"], KnownWireType::Enum { .. }));
    }

    #[test]
    fn rejects_invalid_schema_with_source_lines() {
        for (invalid, detail) in [
            ("Given match is 1\n Then ready is true", "reserved"),
            (
                "Given value is 9007199254740992\n Then ready is true",
                "safe unsigned",
            ),
            ("Given value is -1\n Then ready is true", "safe unsigned"),
            ("Given value is 1.5\n Then ready is true", "safe unsigned"),
            (
                "Given value is 1 and value is 2\n Then ready is true",
                "duplicate binding",
            ),
            ("And value is 1\n Then ready is true", "no preceding"),
            (
                "Given data\n \"\"\"\n {\"value\":42}",
                "unterminated JSON DocString",
            ),
            ("Given data\n | value |\n Then ready is true", "two columns"),
            (
                "Given value is 1\n Then ready is true\n Scenario: next\n Given other is 1\n Then ready is false",
                "mismatched field keys",
            ),
            (
                "Given value is 1\n Then ready is true\n Scenario: next\n Given value is false\n Then ready is false",
                "inconsistent value types",
            ),
        ] {
            let source = format!("Feature: schema\n Scenario: test\n {invalid}");
            let err = parse_feature(None, &source).expect_err(invalid);
            assert!(err.starts_with("line "), "{err}");
            assert!(err.contains(detail), "expected {detail:?} in {err}");
        }
    }
}
