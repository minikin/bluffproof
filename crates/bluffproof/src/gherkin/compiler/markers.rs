use std::ops::Range;
use std::path::Path;

use super::routes::lean_code_tokens;
use crate::lean_audit::{canonical_lean_name, line_offsets, strip_lean_comments_and_literals};

pub(super) const TYPES_BEGIN: &str =
    "-- BEGIN GENERATED TYPES (do not edit; regenerate with: bluffproof compile)";
pub(super) const TYPES_END: &str = "-- END GENERATED TYPES";
pub(super) const WIRE_BEGIN: &str =
    "-- BEGIN GENERATED WIRE (do not edit; regenerate with: bluffproof compile)";
pub(super) const WIRE_END: &str = "-- END GENERATED WIRE";
pub(super) const EXAMPLES_BEGIN: &str =
    "-- BEGIN GENERATED EXAMPLES (do not edit; regenerate with: bluffproof compile)";
pub(super) const EXAMPLES_END: &str = "-- END GENERATED EXAMPLES";

pub(in crate::gherkin) fn out_of_sync(path: &Path) -> String {
    format!(
        "{} is out of sync. Run `bluffproof compile`.",
        path.display()
    )
}

pub(super) fn regions(source: &str) -> Option<[Range<usize>; 3]> {
    let markers = generated_markers(source, "--");
    let [types, wire, examples] = block_offsets(&markers)?.try_into().ok()?;
    for (range, begin, end) in [
        (&types, TYPES_BEGIN, TYPES_END),
        (&wire, WIRE_BEGIN, WIRE_END),
        (&examples, EXAMPLES_BEGIN, EXAMPLES_END),
    ] {
        let mut lines = source[range.clone()].lines();
        if lines.next()?.trim_start() != begin || lines.next_back()?.trim_start() != end {
            return None;
        }
    }
    Some([types, wire, examples])
}

/// The range between the types and wire blocks, where `evaluate` lives, and the text of the types
/// and examples blocks.
pub(in crate::gherkin) fn model_and_blocks(source: &str) -> Option<(Range<usize>, [&str; 2])> {
    let [types, wire, examples] = regions(source)?;
    Some((types.end..wire.start, [&source[types], &source[examples]]))
}

/// The first and last line of each generated block of a Lean module, counted from one, and the
/// theorems of its rules.
#[derive(Clone, Debug, serde::Serialize)]
pub(crate) struct GeneratedBlocks {
    types: (usize, usize),
    wire: (usize, usize),
    examples: (usize, usize),
    /// The full name of the theorem of each rule.
    rules: Vec<String>,
    /// Whether the feature is `@stateful`.
    machine: bool,
    /// How many scenarios the examples block states.
    #[serde(skip)]
    pub(crate) scenarios: usize,
}

impl GeneratedBlocks {
    /// The first and last line of the block of examples.
    pub(crate) fn examples(&self) -> (usize, usize) {
        self.examples
    }

    /// The full name of the theorem of each rule, in the order of the feature.
    pub(crate) fn rules(&self) -> &[String] {
        &self.rules
    }

    /// Whether `line` is one that `compile` writes.
    pub(crate) fn contains(&self, line: usize) -> bool {
        [self.types, self.wire, self.examples]
            .iter()
            .any(|&(first, last)| (first..=last).contains(&line))
    }

    pub(crate) fn find(
        source: &str,
        scenarios: usize,
        rules: Vec<String>,
        machine: bool,
    ) -> Option<Self> {
        let [types, wire, examples] = regions(source)?.map(|region| {
            let start = source[..region.start].lines().count() + 1;
            (start, start + source[region].lines().count() - 1)
        });
        Some(Self {
            types,
            wire,
            examples,
            rules,
            machine,
            scenarios,
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ScopeKind {
    Namespace,
    Section,
    PublicSection,
    Mutual,
}

fn push_scope(
    scopes: &mut Vec<(ScopeKind, Option<String>)>,
    kind: ScopeKind,
    tokens: &[&str],
    name_idx: usize,
) -> bool {
    if tokens.len() > name_idx + 1 {
        return false;
    }
    let name = tokens
        .get(name_idx)
        .map(|s| canonical_lean_name(s).unwrap_or_else(|| (*s).to_owned()));
    scopes.push((kind, name));
    true
}

fn pop_scope(scopes: &mut Vec<(ScopeKind, Option<String>)>, tokens: &[&str]) -> bool {
    if tokens.len() > 2 {
        return false;
    }
    let name = tokens
        .get(1)
        .map(|s| canonical_lean_name(s).unwrap_or_else(|| (*s).to_owned()));
    scopes
        .pop()
        .is_some_and(|(_, open)| name.is_none() || open.as_deref() == name.as_deref())
}

fn step_lean_scope(scopes: &mut Vec<(ScopeKind, Option<String>)>, raw: &str, live: &str) -> bool {
    let tokens = lean_code_tokens(raw, live);
    let command = tokens.first().copied();
    let second = tokens.get(1).copied();
    match (command, second) {
        (Some("namespace"), _) => push_scope(scopes, ScopeKind::Namespace, &tokens, 1),
        (Some("section"), _) => push_scope(scopes, ScopeKind::Section, &tokens, 1),
        (Some("mutual"), None) => {
            scopes.push((ScopeKind::Mutual, None));
            true
        }
        (Some("mutual"), Some(_)) => false,
        (Some("public"), Some("section")) => {
            push_scope(scopes, ScopeKind::PublicSection, &tokens, 2)
        }
        (Some("noncomputable"), Some("section")) => {
            push_scope(scopes, ScopeKind::Section, &tokens, 2)
        }
        (Some("end"), _) => pop_scope(scopes, &tokens),
        _ => true,
    }
}

pub(super) fn blocks_in_namespace(source: &str, stripped: &str, module: &str) -> bool {
    let namespace = format!("Specs.{module}");
    let mut scopes: Vec<(ScopeKind, Option<String>)> = Vec::new();
    for (raw, live) in source.lines().zip(stripped.lines()) {
        if [
            TYPES_BEGIN,
            TYPES_END,
            WIRE_BEGIN,
            WIRE_END,
            EXAMPLES_BEGIN,
            EXAMPLES_END,
        ]
        .contains(&raw.trim())
            && (scopes.len() != 1
                || scopes[0].0 != ScopeKind::Namespace
                || scopes[0].1.as_deref() != Some(namespace.as_str()))
        {
            return false;
        }
        if !step_lean_scope(&mut scopes, raw, live) {
            return false;
        }
    }
    scopes.is_empty()
}

#[derive(Clone, Copy)]
pub(in crate::gherkin) enum Marker<'a> {
    Begin(&'a str),
    End(&'a str),
}

pub(in crate::gherkin) fn generated_markers<'a>(
    source: &'a str,
    comment: &str,
) -> Vec<(Marker<'a>, Range<usize>)> {
    line_offsets(source)
        .filter_map(|(offset, line)| {
            let marker = line.trim().strip_prefix(comment)?.strip_prefix(' ')?;
            let marker = if let Some(name) = marker.strip_prefix("BEGIN GENERATED ") {
                Marker::Begin(name.split_once(" (").map_or(name, |(name, _)| name))
            } else {
                Marker::End(marker.strip_prefix("END GENERATED ")?)
            };
            Some((marker, offset..offset + line.len()))
        })
        .collect()
}

pub(in crate::gherkin) fn block_offsets(
    markers: &[(Marker<'_>, Range<usize>)],
) -> Option<Vec<Range<usize>>> {
    let (pairs, remainder) = markers.as_chunks::<2>();
    if !remainder.is_empty() {
        return None;
    }
    pairs
        .iter()
        .map(|[(first, start), (last, finish)]| {
            let (Marker::Begin(begin), Marker::End(end)) = (first, last) else {
                return None;
            };
            (begin == end).then_some(start.start..finish.end)
        })
        .collect()
}

pub(crate) fn protected_blocks(source: &str) -> Result<Option<Vec<&str>>, String> {
    let Some(ranges) = block_offsets(&generated_markers(source, "--")) else {
        return Ok(None);
    };
    let stripped = strip_lean_comments_and_literals(source)?;
    if !blocks_are_live(source, &stripped, &ranges)? {
        return Ok(None);
    }
    Ok(Some(
        ranges.into_iter().map(|range| &source[range]).collect(),
    ))
}

pub(super) fn blocks_are_live(
    source: &str,
    stripped: &str,
    ranges: &[Range<usize>],
) -> Result<bool, String> {
    for range in ranges {
        if stripped.get(range.clone())
            != Some(&strip_lean_comments_and_literals(&source[range.clone()])?)
        {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(crate) fn has_generated_markers(source: &str) -> bool {
    !generated_markers(source, "--").is_empty()
}

pub(super) fn legacy_regions(source: &str) -> Result<Option<(&str, &str, &str, &str)>, String> {
    let markers = generated_markers(source, "--");
    if !matches!(
        markers.as_slice(),
        [
            (Marker::Begin("TYPES AND WIRE"), _),
            (Marker::End("TYPES AND WIRE"), _),
            (Marker::Begin("EXAMPLES"), _),
            (Marker::End("EXAMPLES"), _)
        ]
    ) {
        return Ok(None);
    }
    let Some(ranges) = block_offsets(&markers) else {
        return Ok(None);
    };
    let [types, examples] = ranges.as_slice() else {
        return Ok(None);
    };
    let stripped = strip_lean_comments_and_literals(source)?;
    if !blocks_are_live(source, &stripped, &ranges)? {
        return Ok(None);
    }
    let gap = types.end..examples.start;
    let Some((end, _)) = line_offsets(&stripped[gap.clone()])
        .filter(|(_, line)| !line.trim().is_empty())
        .last()
        .filter(|(_, line)| line.trim() == "end")
    else {
        return Ok(None);
    };
    let end = gap.start + end;
    let line = stripped[end..gap.end].lines().next().unwrap_or_default();
    let closing = line
        .find("end")
        .ok_or("cannot locate the legacy mutual end")?
        + end;
    Ok(Some((
        &source[..types.start],
        &source[types.end..closing],
        &source[closing + "end".len()..examples.start],
        &source[examples.end..],
    )))
}

#[cfg(test)]
mod tests {
    use super::legacy_regions;

    #[test]
    fn legacy_regions_splits_valid_and_rejects_non_legacy_layouts() {
        let valid = "\
-- header
-- BEGIN GENERATED TYPES AND WIRE
structure S where x : Nat
-- END GENERATED TYPES AND WIRE
def f := 1
end
-- BEGIN GENERATED EXAMPLES
example : True := trivial
-- END GENERATED EXAMPLES
-- tail
";
        let regions = legacy_regions(valid)
            .expect("valid legacy")
            .expect("matched legacy");
        assert!(regions.0.contains("-- header"));
        assert!(regions.1.contains("def f := 1"));
        assert!(regions.3.contains("-- tail"));

        let missing_end = "\
-- BEGIN GENERATED TYPES AND WIRE
structure S where x : Nat
-- END GENERATED TYPES AND WIRE
def f := 1
-- BEGIN GENERATED EXAMPLES
example : True := trivial
-- END GENERATED EXAMPLES
";
        assert!(legacy_regions(missing_end).expect("no err").is_none());
        assert!(legacy_regions("-- plain file\n").expect("no err").is_none());
    }
}
