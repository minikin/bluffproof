use std::collections::{BTreeMap, BTreeSet};

use super::discovery::{TheoremDecl, scan_declarations, trivial_theorems};
use super::strip::{Piece, restore_escaped_idents, strip_lean};

pub(crate) fn bdd_rules(rules: &[String]) -> impl Iterator<Item = (usize, &str, String)> {
    let fallback = rules.is_empty().then_some("Spec invariant");
    rules
        .iter()
        .map(String::as_str)
        .chain(fallback)
        .enumerate()
        .map(|(index, title)| {
            let slug = crate::gherkin::slugify(title, '_');
            let slug = if slug.is_empty() { "invariant" } else { &slug };
            (index + 1, title, format!("rule_{}_{slug}", index + 1))
        })
}

/// The code, and each `-- Rule` line above another line by the offset of that line.
fn strip_bdd(source: &str) -> Result<(String, BTreeMap<usize, &str>), String> {
    let mut annotations = BTreeMap::new();
    // Whether only blanks stand before the piece on its line.
    let mut starts_line = true;
    let stripped = strip_lean(source, |piece, range, _| {
        let (start, end) = (range.start, range.end);
        let text = &source[range];
        if starts_line
            && piece == Piece::Comment
            && text.starts_with("-- Rule ")
            && end < source.len()
        {
            annotations.insert(end + 1, text.trim_end());
        }
        debug_assert!(start < end);
        let line = text.rsplit('\n').next().unwrap_or(text);
        starts_line = (starts_line || line.len() < text.len()) && line.trim().is_empty();
    })?;
    Ok((stripped, annotations))
}

pub(crate) fn bdd_theorem_rules(
    source: &str,
    module: &str,
    rules: &[String],
) -> Result<BTreeSet<usize>, String> {
    let (stripped, annotations) = strip_bdd(source)?;
    let decl_code = restore_escaped_idents(source, &stripped);
    let theorems = scan_declarations(&decl_code)?.theorems;
    Ok(matched_rules(&annotations, module, rules, &theorems)
        .into_keys()
        .collect())
}

/// The theorem that states each rule, by the number of the rule.
fn matched_rules(
    annotations: &BTreeMap<usize, &str>,
    module: &str,
    rules: &[String],
    theorems: &[TheoremDecl],
) -> BTreeMap<usize, String> {
    let prefix = format!("Specs.{module}.");
    let mut candidates = BTreeMap::<usize, BTreeSet<&str>>::new();
    for (index, title, name) in bdd_rules(rules) {
        let expected = format!("{prefix}{name}");
        let annotation = format!("-- Rule {index}: {title}");
        let matches = theorems
            .iter()
            .filter_map(|decl| {
                let previous = annotations.get(&decl.head_line).copied();
                (decl.name.starts_with(&prefix)
                    && (decl.name == expected || previous == Some(annotation.as_str())))
                .then_some(decl.name.as_str())
            })
            .collect();
        candidates.insert(index, matches);
    }
    let mut assigned = BTreeMap::new();
    for index in candidates.keys().copied() {
        assign_rule(index, &candidates, &mut assigned, &mut BTreeSet::new());
    }
    assigned
        .into_iter()
        .map(|(name, index)| (index, name.to_owned()))
        .collect()
}

fn assign_rule<'a>(
    index: usize,
    candidates: &BTreeMap<usize, BTreeSet<&'a str>>,
    assigned: &mut BTreeMap<&'a str, usize>,
    seen: &mut BTreeSet<&'a str>,
) -> bool {
    for &name in &candidates[&index] {
        if seen.insert(name)
            && assigned
                .get(name)
                .copied()
                .is_none_or(|other| assign_rule(other, candidates, assigned, seen))
        {
            assigned.insert(name, index);
            return true;
        }
    }
    false
}

pub(crate) fn require_bdd_rule_coverage(
    rules: &[String],
    matched: &BTreeSet<usize>,
) -> Result<(), String> {
    for (index, title, name) in bdd_rules(rules) {
        if !matched.contains(&index) {
            return Err(format!(
                "missing a distinct public theorem for Rule {index}: {title} (expected {name} or an immediately preceding rule annotation)"
            ));
        }
    }
    Ok(())
}

/// Fails unless each rule has a theorem of its own and no conclusion is trivial by its text.
/// Returns the theorems of the rules in the order of the feature.
pub(crate) fn check_bdd_theorems(
    source: &str,
    module: &str,
    rules: &[String],
) -> Result<Vec<String>, String> {
    let matched = rule_theorems(source, module, rules)?;
    if let Some(name) = trivial_theorems(source)?.first() {
        return Err(format!(
            "public theorem {name} has a tautological conclusion"
        ));
    }
    Ok(matched)
}

/// The theorem of each rule, in the order of the feature. Fails when a rule has none of its own.
pub(crate) fn rule_theorems(
    source: &str,
    module: &str,
    rules: &[String],
) -> Result<Vec<String>, String> {
    let (stripped, annotations) = strip_bdd(source)?;
    let decl_code = restore_escaped_idents(source, &stripped);
    let theorems = scan_declarations(&decl_code)?.theorems;
    let matched = matched_rules(&annotations, module, rules, &theorems);
    require_bdd_rule_coverage(rules, &matched.keys().copied().collect())?;
    Ok(matched.into_values().collect())
}
