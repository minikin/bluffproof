//! Recognizes a feature that was renamed, so that nobody deletes the proofs of its old module.

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::Path;

use super::FeatureSpec;
use super::compiler::{exists_or_symlink, spec_path};
use super::harness::{path_for_slug, scan_retired_harnesses};

/// How to move the module `stem`, whose text is `source`, to the one feature that has no module
/// yet and shares a rule or a scenario with it. `None` when no single feature does.
pub(super) fn advice(
    root: &Path,
    features: &[FeatureSpec],
    stem: &str,
    source: &str,
) -> Option<String> {
    let lines: BTreeSet<&str> = source.lines().collect();
    let shares = |feature: &&FeatureSpec| {
        let mut rules = (1..).zip(&feature.rules);
        let mut scenarios = feature.scenarios.iter();
        rules.any(|(nth, title)| lines.contains(format!("-- Rule {nth}: {title}").as_str()))
            || scenarios
                .any(|scenario| lines.contains(format!("-- Scenario: {}", scenario.title).as_str()))
    };
    let mut matching = features
        .iter()
        .filter(|feature| !exists_or_symlink(&spec_path(root, feature)))
        .filter(shares);
    let feature = matching.next().filter(|_| matching.next().is_none())?;
    let module = &feature.module;
    let slugs = features
        .iter()
        .map(|feature| feature.slug.as_str())
        .collect();
    let harnesses: Vec<_> = scan_retired_harnesses(root, &slugs)
        .unwrap_or_default()
        .into_iter()
        .filter(|harness| harness.module == stem)
        .collect();
    let relative = |path: &Path| {
        let path = path.strip_prefix(root).unwrap_or(path);
        path.display().to_string()
    };
    let file = feature.title_place().map(|(path, _)| path);
    let name = file.map_or_else(|| format!("the feature {:?}", feature.slug), relative);
    let mut text = format!(
        "formal/Specs/{stem}.lean has no feature, and {name} has its rules or scenarios but no module, so the feature looks renamed. Keep the old files: they hold your model and proofs."
    );
    // The path of an `OpenSpec` capability decides its name.
    if file.is_none_or(|path| path.file_name().is_none_or(|name| name != "spec.md"))
        && let Some(harness) = harnesses.first()
    {
        let _ = write!(
            text,
            "\nTo keep the old name, put `@slug({})` above the feature heading.",
            harness.slug
        );
    }
    let _ = write!(
        text,
        "\nTo use the new name, run:\n  mv formal/Specs/{stem}.lean formal/Specs/{module}.lean\n  rm formal/Specs/{stem}Check.lean"
    );
    for harness in &harnesses {
        let target = path_for_slug(root, &feature.slug, harness.language);
        let _ = write!(
            text,
            "\n  mv {} {}",
            relative(&harness.path),
            relative(&target)
        );
    }
    let _ = write!(
        text,
        "\nand replace `Specs.{stem}` with `Specs.{module}` in formal/Specs/{module}.lean.\nThen run `bluffproof compile`. Delete the old files only if the feature is really gone."
    );
    Some(text)
}
