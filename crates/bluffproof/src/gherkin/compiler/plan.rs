use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::ops::Range;
use std::path::{Path, PathBuf};

use super::super::{FeatureSpec, placeholder};
use super::CompileOptions;
use super::PlannedCompile;
use super::codegen::{render_examples, render_stub, render_types, render_wire};
use super::discovery::{SiblingIdentity, canonical_or_self, spec_module_exists};
use super::markers::{
    blocks_are_live, blocks_in_namespace, legacy_regions, model_and_blocks, out_of_sync, regions,
};
use super::routes::{
    CodeTokKind, DispatchArm, EvalWireAccess, HeaderImport, ReachableSpecs, SIGNED_TOKENS,
    SpecImport, SpecSource, SpecsEntry, UNSIGNED_TOKENS, code_subtokens,
    collect_pruning_reachability, declares_eval_wire_target, file_declares_symbol,
    lean_ident_segments, lean_name_parts, load_spec_sources, load_specs_entry, main_dispatch,
    parse_dispatch_arms, parse_header, parse_spec_module_path, parse_spec_module_segment,
    parse_specs_entry, rewrite_dispatch_input_binder, settle_input_binder, significant_lines,
    strip_comments_keep_idents, unrouted,
};
use super::tx::{exists_or_symlink, read_optional};
use crate::agents;
use crate::lean_audit::{
    bdd_rules, bdd_theorem_rules, canonical_lean_name, extract_theorems_and_examples,
    is_lean_keyword, lean_code_tokens_with_offsets, restore_escaped_idents,
    strip_lean_comments_and_literals,
};
use crate::verify::{
    DEFAULT_LEAN_TOOLCHAIN, EMPTY_LAKE_MANIFEST, InitLanguage, LAKEFILE_TEMPLATE,
    ORACLE_WIRE_TEMPLATE, render_dispatch_arm, render_main_lean_template, strip_numeric_prefix,
};

pub(super) fn spec_path_for(root: &Path, module: &str) -> PathBuf {
    root.join(format!("formal/Specs/{module}.lean"))
}

pub(super) fn check_path_for(root: &Path, module: &str) -> PathBuf {
    root.join(format!("formal/Specs/{module}Check.lean"))
}

pub(in crate::gherkin) fn spec_path(root: &Path, feature: &FeatureSpec) -> PathBuf {
    spec_path_for(root, &feature.module)
}

fn check_path(root: &Path, feature: &FeatureSpec) -> PathBuf {
    check_path_for(root, &feature.module)
}

/// Whether the model of a compiled module is still the one `compile` wrote, which knows only the
/// scenarios.
pub(crate) fn has_placeholder_model(source: &str) -> bool {
    model_and_blocks(source).is_some_and(|(model, [_, examples])| {
        placeholder::is_untouched_model(examples, &source[model])
    })
}

struct RetiredPlan {
    retired: Vec<super::super::harness::RetiredHarness>,
    migrated: BTreeMap<(usize, InitLanguage), usize>,
    removals: Vec<PathBuf>,
}

fn collect_retired_migrations(
    root: &Path,
    features: &[FeatureSpec],
    sibling_modules: &BTreeSet<String>,
    languages: &[InitLanguage],
    retired: &[super::super::harness::RetiredHarness],
) -> (BTreeMap<(usize, InitLanguage), usize>, BTreeSet<usize>) {
    let mut migrated = BTreeMap::new();
    let mut used_retired = BTreeSet::new();
    for (idx, feature) in features.iter().enumerate() {
        let mod_lower = feature.module.to_ascii_lowercase();
        if sibling_modules.contains(&mod_lower) {
            continue;
        }
        let mut feature_langs: BTreeSet<InitLanguage> = languages.iter().copied().collect();
        feature_langs.extend(
            retired
                .iter()
                .filter(|r| r.module.eq_ignore_ascii_case(&mod_lower))
                .map(|r| r.language),
        );
        for &language in &feature_langs {
            let dest = super::super::harness::path(root, feature, language);
            let matching: Vec<usize> = retired
                .iter()
                .enumerate()
                .filter(|(_, r)| {
                    r.language == language && r.module.eq_ignore_ascii_case(&mod_lower)
                })
                .map(|(r_idx, _)| r_idx)
                .collect();
            if let [only] = matching.as_slice() {
                if canonical_or_self(&retired[*only].path) == canonical_or_self(&dest) {
                    used_retired.insert(*only);
                } else if !exists_or_symlink(&dest) {
                    migrated.insert((idx, language), *only);
                    used_retired.insert(*only);
                }
            }
        }
    }
    (migrated, used_retired)
}

fn plan_retired_harnesses(
    root: &Path,
    features: &[FeatureSpec],
    siblings: &[SiblingIdentity],
    languages: &[InitLanguage],
) -> Result<RetiredPlan, String> {
    let active_slugs: BTreeSet<&str> = features
        .iter()
        .map(|feature| feature.slug.as_str())
        .chain(siblings.iter().map(|sibling| sibling.slug.as_str()))
        .collect();
    let sibling_modules: BTreeSet<String> = siblings
        .iter()
        .map(|sibling| sibling.module.to_ascii_lowercase())
        .collect();
    let retired = super::super::harness::scan_retired_harnesses(root, &active_slugs)?;
    let (migrated, used_retired) =
        collect_retired_migrations(root, features, &sibling_modules, languages, &retired);
    if let Some((_, orphan)) = retired
        .iter()
        .enumerate()
        .find(|(idx, _)| !used_retired.contains(idx))
    {
        return Err(super::super::harness::orphan_harness_error(root, orphan));
    }
    let removals = used_retired
        .into_iter()
        .filter_map(|idx| {
            let src = &retired[idx];
            let unchanged_dest = features.iter().any(|feature| {
                feature.module.eq_ignore_ascii_case(&src.module)
                    && canonical_or_self(&super::super::harness::path(root, feature, src.language))
                        == canonical_or_self(&src.path)
            });
            (!unchanged_dest).then(|| super::super::harness::files_of(root, src))
        })
        .flatten()
        .collect();
    Ok(RetiredPlan {
        retired,
        migrated,
        removals,
    })
}

struct FeatureHarnessCtx<'a> {
    root: &'a Path,
    sibling_modules: &'a BTreeSet<String>,
    languages: &'a [InitLanguage],
    retired_plan: &'a RetiredPlan,
    force_tests: bool,
}

fn plan_feature_harnesses(
    ctx: &FeatureHarnessCtx<'_>,
    idx: usize,
    feature: &FeatureSpec,
    files: &mut Vec<(PathBuf, String)>,
    metadata_from: &mut BTreeMap<PathBuf, PathBuf>,
) -> Result<(), String> {
    let mod_lower = feature.module.to_ascii_lowercase();
    let mut feature_langs: BTreeSet<InitLanguage> = ctx.languages.iter().copied().collect();
    feature_langs.extend(super::super::harness::existing_active_languages(
        ctx.root, feature,
    ));
    if !ctx.sibling_modules.contains(&mod_lower) {
        feature_langs.extend(
            ctx.retired_plan
                .retired
                .iter()
                .filter(|r| r.module.eq_ignore_ascii_case(&mod_lower))
                .map(|r| r.language),
        );
    }
    for &language in &feature_langs {
        let migrated = ctx
            .retired_plan
            .migrated
            .get(&(idx, language))
            .map(|&r_idx| &ctx.retired_plan.retired[r_idx]);
        let planned = super::super::harness::plan_with_fallback(
            ctx.root,
            feature,
            language,
            ctx.force_tests,
            migrated.map(|retired| retired.source.as_str()),
        )?;
        if let Some(retired) = migrated {
            metadata_from.insert(planned.0.clone(), retired.path.clone());
        }
        files.push(planned);
        if language == InitLanguage::Go {
            let previous = migrated.map(|retired| retired.slug.as_str());
            let adapter =
                super::super::go::plan_adapter(ctx.root, feature, previous, ctx.force_tests)?;
            metadata_from.extend(super::super::go::moved_adapter(
                ctx.root,
                adapter.as_ref(),
                previous,
            ));
            files.extend(adapter);
        }
    }
    Ok(())
}

pub(super) fn plan_compile_outputs(
    root: &Path,
    features: &[FeatureSpec],
    siblings: &[SiblingIdentity],
    languages: &[InitLanguage],
    opts: &CompileOptions,
) -> Result<PlannedCompile, String> {
    let mut files = plan_wire_project(root, features)?;
    let sibling_modules: BTreeSet<String> = siblings
        .iter()
        .map(|sibling| sibling.module.to_ascii_lowercase())
        .collect();
    let retired_plan = plan_retired_harnesses(root, features, siblings, languages)?;
    let mut metadata_from = BTreeMap::new();
    let ctx = FeatureHarnessCtx {
        root,
        sibling_modules: &sibling_modules,
        languages,
        retired_plan: &retired_plan,
        force_tests: opts.force_tests,
    };
    for (idx, feature) in features.iter().enumerate() {
        files.extend(plan_spec(root, feature)?);
        plan_feature_harnesses(&ctx, idx, feature, &mut files, &mut metadata_from)?;
    }
    let installation = (!opts.no_agents)
        .then(|| agents::plan_install(root))
        .transpose()?;
    Ok(PlannedCompile {
        files,
        removals: retired_plan.removals,
        installation,
        metadata_from,
    })
}

fn plan_spec(root: &Path, feature: &FeatureSpec) -> Result<[(PathBuf, String); 2], String> {
    let path = spec_path(root, feature);
    let source = match read_optional(&path)? {
        Some(existing) => updated_spec(&path, feature, &existing)?,
        None => new_spec(feature)?,
    };

    let stripped = strip_lean_comments_and_literals(&source)?;
    check_live_regions(&path, feature, &source, &stripped)?;
    let check = axiom_check(feature, &source, &stripped)?;
    let check_path = check_path(root, feature);
    // Preflight readability of any existing check file before returning planned writes.
    read_optional(&check_path)?;
    Ok([(path, source), (check_path, check)])
}

/// Fails unless Lean reads the generated regions of `source` as code of the feature's namespace.
fn check_live_regions(
    path: &Path,
    feature: &FeatureSpec,
    source: &str,
    stripped: &str,
) -> Result<(), String> {
    let positions = regions(source).ok_or_else(|| out_of_sync(path))?;
    if !blocks_are_live(source, stripped, &positions)?
        || !blocks_in_namespace(source, stripped, &feature.module)
    {
        return Err(format!(
            "{} has generated regions inside a Lean comment, literal, or unexpected scope",
            path.display()
        ));
    }
    Ok(())
}

/// The file that prints the axioms of every theorem in `source`.
fn axiom_check(feature: &FeatureSpec, source: &str, stripped: &str) -> Result<String, String> {
    let decl_code = restore_escaped_idents(source, stripped);
    let (theorems, _) = extract_theorems_and_examples(&decl_code)?;
    let mut check = format!("import Specs.{}\n\n", feature.module);
    for theorem in theorems {
        let _ = writeln!(check, "#print axioms {theorem}");
    }
    Ok(check)
}

/// `existing` with new generated regions, and with the model and proofs around them kept.
fn updated_spec(path: &Path, feature: &FeatureSpec, existing: &str) -> Result<String, String> {
    // The legacy layout has its own stub, which stays as it is.
    let mut old_examples = "";
    let (prefix, model, between, tail) = if let Some([types, wire, examples]) = regions(existing) {
        old_examples = &existing[examples.clone()];
        (
            &existing[..types.start],
            &existing[types.end..wire.start],
            &existing[wire.end..examples.start],
            &existing[examples.end..],
        )
    } else {
        legacy_regions(existing)?.ok_or_else(|| out_of_sync(path))?
    };
    let stub = placeholder::is_untouched_model(old_examples, model)
        .then(|| render_stub(feature))
        .transpose()?;
    let model = stub.as_deref().unwrap_or(model);
    let live = strip_lean_comments_and_literals(existing)?;
    let tail_start = existing.len() - tail.len();
    let tail = placeholder::drop_stale_stubs(feature, tail, &live[tail_start..]);
    let covered_by = format!("{}{tail}", &existing[..tail_start]);
    let tail = append_rules(feature, &tail, &covered_by)?;
    Ok(format!(
        "{prefix}{}{model}{}{between}{}{tail}",
        render_types(feature),
        render_wire(feature),
        render_examples(feature)?,
    ))
}

fn new_spec(feature: &FeatureSpec) -> Result<String, String> {
    let module = &feature.module;
    let prelude = format!(
        "import Lean.Data.Json\nimport Specs.OracleWire\n\nnamespace Specs.{module}\n\nopen Lean (FromJson Json ToJson)\n\n"
    );
    let tail = append_rules(feature, &format!("\nend Specs.{module}\n"), "")?;
    Ok(format!(
        "{prelude}{}{}{}{}{tail}",
        render_types(feature),
        render_stub(feature)?,
        render_wire(feature),
        render_examples(feature)?
    ))
}

fn append_rules(feature: &FeatureSpec, tail: &str, existing: &str) -> Result<String, String> {
    let covered = bdd_theorem_rules(existing, &feature.module, &feature.rules)?;
    let mut stubs = String::new();
    for (index, title, name) in bdd_rules(&feature.rules) {
        if covered.contains(&index) {
            continue;
        }
        let _ = write!(
            stubs,
            "\n{}",
            placeholder::rule_stub(feature, index, title, &name)
        );
    }
    if stubs.is_empty() {
        return Ok(tail.to_owned());
    }
    let end = format!("end Specs.{}", feature.module);
    let pos = tail
        .match_indices(&end)
        .filter(|(index, _)| {
            (*index == 0 || tail.as_bytes()[index - 1] == b'\n')
                && tail[*index..]
                    .lines()
                    .next()
                    .is_some_and(|line| line.trim_end() == end)
        })
        .last()
        .map(|(index, _)| index)
        .ok_or_else(|| format!("missing closing namespace for Specs.{}", feature.module))?;
    // The stubs bring their own blank line, so reuse the one before the closing `end`.
    let before = &tail[..pos];
    let before = if before.ends_with("\n\n") {
        &before[..before.len() - 1]
    } else {
        before
    };
    Ok(format!("{before}{stubs}\n{}", &tail[pos..]))
}

fn plan_formal_scaffolding(root: &Path) -> Result<Vec<(PathBuf, String)>, String> {
    let mut files = Vec::new();
    for (name, value) in [
        ("lean-toolchain", DEFAULT_LEAN_TOOLCHAIN),
        ("lakefile.toml", LAKEFILE_TEMPLATE),
        ("Specs/OracleWire.lean", ORACLE_WIRE_TEMPLATE),
    ] {
        let path = root.join("formal").join(name);
        match read_optional(&path)? {
            None => files.push((path, value.into())),
            Some(existing) if name != "lean-toolchain" && existing != value => {
                files.push((path, value.into()));
            }
            Some(_) => {}
        }
    }
    let manifest = root.join("formal/lake-manifest.json");
    match read_optional(&manifest)? {
        None => files.push((manifest, EMPTY_LAKE_MANIFEST.into())),
        Some(source) if !source.ends_with('\n') => files.push((manifest, format!("{source}\n"))),
        Some(_) => {}
    }
    Ok(files)
}

fn keep_existing_spec_import(
    imp: &HeaderImport,
    specs_root: &Path,
    active_specs: &BTreeSet<String>,
) -> bool {
    imp.spec.as_ref().is_some_and(|spec| {
        spec.fs_stem == "OracleWire"
            || active_specs.contains(&spec.fs_stem)
            || spec_module_exists(specs_root, &spec.fs_stem)
    })
}

fn plan_specs_entry_file(
    formal_dir: &Path,
    specs_root: &Path,
    features: &[FeatureSpec],
    active_specs: &BTreeSet<String>,
) -> Result<(PathBuf, String), String> {
    let entry = formal_dir.join("Specs.lean");
    let existing_specs = read_optional(&entry)?.unwrap_or_default();
    let stripped_specs = strip_lean_comments_and_literals(&existing_specs)?;
    let (_, existing_spec_imports, _) = parse_header(&existing_specs, &stripped_specs);
    let mut specs = String::from("import Specs.OracleWire\n");
    for imp in existing_spec_imports {
        if keep_existing_spec_import(&imp, specs_root, active_specs) {
            specs = add_import(&specs, &imp.render_plain())?;
        }
    }
    for feature in features {
        let module = &feature.module;
        specs = add_import(&specs, &format!("import Specs.{module}"))?;
        specs = add_import(&specs, &format!("import Specs.{module}Check"))?;
    }
    Ok((entry, specs))
}

const MIGRATION_DECL_KEYWORDS: [&str; 9] = [
    "def",
    "abbrev",
    "opaque",
    "theorem",
    "lemma",
    "structure",
    "inductive",
    "class",
    "axiom",
];

/// Canonical `Specs.<...>.<decl>` name an identifier refers to. Any reachable spec file may
/// declare it, because a namespace need not match the file that opens it.
pub(super) fn spec_symbol_ref(ident: &str) -> Option<String> {
    let parts = super::super::super::lean_audit::split_lean_dots(ident)?;
    let first = parts.first().copied()?;
    let tail = if super::super::super::lean_audit::parse_lean_ident_segment(first) == Some("_root_")
    {
        &parts[1..]
    } else {
        parts.as_slice()
    };
    if tail.len() < 3 || parse_spec_module_segment(tail[0]) != Some("Specs") {
        return None;
    }
    canonical_lean_name(&tail.join("."))
}

pub(super) fn find_blocking_import_all(
    imports: &[HeaderImport],
    specs_entry: Option<&SpecsEntry>,
    spec_stem: &str,
) -> String {
    imports
        .iter()
        .find(|imp| imp.has_all && imp.spec.as_ref().is_some_and(|s| s.fs_stem == spec_stem))
        .or_else(|| {
            specs_entry.and_then(|entry| {
                entry.imports.iter().find(|imp| {
                    imp.has_all && imp.spec.as_ref().is_some_and(|s| s.fs_stem == spec_stem)
                })
            })
        })
        .or_else(|| imports.iter().find(|imp| imp.has_all))
        .map_or_else(|| String::from("import all"), HeaderImport::render)
}

pub(super) fn symbol_accessible_with_reach(
    spec: &SpecSource,
    reachable: &ReachableSpecs,
    decl: &str,
) -> bool {
    if !reachable.visible.contains(&spec.fs_stem) {
        return false;
    }
    let access = if reachable.import_all.contains(&spec.fs_stem) {
        EvalWireAccess::ImportAll
    } else {
        EvalWireAccess::NormalImport {
            target_has_module: spec.has_module,
        }
    };
    file_declares_symbol(
        &spec.source,
        &spec.stripped,
        decl,
        &MIGRATION_DECL_KEYWORDS,
        true,
        access,
    )
}

fn check_module_import_all_migration(
    main_path: &Path,
    pruned: &str,
    specs_entry: Option<&SpecsEntry>,
    spec_sources: &[SpecSource],
    active_modules: &BTreeSet<String>,
) -> Result<(), String> {
    let stripped = strip_lean_comments_and_literals(pruned)?;
    let comments = strip_comments_keep_idents(pruned)?;
    let (preamble, imports, _) = parse_header(pruned, &stripped);
    if !preamble.has_module {
        return Ok(());
    }
    let reachable_with_all =
        collect_pruning_reachability(true, &imports, specs_entry, spec_sources)?;
    if reachable_with_all.import_all.is_empty() {
        return Ok(());
    }
    let plain_imports: Vec<HeaderImport> = imports
        .iter()
        .map(|imp| HeaderImport {
            modifiers: Vec::new(),
            has_all: false,
            ..imp.clone()
        })
        .collect();
    let reachable_after =
        collect_pruning_reachability(false, &plain_imports, specs_entry, spec_sources)?;
    let Some((arms, _)) = parse_dispatch_arms(pruned, &stripped, &comments) else {
        return Ok(());
    };
    let candidates: Vec<&SpecSource> = spec_sources
        .iter()
        .filter(|spec| {
            reachable_with_all.visible.contains(&spec.fs_stem)
                && spec.fs_stem != "OracleWire"
                && !active_modules.contains(&spec.fs_stem.to_ascii_lowercase())
        })
        .collect();
    for arm in arms {
        for tok in code_subtokens(&arm.rhs_code, 0) {
            let CodeTokKind::Word(w) = tok.kind else {
                continue;
            };
            // An unqualified name can be a root-namespace declaration that only `import all`
            // makes visible, so it is checked as well.
            for decl in lean_ident_segments(w).into_iter().filter_map(|ident| {
                spec_symbol_ref(ident).or_else(|| match lean_name_parts(ident).as_slice() {
                    [only] if !is_lean_keyword(only) => Some(only.clone()),
                    _ => None,
                })
            }) {
                let Some(spec) = candidates.iter().find(|spec| {
                    symbol_accessible_with_reach(spec, &reachable_with_all, &decl)
                        && !symbol_accessible_with_reach(spec, &reachable_after, &decl)
                }) else {
                    continue;
                };
                let blocking_import =
                    find_blocking_import_all(&imports, specs_entry, &spec.fs_stem);
                return Err(format!(
                    "cannot convert {} from Lean `module` mode while custom dispatch calls non-public {decl} unlocked by `{blocking_import}`; mark {decl} `public` first",
                    main_path.display()
                ));
            }
        }
    }
    Ok(())
}

/// The routes that stay: those of `features`, and what is left of each retired one.
fn active_routes<'f>(root: &Path, features: &'f [FeatureSpec]) -> Result<ActiveRoutes<'f>, String> {
    let slugs: BTreeSet<&str> = features
        .iter()
        .map(|feature| feature.slug.as_str())
        .collect();
    let retired = super::super::harness::scan_retired_harnesses(root, &slugs)?;
    Ok(ActiveRoutes {
        features,
        retired_slugs: retired.into_iter().map(|retired| retired.slug).collect(),
    })
}

/// `Main.lean` with a route for each of `features`, starting from what is there.
fn with_routes(
    mut source: Option<String>,
    features: &[FeatureSpec],
) -> Result<Option<String>, String> {
    for feature in features {
        let arm = dispatch_arm(feature);
        source = Some(match source {
            Some(existing) => insert_dispatch(&existing, &arm, feature)?,
            None => render_main_lean_template(&arm, &feature.module),
        });
    }
    Ok(source)
}

fn module_stems(features: &[FeatureSpec]) -> BTreeSet<String> {
    features
        .iter()
        .map(|feature| feature.module.to_ascii_lowercase())
        .collect()
}

/// The modules `Main.lean` uses, by their lowercase names.
fn wired_modules(features: &[FeatureSpec]) -> BTreeSet<String> {
    let mut modules = module_stems(features);
    modules.insert(String::from("oraclewire"));
    modules
}

/// The names of the modules `features` compile to.
fn module_pairs(features: &[FeatureSpec]) -> BTreeSet<String> {
    features
        .iter()
        .flat_map(|feature| [feature.module.clone(), format!("{}Check", feature.module)])
        .collect()
}

fn kept_or_existing_main(
    root: &Path,
    main: &Path,
    spec_sources: &[SpecSource],
    features: &[FeatureSpec],
) -> Result<Option<String>, String> {
    match read_optional(main)? {
        Some(existing) if is_generated_bdd_main(&existing)? => {
            Ok(Some(kept_main(root, &existing, spec_sources, features)?))
        }
        existing => Ok(existing),
    }
}

fn plan_wire_project(
    root: &Path,
    features: &[FeatureSpec],
) -> Result<Vec<(PathBuf, String)>, String> {
    let mut files = plan_formal_scaffolding(root)?;
    let formal_dir = root.join("formal");
    let specs_root = formal_dir.join("Specs");
    let spec_sources = load_spec_sources(&specs_root)?;
    let (specs_entry_path, specs_entry_content) =
        plan_specs_entry_file(&formal_dir, &specs_root, features, &module_pairs(features))?;
    let planned_specs_entry = parse_specs_entry(&specs_entry_content)?;
    files.push((specs_entry_path, specs_entry_content));
    let main = formal_dir.join("Main.lean");
    let kept = kept_or_existing_main(root, &main, &spec_sources, features)?;
    if let Some(source) = with_routes(kept, features)? {
        let wired = wired_modules(features);
        let rendered = render_dispatch(
            &source,
            &spec_sources,
            &planned_specs_entry,
            &wired,
            features,
        )
        .ok_or_else(|| unrouted(&main, &spec_sources, &wired))?;
        files.push((main, rendered));
    }
    Ok(files)
}

/// `Main.lean` as `compile` writes it, or `None` when `source` has no route for a feature.
fn render_dispatch(
    source: &str,
    spec_sources: &[SpecSource],
    specs_entry: &SpecsEntry,
    active_modules: &BTreeSet<String>,
    features: &[FeatureSpec],
) -> Option<String> {
    let dispatch = main_dispatch(source, spec_sources, Some(specs_entry), active_modules)?;
    Some(dispatch.covering(features)?.render())
}

/// What stays of a generated `Main.lean`: the routes in use, in an ordinary file.
fn kept_main(
    root: &Path,
    existing: &str,
    spec_sources: &[SpecSource],
    features: &[FeatureSpec],
) -> Result<String, String> {
    let formal_dir = root.join("formal");
    let specs_entry = load_specs_entry(&formal_dir)?;
    let pruned = prune_main_lean(
        existing,
        &module_stems(features),
        &formal_dir.join("Specs"),
        specs_entry.as_ref(),
        spec_sources,
        Some(&active_routes(root, features)?),
    )?;
    check_module_import_all_migration(
        &formal_dir.join("Main.lean"),
        &pruned,
        specs_entry.as_ref(),
        spec_sources,
        &wired_modules(features),
    )?;
    without_module_mode(&pruned)
}

/// A pruned `Main.lean` as an ordinary file, with a name for the input that the new routes use.
fn without_module_mode(pruned: &str) -> Result<String, String> {
    let downgraded = strip_module_mode_for_active_main(pruned)?;
    let stripped = strip_lean_comments_and_literals(&downgraded)?;
    Ok(rewrite_dispatch_input_binder(&downgraded, &stripped, true))
}

fn collect_module_mode_edits(
    source: &str,
    stripped: &str,
    preamble_end: usize,
    imports: Vec<HeaderImport>,
) -> Vec<(Range<usize>, String)> {
    let mut edits = Vec::new();
    if preamble_end > 0 {
        edits.push((0..preamble_end, String::new()));
    }
    let tokens = lean_code_tokens_with_offsets(source, stripped);
    for w in tokens.windows(3) {
        if w[0].2 == "public" && w[1].2 == "def" && w[2].2 == "main" {
            edits.push((w[0].0..w[1].0, String::new()));
            break;
        }
    }
    for imp in imports {
        if !imp.modifiers.is_empty() || imp.has_all {
            edits.push((imp.stmt_start..imp.mod_end, imp.render_plain()));
        }
    }
    edits
}

fn strip_module_mode_for_active_main(source: &str) -> Result<String, String> {
    let stripped = strip_lean_comments_and_literals(source)?;
    let (preamble, imports, _) = parse_header(source, &stripped);
    if !preamble.has_module && !preamble.has_prelude {
        return Ok(source.to_owned());
    }
    let edits = collect_module_mode_edits(source, &stripped, preamble.span_end, imports);
    Ok(apply_edits(source, edits))
}

/// Replaces each range of `source` with its text.
fn apply_edits(source: &str, mut edits: Vec<(Range<usize>, String)>) -> String {
    edits.sort_by_key(|(r, _)| r.start);
    let mut out = String::with_capacity(source.len());
    let mut cursor = 0;
    for (range, rep) in edits {
        if range.start > cursor {
            out.push_str(&source[cursor..range.start]);
        }
        out.push_str(&rep);
        cursor = cursor.max(range.end);
    }
    if cursor < source.len() {
        out.push_str(&source[cursor..]);
    }
    out
}

fn strip_byte_spans(source: &str, spans: &[Range<usize>]) -> String {
    let mut out = String::with_capacity(source.len());
    let mut cursor = 0;
    for span in spans {
        if span.start > cursor {
            out.push_str(&source[cursor..span.start]);
        }
        cursor = cursor.max(span.end);
    }
    if cursor < source.len() {
        out.push_str(&source[cursor..]);
    }
    out
}

fn plan_empty_specs_entry(
    formal_dir: &Path,
    specs_root: &Path,
    files: &mut Vec<(PathBuf, String)>,
    root_imports: &mut Vec<SpecImport>,
) -> Result<Option<SpecsEntry>, String> {
    let entry = formal_dir.join("Specs.lean");
    let Some(existing) = read_optional(&entry)? else {
        return Ok(None);
    };
    let pruned = prune_specs_imports(&existing, specs_root)?;
    let stripped = strip_lean_comments_and_literals(&pruned)?;
    let (preamble, imports, _) = parse_header(&pruned, &stripped);
    let specs_entry = SpecsEntry {
        has_module: preamble.has_module,
        imports: imports.clone(),
    };
    for imp in imports {
        if let Some(spec) = imp.spec {
            root_imports.push(spec);
        }
    }
    if pruned != existing {
        files.push((entry, pruned));
    }
    Ok(Some(specs_entry))
}

fn plan_empty_main(
    formal_dir: &Path,
    specs_root: &Path,
    root_specs_entry: Option<&SpecsEntry>,
    spec_sources: &[SpecSource],
    files: &mut Vec<(PathBuf, String)>,
    root_imports: &mut Vec<SpecImport>,
) -> Result<(), String> {
    let main = formal_dir.join("Main.lean");
    let Some(existing) = read_optional(&main)? else {
        return Ok(());
    };
    let main_next = if is_generated_bdd_main(&existing)? {
        let pruned = prune_main_lean(
            &existing,
            &BTreeSet::new(),
            specs_root,
            root_specs_entry,
            spec_sources,
            None,
        )?;
        settle_input_binder(&pruned)?
    } else {
        existing.clone()
    };
    let stripped = strip_lean_comments_and_literals(&main_next)?;
    let (_, imports, _) = parse_header(&main_next, &stripped);
    for imp in imports {
        if let Some(spec) = imp.spec {
            root_imports.push(spec);
        }
    }
    if main_next != existing {
        files.push((main, main_next));
    }
    Ok(())
}

fn needs_oracle_wire_file(
    root_imports: &[SpecImport],
    spec_sources: &[SpecSource],
    specs_root: &Path,
) -> bool {
    let reachable = reachable_for_pruning_specs(root_imports, spec_sources);
    let needed = reachable.contains("OracleWire")
        || spec_sources.iter().any(|spec| {
            spec.imports
                .iter()
                .any(|imp| imp.spec.as_ref().is_some_and(|s| s.fs_stem == "OracleWire"))
        });
    needed && !specs_root.join("OracleWire.lean").is_file()
}

pub(super) fn plan_empty_compile(
    root: &Path,
    active_slugs: &BTreeSet<&str>,
    opts: &CompileOptions,
) -> Result<PlannedCompile, String> {
    super::super::harness::check_no_orphan_harnesses(root, active_slugs)?;
    let formal_dir = root.join("formal");
    let specs_root = formal_dir.join("Specs");
    let spec_sources = load_spec_sources(&specs_root)?;
    let mut files = Vec::new();
    let mut root_imports = Vec::new();
    let root_specs_entry =
        plan_empty_specs_entry(&formal_dir, &specs_root, &mut files, &mut root_imports)?;
    plan_empty_main(
        &formal_dir,
        &specs_root,
        root_specs_entry.as_ref(),
        &spec_sources,
        &mut files,
        &mut root_imports,
    )?;
    if needs_oracle_wire_file(&root_imports, &spec_sources, &specs_root) {
        files.push((
            specs_root.join("OracleWire.lean"),
            ORACLE_WIRE_TEMPLATE.into(),
        ));
    }
    let installation = (!opts.no_agents)
        .then(|| agents::plan_install(root))
        .transpose()?;
    Ok(PlannedCompile {
        files,
        removals: Vec::new(),
        installation,
        metadata_from: BTreeMap::new(),
    })
}

fn reachable_for_pruning_specs(
    roots: &[SpecImport],
    spec_sources: &[SpecSource],
) -> BTreeSet<String> {
    let mut seen = BTreeSet::new();
    let mut queue: std::collections::VecDeque<String> =
        roots.iter().map(|imp| imp.fs_stem.clone()).collect();
    while let Some(stem) = queue.pop_front() {
        if !seen.insert(stem.clone()) {
            continue;
        }
        if let Some(spec) = super::routes::find_spec_source(spec_sources, &stem) {
            for imp in &spec.imports {
                if let Some(target) = &imp.spec
                    && !seen.contains(&target.fs_stem)
                {
                    queue.push_back(target.fs_stem.clone());
                }
            }
        }
    }
    seen
}

fn prune_specs_imports(existing: &str, specs_root: &Path) -> Result<String, String> {
    let stripped = strip_lean_comments_and_literals(existing)?;
    let (_, imports, _) = parse_header(existing, &stripped);
    let drop: Vec<_> = imports
        .into_iter()
        .filter(|imp| {
            imp.spec.as_ref().is_some_and(|spec| {
                spec.fs_stem != "OracleWire" && !spec_module_exists(specs_root, &spec.fs_stem)
            })
        })
        .map(|imp| imp.span)
        .collect();
    Ok(strip_byte_spans(existing, &drop))
}

pub(super) fn empty_generated_main_lean() -> String {
    render_main_lean_template("__ARM__", "__MOD__")
        .replace("import Specs.__MOD__\n", "")
        .replace("(inputJson : Json)", "(_inputJson : Json)")
        .replace("  __ARM__\n", "")
}

fn empty_generated_main_body() -> Result<String, String> {
    let template = empty_generated_main_lean();
    let stripped = strip_lean_comments_and_literals(&template)?;
    let (_, _, after_imports) = parse_header(&template, &stripped);
    Ok(template[after_imports..].replace("(_inputJson : Json)", "(inputJson : Json)"))
}

/// Whether the imports are those of a generated `Main.lean`: Lean's JSON, and the wire module or
/// the entry that imports it, with any specs and nothing else.
fn has_generated_imports(imports: &[HeaderImport]) -> bool {
    const JSON: &str = "Lean.Data.Json";
    let is_wire = |import: &HeaderImport| match &import.spec {
        Some(spec) => spec.fs_stem == "OracleWire",
        None => import.is_root_specs,
    };
    imports
        .iter()
        .all(|import| import.spec.is_some() || import.module_path == JSON || import.is_root_specs)
        && imports.iter().any(is_wire)
        && imports
            .iter()
            .any(|import| import.spec.is_none() && import.module_path == JSON)
}

pub(super) fn is_generated_bdd_main(existing: &str) -> Result<bool, String> {
    let stripped_all = strip_lean_comments_and_literals(existing)?;
    let comments_only = strip_comments_keep_idents(existing)?;
    let (preamble, imports, _) = parse_header(existing, &stripped_all);
    if !has_generated_imports(&imports) {
        return Ok(false);
    }
    let mut drop_spans: Vec<Range<usize>> = Vec::new();
    if preamble.span_end > 0 {
        drop_spans.push(0..preamble.span_end);
    }
    drop_spans.extend(imports.into_iter().map(|import| import.span));
    if let Some((arms, _)) = parse_dispatch_arms(existing, &stripped_all, &comments_only) {
        drop_spans.extend(
            arms.into_iter()
                .filter(|a| !a.imps.is_empty())
                .map(|a| a.span),
        );
    }
    drop_spans.sort_by_key(|r| r.start);
    let remainder = strip_byte_spans(existing, &drop_spans);
    let rem_stripped = strip_lean_comments_and_literals(&remainder)?;
    let remainder_rewritten = rewrite_dispatch_input_binder(&remainder, &rem_stripped, true);
    let mut remainder_stripped = strip_comments_keep_idents(&remainder_rewritten)?;
    if preamble.has_module {
        remainder_stripped = remainder_stripped.replace("public def main", "def main");
    }
    let skeleton = empty_generated_main_body()?;
    Ok(significant_lines(&remainder_stripped)
        .map(str::trim)
        .map(|line| {
            if line == SIGNED_TOKENS.trim() {
                UNSIGNED_TOKENS.trim()
            } else {
                line
            }
        })
        .eq(significant_lines(&skeleton).map(str::trim)))
}

/// The active features and the slugs of the harnesses this compile retires.
struct ActiveRoutes<'a> {
    features: &'a [FeatureSpec],
    retired_slugs: BTreeSet<String>,
}

impl ActiveRoutes<'_> {
    fn owns(&self, route: &str) -> bool {
        self.features
            .iter()
            .any(|f| f.slug == route || strip_numeric_prefix(&f.slug) == route)
    }

    /// A generated arm for an active feature's module is replaced only when every route it
    /// serves stays served or belonged to a retired harness. A renumbered alias someone kept on
    /// purpose is never dropped.
    fn replaces(&self, arm: &DispatchArm) -> bool {
        !self.features.iter().any(|f| arm.matches_feature(f))
            && self.features.iter().any(|f| {
                arm.has_generated_route_shape(f)
                    && arm.routes.iter().all(|route| {
                        *route == f.slug
                            || route == strip_numeric_prefix(&f.slug)
                            || self.retired_slugs.contains(route)
                    })
            })
    }
}

struct PruneMainCtx<'a> {
    existing: &'a str,
    stripped: &'a str,
    keep_stems: &'a BTreeSet<String>,
    specs_root: &'a Path,
    spec_sources: &'a [SpecSource],
    reachable: &'a ReachableSpecs,
    active: Option<&'a ActiveRoutes<'a>>,
}

fn should_prune_arm(arm: &DispatchArm, ctx: &PruneMainCtx<'_>) -> bool {
    if ctx.active.is_some_and(|active| active.replaces(arm)) {
        return true;
    }
    // Only a generated arm whose spec module is gone and whose routes no active feature
    // owns is retired. A custom arm is never pruned: its target may be reached through
    // imports this scan cannot follow.
    arm.imps.len() == 1
        && arm.is_canonical_for_module(&arm.imps[0].fs_stem)
        && !ctx
            .active
            .is_some_and(|active| arm.routes.iter().any(|r| active.owns(r)))
        && arm.imps.iter().all(|target| {
            target.fs_stem != "OracleWire"
                && !ctx
                    .keep_stems
                    .contains(&target.fs_stem.to_ascii_lowercase())
                && !spec_module_exists(ctx.specs_root, &target.fs_stem)
                && !declares_eval_wire_target(
                    ctx.spec_sources,
                    ctx.reachable,
                    ctx.keep_stems,
                    target,
                    Some((ctx.existing, ctx.stripped)),
                )
        })
}

fn prune_main_lean(
    existing: &str,
    keep_stems: &BTreeSet<String>,
    specs_root: &Path,
    specs_entry: Option<&SpecsEntry>,
    spec_sources: &[SpecSource],
    active: Option<&ActiveRoutes<'_>>,
) -> Result<String, String> {
    let stripped = strip_lean_comments_and_literals(existing)?;
    let comments_only = strip_comments_keep_idents(existing)?;
    let (preamble, header_imports, _) = parse_header(existing, &stripped);
    let mut drop_spans = Vec::new();
    let mut kept_imports = Vec::new();
    for imp in header_imports {
        let should_drop = imp.spec.as_ref().is_some_and(|spec| {
            spec.fs_stem != "OracleWire"
                && !keep_stems.contains(&spec.fs_stem.to_ascii_lowercase())
                && !spec_module_exists(specs_root, &spec.fs_stem)
        });
        if should_drop {
            drop_spans.push(imp.span);
        } else {
            kept_imports.push(imp);
        }
    }
    let reachable = collect_pruning_reachability(
        preamble.has_module,
        &kept_imports,
        specs_entry,
        spec_sources,
    )?;
    if let Some((arms, _)) = parse_dispatch_arms(existing, &stripped, &comments_only) {
        let ctx = PruneMainCtx {
            existing,
            stripped: &stripped,
            keep_stems,
            specs_root,
            spec_sources,
            reachable: &reachable,
            active,
        };
        for arm in arms {
            if should_prune_arm(&arm, &ctx) {
                drop_spans.push(arm.span);
            }
        }
    }
    drop_spans.sort_by_key(|r| r.start);
    Ok(strip_byte_spans(existing, &drop_spans))
}

fn dispatch_arm(feature: &FeatureSpec) -> String {
    render_dispatch_arm(
        &feature.slug,
        strip_numeric_prefix(&feature.slug),
        &feature.module,
    )
}

fn insert_dispatch(existing: &str, arm: &str, feature: &FeatureSpec) -> Result<String, String> {
    let module = &feature.module;
    let mut source = add_import(existing, &format!("import Specs.{module}"))?;
    let stripped_all = strip_lean_comments_and_literals(&source)?;
    let comments_only = strip_comments_keep_idents(&source)?;
    let (arms, other_offset) = parse_dispatch_arms(&source, &stripped_all, &comments_only)
        .ok_or_else(|| out_of_sync(Path::new("formal/Main.lean")))?;
    let want_routes = [feature.slug.as_str(), strip_numeric_prefix(&feature.slug)];
    for existing_arm in &arms {
        if existing_arm.matches_feature(feature) {
            return Ok(source);
        }
        if want_routes
            .iter()
            .any(|route| existing_arm.routes.iter().any(|r| r == route))
        {
            return Err(format!(
                "formal/Main.lean already uses a route for {:?}",
                feature.slug
            ));
        }
    }
    let insert_at = source[..other_offset].rfind('\n').map_or(0, |p| p + 1);
    source.insert_str(insert_at, &format!("  {arm}\n"));
    Ok(source)
}

fn add_import(source: &str, import: &str) -> Result<String, String> {
    let stripped = strip_lean_comments_and_literals(source)?;
    let (_, imports, after_imports) = parse_header(source, &stripped);
    let wanted = import
        .trim()
        .strip_prefix("import ")
        .and_then(parse_spec_module_path);
    if imports.iter().any(|imp| match (&imp.spec, &wanted) {
        (Some(a), Some(b)) => a.canonical_key == b.canonical_key,
        _ => imp.render() == import.trim(),
    }) {
        return Ok(source.to_owned());
    }
    let separator = if after_imports != 0 && !source[..after_imports].ends_with('\n') {
        "\n"
    } else {
        ""
    };
    Ok(format!(
        "{}{separator}{import}\n{}",
        &source[..after_imports],
        &source[after_imports..]
    ))
}
