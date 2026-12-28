use std::collections::BTreeSet;
use std::fs;
use std::ops::Range;
use std::path::{Path, PathBuf};

use super::super::FeatureSpec;
use super::codegen::{render_examples, render_types, render_wire};
use super::discovery::{lean_files_in_dir, read, spec_module_exists, specs_module_file};
use super::markers::{blocks_are_live, blocks_in_namespace, out_of_sync, regions};
use super::plan::{empty_generated_main_lean, is_generated_bdd_main, spec_path};
use super::tx::read_optional;
use crate::lean_audit::{
    canonical_lean_ident_segment, canonical_lean_name, extract_theorems_and_examples,
    format_spec_module_name, is_lean_id_first, is_lean_id_rest, is_lean_keyword,
    lean_code_tokens_with_offsets, line_offsets, parse_lean_ident_segment, restore_escaped_idents,
    runtime_initializer, split_lean_dots, strip_lean_comments, strip_lean_comments_and_literals,
    strip_lean_decl_suffix,
};
use crate::verify::{LAKEFILE_TEMPLATE, ORACLE_WIRE_TEMPLATE, is_valid_slug, strip_numeric_prefix};

pub(super) struct SpecsEntry {
    pub(super) has_module: bool,
    pub(super) imports: Vec<HeaderImport>,
}

pub(super) struct SpecSource {
    pub(super) fs_stem: String,
    pub(super) source: String,
    pub(super) stripped: String,
    pub(super) has_module: bool,
    pub(super) imports: Vec<HeaderImport>,
}

pub(super) struct ReachableSpecs {
    pub(super) all: BTreeSet<String>,
    pub(super) visible: BTreeSet<String>,
    pub(super) import_all: BTreeSet<String>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum EvalWireAccess {
    LocalMain,
    NormalImport { target_has_module: bool },
    ImportAll,
}

fn parse_specs_entry_inner(source: &str) -> Result<SpecsEntry, String> {
    let stripped = strip_lean_comments_and_literals(source)?;
    let (preamble, imports, _) = parse_header(source, &stripped);
    Ok(SpecsEntry {
        has_module: preamble.has_module,
        imports,
    })
}

pub(super) fn parse_specs_entry(source: &str) -> Result<SpecsEntry, String> {
    parse_specs_entry_inner(source)
}

pub(super) fn load_specs_entry(formal_dir: &Path) -> Result<Option<SpecsEntry>, String> {
    let path = formal_dir.join("Specs.lean");
    let Some(source) = read_optional(&path)? else {
        return Ok(None);
    };
    Ok(Some(parse_specs_entry_inner(&source)?))
}

pub(super) fn load_spec_sources(specs_root: &Path) -> Result<Vec<SpecSource>, String> {
    lean_files_in_dir(specs_root)?
        .into_iter()
        .map(|path| {
            let fs_stem = path
                .strip_prefix(specs_root)
                .ok()
                .and_then(|rel| {
                    rel.to_string_lossy()
                        .replace('\\', "/")
                        .strip_suffix(".lean")
                        .map(str::to_owned)
                })
                .unwrap_or_default();
            let source = read(&path)?;
            let stripped = strip_lean_comments_and_literals(&source)?;
            let (preamble, imports, _) = parse_header(&source, &stripped);
            Ok(SpecSource {
                fs_stem,
                source,
                stripped,
                has_module: preamble.has_module,
                imports,
            })
        })
        .collect()
}

pub(super) fn find_spec_source<'a>(
    spec_sources: &'a [SpecSource],
    stem: &str,
) -> Option<&'a SpecSource> {
    spec_sources.iter().find(|s| s.fs_stem == stem)
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum GraphNode {
    RootSpecs,
    Spec(String),
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum AccessLevel {
    Visible,
    ImportAll,
}

impl AccessLevel {
    const fn of(import_all: bool) -> Self {
        if import_all {
            Self::ImportAll
        } else {
            Self::Visible
        }
    }
}

fn push_graph_node(
    seen: &mut BTreeSet<GraphNode>,
    queue: &mut std::collections::VecDeque<GraphNode>,
    node: GraphNode,
) {
    if seen.insert(node.clone()) {
        queue.push_back(node);
    }
}

fn upgrade_access(
    access: &mut std::collections::BTreeMap<GraphNode, AccessLevel>,
    queue: &mut std::collections::VecDeque<(GraphNode, AccessLevel)>,
    node: GraphNode,
    level: AccessLevel,
) {
    if access.get(&node).is_none_or(|&prev| level > prev) {
        access.insert(node.clone(), level);
        queue.push_back((node, level));
    }
}

struct RootReachCtx<'a> {
    spec_sources: &'a [SpecSource],
    specs_entry: Option<&'a SpecsEntry>,
    bypass_missing_stems: &'a BTreeSet<String>,
    err_path: &'a Path,
}

fn validate_import_modifiers(
    caller_has_module: bool,
    imp: &HeaderImport,
    err_path: &Path,
) -> Result<(), String> {
    if !caller_has_module {
        if !imp.modifiers.is_empty() || imp.has_all {
            return Err(out_of_sync(err_path));
        }
        return Ok(());
    }
    let mods: Vec<&str> = imp.modifiers.iter().map(String::as_str).collect();
    let valid_order = matches!(
        mods.as_slice(),
        [] | ["public" | "meta"] | ["public", "meta"]
    );
    if !valid_order || (imp.is_public() && imp.has_all) {
        return Err(out_of_sync(err_path));
    }
    Ok(())
}

fn check_single_import(
    caller_has_module: bool,
    imp: &HeaderImport,
    ctx: &RootReachCtx<'_>,
) -> Result<(), String> {
    validate_import_modifiers(caller_has_module, imp, ctx.err_path)?;
    if imp.is_root_specs {
        let Some(entry) = ctx.specs_entry else {
            return Err(out_of_sync(ctx.err_path));
        };
        if caller_has_module && !entry.has_module {
            return Err(out_of_sync(ctx.err_path));
        }
        return Ok(());
    }
    let Some(spec) = &imp.spec else {
        return Ok(());
    };
    if let Some(target) = find_spec_source(ctx.spec_sources, &spec.fs_stem) {
        if caller_has_module && !target.has_module {
            return Err(out_of_sync(ctx.err_path));
        }
    } else if !ctx
        .bypass_missing_stems
        .contains(&spec.fs_stem.to_ascii_lowercase())
    {
        return Err(out_of_sync(ctx.err_path));
    }
    Ok(())
}

/// Refuses an import of the spec `stem` that Lean refuses because of the line `module`. `compile`
/// leaves the imports of a spec alone, so running it again would not help.
fn check_module_mode(
    stem: &str,
    has_module: bool,
    imp: &HeaderImport,
    spec_sources: &[SpecSource],
    entry: &Path,
) -> Result<(), String> {
    let path = || spec_file_beside(entry, stem);
    if !has_module && (!imp.modifiers.is_empty() || imp.has_all) {
        return Err(format!(
            "{} imports {} with `public`, `meta` or `all`, which only a file that starts with `module` can do. Write `import {}`. Then run `bluffproof compile` again.",
            path().display(),
            imp.module_path,
            imp.module_path
        ));
    }
    let target = || find_spec_source(spec_sources, &imp.spec.as_ref()?.fs_stem);
    if has_module && target().is_some_and(|target| !target.has_module) {
        return Err(format!(
            "{} starts with `module` but imports {}, which does not, and Lean refuses that. {NO_MODULE_MODE}",
            path().display(),
            imp.module_path
        ));
    }
    Ok(())
}

const NO_MODULE_MODE: &str = "Remove the line `module`, and `public`, `meta` and `all` from the imports. Then run `bluffproof compile` again.";

/// The file of the spec `stem`, given `Main.lean` or `Specs.lean`.
fn spec_file_beside(entry: &Path, stem: &str) -> PathBuf {
    entry.with_file_name("Specs").join(format!("{stem}.lean"))
}

fn node_edges<'a>(
    node: &GraphNode,
    specs_entry: Option<&'a SpecsEntry>,
    spec_sources: &'a [SpecSource],
) -> Option<(bool, &'a [HeaderImport])> {
    match node {
        GraphNode::RootSpecs => {
            specs_entry.map(|entry| (entry.has_module, entry.imports.as_slice()))
        }
        GraphNode::Spec(stem) => find_spec_source(spec_sources, stem)
            .map(|spec| (spec.has_module, spec.imports.as_slice())),
    }
}

fn import_graph_node(imp: &HeaderImport) -> Option<GraphNode> {
    if imp.is_root_specs {
        Some(GraphNode::RootSpecs)
    } else {
        imp.spec
            .as_ref()
            .map(|spec| GraphNode::Spec(spec.fs_stem.clone()))
    }
}

/// Checks the import `child` of `node`, which an entrypoint reaches.
fn check_nested_import(
    node: &GraphNode,
    node_has_module: bool,
    child: &HeaderImport,
    spec_sources: &[SpecSource],
    ctx: &RootReachCtx<'_>,
) -> Result<(), String> {
    if let GraphNode::Spec(stem) = node {
        check_module_mode(stem, node_has_module, child, spec_sources, ctx.err_path)?;
    }
    check_single_import(node_has_module, child, ctx)
}

/// Follows the imports of the modules in `queue` and notes in `access` what the root can see.
fn spread_access(
    root_has_module: bool,
    specs_entry: Option<&SpecsEntry>,
    spec_sources: &[SpecSource],
    access: &mut std::collections::BTreeMap<GraphNode, AccessLevel>,
    queue: &mut std::collections::VecDeque<(GraphNode, AccessLevel)>,
) {
    while let Some((node, cur_level)) = queue.pop_front() {
        if access.get(&node) > Some(&cur_level) {
            continue;
        }
        let Some((node_has_module, imports)) = node_edges(&node, specs_entry, spec_sources) else {
            continue;
        };
        for child in imports {
            // Without `module` at the root every transitive import is in scope, `meta` included.
            if root_has_module && child.is_meta() {
                continue;
            }
            let Some(child_node) = import_graph_node(child) else {
                continue;
            };
            if !root_has_module || !node_has_module || child.is_public() {
                upgrade_access(access, queue, child_node, AccessLevel::Visible);
            } else if cur_level == AccessLevel::ImportAll {
                upgrade_access(access, queue, child_node, AccessLevel::of(child.has_all));
            }
        }
    }
}

impl ReachableSpecs {
    fn record(&mut self, access: std::collections::BTreeMap<GraphNode, AccessLevel>) {
        for (node, level) in access {
            if let GraphNode::Spec(stem) = node {
                if level == AccessLevel::ImportAll {
                    self.import_all.insert(stem.clone());
                }
                self.visible.insert(stem);
            }
        }
    }
}

struct ReachabilityQueues {
    seen_all: BTreeSet<GraphNode>,
    all_queue: std::collections::VecDeque<GraphNode>,
    access: std::collections::BTreeMap<GraphNode, AccessLevel>,
    vis_queue: std::collections::VecDeque<(GraphNode, AccessLevel)>,
}

fn seed_reachability(
    root_has_module: bool,
    roots: &[HeaderImport],
    strict: Option<&RootReachCtx<'_>>,
) -> Result<ReachabilityQueues, String> {
    let mut seen_all = BTreeSet::new();
    let mut all_queue = std::collections::VecDeque::new();
    let mut access = std::collections::BTreeMap::new();
    let mut vis_queue = std::collections::VecDeque::new();
    for imp in roots {
        if let Some(ctx) = strict {
            check_single_import(root_has_module, imp, ctx)?;
        }
        if let Some(node) = import_graph_node(imp) {
            push_graph_node(&mut seen_all, &mut all_queue, node.clone());
            if !imp.is_meta() {
                let level = AccessLevel::of(root_has_module && imp.has_all);
                upgrade_access(&mut access, &mut vis_queue, node, level);
            }
        }
    }
    Ok(ReachabilityQueues {
        seen_all,
        all_queue,
        access,
        vis_queue,
    })
}

fn expand_all_reachable(
    seen_all: &mut BTreeSet<GraphNode>,
    all_queue: &mut std::collections::VecDeque<GraphNode>,
    specs_entry: Option<&SpecsEntry>,
    spec_sources: &[SpecSource],
    strict: Option<&RootReachCtx<'_>>,
) -> Result<BTreeSet<String>, String> {
    let mut all = BTreeSet::new();
    while let Some(node) = all_queue.pop_front() {
        if let GraphNode::Spec(stem) = &node {
            all.insert(stem.clone());
        }
        let Some((node_has_module, imports)) = node_edges(&node, specs_entry, spec_sources) else {
            continue;
        };
        for child in imports {
            if let Some(ctx) = strict {
                check_nested_import(&node, node_has_module, child, spec_sources, ctx)?;
            }
            if let Some(target) = import_graph_node(child) {
                push_graph_node(seen_all, all_queue, target);
            }
        }
    }
    Ok(all)
}

fn collect_reachability(
    root_has_module: bool,
    roots: &[HeaderImport],
    specs_entry: Option<&SpecsEntry>,
    spec_sources: &[SpecSource],
    strict: Option<&RootReachCtx<'_>>,
) -> Result<ReachableSpecs, String> {
    let mut queues = seed_reachability(root_has_module, roots, strict)?;
    let all = expand_all_reachable(
        &mut queues.seen_all,
        &mut queues.all_queue,
        specs_entry,
        spec_sources,
        strict,
    )?;
    spread_access(
        root_has_module,
        specs_entry,
        spec_sources,
        &mut queues.access,
        &mut queues.vis_queue,
    );
    let mut reachable = ReachableSpecs {
        all,
        visible: BTreeSet::new(),
        import_all: BTreeSet::new(),
    };
    reachable.record(queues.access);
    Ok(reachable)
}

fn validate_and_collect_reachable(
    root_has_module: bool,
    roots: &[HeaderImport],
    specs_entry: Option<&SpecsEntry>,
    spec_sources: &[SpecSource],
    bypass_missing_stems: &BTreeSet<String>,
    err_path: &Path,
) -> Result<ReachableSpecs, String> {
    let ctx = RootReachCtx {
        spec_sources,
        specs_entry,
        bypass_missing_stems,
        err_path,
    };
    collect_reachability(
        root_has_module,
        roots,
        specs_entry,
        spec_sources,
        Some(&ctx),
    )
}

pub(super) fn collect_pruning_reachability(
    root_has_module: bool,
    roots: &[HeaderImport],
    specs_entry: Option<&SpecsEntry>,
    spec_sources: &[SpecSource],
) -> Result<ReachableSpecs, String> {
    collect_reachability(root_has_module, roots, specs_entry, spec_sources, None)
}

fn check_zero_feature_bdd_main(main_raw: &str, main_code: &str, main: &Path) -> Result<(), String> {
    let comments_only = strip_comments_keep_idents(main_raw)?;
    let (arms, _) = parse_dispatch_arms(main_raw, main_code, &comments_only)
        .ok_or_else(|| out_of_sync(main))?;
    let (_, has_underscore) =
        dispatch_input_binder_span(main_raw, main_code).ok_or_else(|| out_of_sync(main))?;
    // Matches `settle_input_binder`: Lake itself rejects an `_inputJson` that is used.
    if !has_underscore && !arms.iter().any(|arm| arm.uses_input_json) {
        return Err(out_of_sync(main));
    }
    let mut routes = BTreeSet::new();
    for arm in &arms {
        for route in &arm.routes {
            if !routes.insert(route) {
                return Err(out_of_sync(main));
            }
        }
    }
    Ok(())
}

/// Every spec import of an entrypoint must resolve in formal/Specs. A module that `compile` kept
/// because it lives under another source directory gets its own error, since running `compile`
/// again cannot fix it.
fn check_import_sources(
    specs_root: &Path,
    path: &Path,
    imports: impl IntoIterator<Item = SpecImport>,
) -> Result<(), String> {
    for imp in imports {
        if specs_module_file(specs_root, &imp.fs_stem).is_file() {
            continue;
        }
        if spec_module_exists(specs_root, &imp.fs_stem) {
            return Err(format!(
                "{} imports {}, whose source is outside formal/Specs. Bluffproof reads spec modules only from formal/Specs.",
                path.display(),
                format_spec_module_name(&imp.fs_stem)
            ));
        }
        return Err(out_of_sync(path));
    }
    Ok(())
}

fn check_main_dispatch_or_zero(
    main: &Path,
    main_raw: &str,
    main_code: &str,
    specs_root: &Path,
    spec_sources: &[SpecSource],
    specs_entry: Option<&SpecsEntry>,
    modules: &BTreeSet<String>,
) -> Result<(), String> {
    if !modules.is_empty() {
        check_main_routes(
            main,
            main_raw,
            specs_root,
            spec_sources,
            specs_entry,
            modules,
        )
    } else if is_generated_bdd_main(main_raw)? {
        check_zero_feature_bdd_main(main_raw, main_code, main)
    } else {
        Ok(())
    }
}

fn check_main_imports(
    main: &Path,
    specs_root: &Path,
    spec_sources: &[SpecSource],
    specs_entry: Option<&SpecsEntry>,
    modules: &BTreeSet<String>,
) -> Result<(), String> {
    let Some(main_raw) = read_optional(main)? else {
        return Ok(());
    };
    let main_code = strip_lean_comments_and_literals(&main_raw)?;
    check_import_sources(
        specs_root,
        main,
        collect_spec_imports(&main_raw, &main_code),
    )?;
    let (preamble, main_imps, _) = parse_header(&main_raw, &main_code);
    let reachable = validate_and_collect_reachable(
        preamble.has_module,
        &main_imps,
        specs_entry,
        spec_sources,
        &BTreeSet::new(),
        main,
    )?;
    check_oracle_wire_file(specs_root, &reachable.all)?;
    check_eval_wire_refs(
        &main_raw,
        &main_code,
        spec_sources,
        &reachable,
        modules,
        main,
    )?;
    check_main_dispatch_or_zero(
        main,
        &main_raw,
        &main_code,
        specs_root,
        spec_sources,
        specs_entry,
        modules,
    )
}

/// Fails when `OracleWire` is reached and its file is missing.
fn check_oracle_wire_file(specs_root: &Path, reachable: &BTreeSet<String>) -> Result<(), String> {
    let file = specs_root.join("OracleWire.lean");
    if reachable.contains("OracleWire") && !file.is_file() {
        return Err(out_of_sync(&file));
    }
    Ok(())
}

/// Fails unless `main` routes every module to a spec whose file is there.
fn check_main_routes(
    main: &Path,
    main_raw: &str,
    specs_root: &Path,
    spec_sources: &[SpecSource],
    specs_entry: Option<&SpecsEntry>,
    modules: &BTreeSet<String>,
) -> Result<(), String> {
    let dispatch = main_dispatch(main_raw, spec_sources, specs_entry, modules)
        .ok_or_else(|| unrouted(main, spec_sources, modules))?;
    if dispatch
        .spec_imports
        .iter()
        .filter_map(|imp| imp.spec.as_ref())
        .any(|spec| !specs_module_file(specs_root, &spec.fs_stem).is_file())
    {
        return Err(out_of_sync(main));
    }
    Ok(())
}

fn check_specs_root_entry(
    specs: &Path,
    specs_root: &Path,
    spec_sources: &[SpecSource],
    specs_entry: Option<&SpecsEntry>,
    wire: &Path,
) -> Result<(), String> {
    if let Some(specs_raw) = read_optional(specs)? {
        let specs_code = strip_lean_comments_and_literals(&specs_raw)?;
        check_import_sources(
            specs_root,
            specs,
            collect_spec_imports(&specs_raw, &specs_code),
        )?;
    }
    if let Some(specs_entry) = specs_entry {
        let empty_bypass = BTreeSet::new();
        let reachable = validate_and_collect_reachable(
            specs_entry.has_module,
            &specs_entry.imports,
            None,
            spec_sources,
            &empty_bypass,
            specs,
        )?;
        if reachable.all.contains("OracleWire") && !wire.is_file() {
            return Err(out_of_sync(wire));
        }
    }
    Ok(())
}

pub(super) fn check_entrypoint_imports(
    root: &Path,
    specs_root: &Path,
    modules: &BTreeSet<String>,
) -> Result<(), String> {
    let formal_dir = root.join("formal");
    // `Specs.lean` sits beside the `Specs` directory, in the library's source directory.
    let library_dir = specs_root.parent().unwrap_or(&formal_dir);
    let wire = specs_root.join("OracleWire.lean");
    let spec_sources = load_spec_sources(specs_root)?;
    let specs_entry = load_specs_entry(library_dir)?;

    check_main_imports(
        &formal_dir.join("Main.lean"),
        specs_root,
        &spec_sources,
        specs_entry.as_ref(),
        modules,
    )?;
    check_specs_root_entry(
        &library_dir.join("Specs.lean"),
        specs_root,
        &spec_sources,
        specs_entry.as_ref(),
        &wire,
    )
}

fn is_lean_ident_char(ch: char) -> bool {
    is_lean_id_rest(ch) || ch == '.'
}

pub(super) fn lean_ident_segments(token: &str) -> Vec<&str> {
    let mut idents = Vec::new();
    let mut start: Option<usize> = None;
    let mut i = 0;
    while i < token.len() {
        let rest = &token[i..];
        let Some(ch) = rest.chars().next() else {
            break;
        };
        if ch == '«'
            && let Some(end) = rest['«'.len_utf8()..].find('»')
        {
            start.get_or_insert(i);
            i += '«'.len_utf8() + end + '»'.len_utf8();
            continue;
        }
        if is_lean_ident_char(ch) {
            start.get_or_insert(i);
        } else if let Some(s) = start.take() {
            idents.push(&token[s..i]);
        }
        i += ch.len_utf8();
    }
    if let Some(s) = start {
        idents.push(&token[s..]);
    }
    idents
}

fn split_eval_wire_ref(ident: &str) -> Option<SpecImport> {
    let parts = split_lean_dots(ident)?;
    let first = parts.first().copied()?;
    let parts = if parse_lean_ident_segment(first) == Some("_root_") {
        &parts[1..]
    } else {
        parts.as_slice()
    };
    let (&last, prefix) = parts.split_last()?;
    if parse_lean_ident_segment(last) != Some("evalWireJson") || prefix.is_empty() {
        return None;
    }
    parse_spec_module_parts(prefix)
}

fn check_eval_wire_refs(
    source: &str,
    code: &str,
    spec_sources: &[SpecSource],
    reachable: &ReachableSpecs,
    active_modules: &BTreeSet<String>,
    main: &Path,
) -> Result<(), String> {
    for token in lean_code_tokens(source, code) {
        for ident in lean_ident_segments(token) {
            if let Some(imp) = split_eval_wire_ref(ident)
                && imp.fs_stem != "OracleWire"
                && !declares_eval_wire_target(
                    spec_sources,
                    reachable,
                    active_modules,
                    &imp,
                    Some((source, code)),
                )
            {
                let module = format_spec_module_name(&imp.fs_stem);
                return Err(format!(
                    "{} calls {module}.evalWireJson, but no import chain through formal/Specs reaches {module}. Bluffproof does not follow imports of modules outside Specs/, so import {module} directly in {}.",
                    main.display(),
                    main.display()
                ));
            }
        }
    }
    Ok(())
}

pub(super) fn declares_eval_wire_target(
    spec_sources: &[SpecSource],
    reachable: &ReachableSpecs,
    active_modules: &BTreeSet<String>,
    target: &SpecImport,
    local_main: Option<(&str, &str)>,
) -> bool {
    if active_modules.contains(&target.fs_stem.to_ascii_lowercase()) {
        return true;
    }
    if let Some((main_raw, main_code)) = local_main
        && file_declares_eval_wire(
            main_raw,
            main_code,
            &target.canonical_key,
            EvalWireAccess::LocalMain,
        )
    {
        return true;
    }
    spec_sources.iter().any(|spec| {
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
        file_declares_eval_wire(&spec.source, &spec.stripped, &target.canonical_key, access)
    })
}

fn line_start_offsets(source: &str) -> Vec<usize> {
    let mut starts = vec![0];
    for (idx, byte) in source.bytes().enumerate() {
        if byte == b'\n' {
            starts.push(idx + 1);
        }
    }
    starts
}

fn consume_open_attr_depth<'a>(tok: &'a str, attr_depth: &mut usize) -> Option<&'a str> {
    for (idx, byte) in tok.bytes().enumerate() {
        match byte {
            b'[' => *attr_depth += 1,
            b']' => {
                *attr_depth = attr_depth.saturating_sub(1);
                if *attr_depth == 0 {
                    return Some(&tok[idx + 1..]);
                }
            }
            _ => {}
        }
    }
    None
}

fn track_attr_brackets(after_at: &str, attr_depth: &mut usize) {
    for byte in after_at.bytes() {
        match byte {
            b'[' => *attr_depth += 1,
            b']' => *attr_depth = attr_depth.saturating_sub(1),
            _ => {}
        }
    }
}

fn consume_token_attributes<'a>(mut tok: &'a str, attr_depth: &mut usize) -> (bool, &'a str) {
    let mut saw = false;
    if *attr_depth > 0 {
        saw = true;
        let Some(next) = consume_open_attr_depth(tok, attr_depth) else {
            return (true, "");
        };
        tok = next;
    }
    while let Some(after_at) = tok.strip_prefix('@') {
        saw = true;
        if let Some(end) = crate::lean_audit::square_bracket_end(after_at) {
            tok = &after_at[end..];
        } else if after_at.starts_with('[') {
            track_attr_brackets(after_at, attr_depth);
            return (true, "");
        } else {
            break;
        }
    }
    (saw, tok)
}

fn is_lean_decl_stop_token(tok: &str) -> bool {
    tok.starts_with('@')
        || tok.starts_with('#')
        || matches!(
            tok,
            "namespace"
                | "section"
                | "mutual"
                | "end"
                | "private"
                | "public"
                | "protected"
                | "local"
                | "scoped"
                | "noncomputable"
                | "partial"
                | "unsafe"
                | "meta"
                | "def"
                | "abbrev"
                | "opaque"
                | "theorem"
                | "lemma"
                | "example"
                | "structure"
                | "inductive"
                | "class"
                | "instance"
                | "open"
                | "variable"
                | "universe"
        )
}

fn decl_matches_target(
    next_tok: &str,
    scopes: &[(super::markers::ScopeKind, Option<String>)],
    target: &str,
    allow_child: bool,
    visible: bool,
) -> bool {
    let raw_name = strip_lean_decl_suffix(next_tok);
    let Some(decl_name) = (!raw_name.is_empty())
        .then(|| canonical_lean_name(raw_name))
        .flatten()
    else {
        return false;
    };
    let prefix = active_namespace(scopes);
    let full = if let Some(rooted) = decl_name.strip_prefix("_root_.") {
        rooted.to_owned()
    } else if prefix.is_empty() {
        decl_name
    } else {
        format!("{prefix}.{decl_name}")
    };
    visible
        && (full == target
            || (allow_child
                && target
                    .strip_prefix(&full)
                    .is_some_and(|rest| rest.starts_with('.'))))
}

#[derive(Default)]
struct DeclScanState {
    scopes: Vec<(super::markers::ScopeKind, Option<String>)>,
    pending_hidden: bool,
    pending_public: bool,
}

fn open_section_or_namespace(
    kind: super::markers::ScopeKind,
    tokens: &[(usize, usize, &str)],
    idx: &mut usize,
    line_of: &dyn Fn(usize) -> usize,
    tok_line: usize,
    check_stop: bool,
    state: &mut DeclScanState,
) {
    state.pending_hidden = false;
    state.pending_public = false;
    let name = if check_stop {
        tokens
            .get(*idx + 1)
            .filter(|(_, _, n)| !is_lean_decl_stop_token(n))
            .and_then(|(_, _, n)| canonical_lean_name(n))
    } else {
        tokens
            .get(*idx + 1)
            .filter(|(s, _, _)| line_of(*s) == tok_line)
            .map(|(_, _, n)| canonical_lean_name(n).unwrap_or_else(|| (*n).to_owned()))
    };
    if name.is_some() {
        *idx += 1;
    }
    state.scopes.push((kind, name));
}

fn handle_end_decl_scope(
    tokens: &[(usize, usize, &str)],
    idx: &mut usize,
    line_of: &dyn Fn(usize) -> usize,
    tok_line: usize,
    state: &mut DeclScanState,
) -> bool {
    state.pending_hidden = false;
    state.pending_public = false;
    let name = tokens
        .get(*idx + 1)
        .filter(|(s, _, _)| line_of(*s) == tok_line)
        .map(|(_, _, n)| canonical_lean_name(n).unwrap_or_else(|| (*n).to_owned()));
    if name.is_some() {
        *idx += 1;
    }
    !state
        .scopes
        .pop()
        .is_none_or(|(_, open)| name.is_some() && open.as_deref() != name.as_deref())
}

fn handle_public_decl_keyword(
    tokens: &[(usize, usize, &str)],
    idx: &mut usize,
    line_of: &dyn Fn(usize) -> usize,
    state: &mut DeclScanState,
) {
    if tokens
        .get(*idx + 1)
        .is_some_and(|(_, _, next)| *next == "section")
    {
        let sec_line = line_of(tokens[*idx + 1].0);
        *idx += 1;
        open_section_or_namespace(
            super::markers::ScopeKind::PublicSection,
            tokens,
            idx,
            line_of,
            sec_line,
            false,
            state,
        );
    } else {
        state.pending_public = true;
    }
}

fn handle_decl_keyword_step(
    tok: &str,
    tok_line: usize,
    tokens: &[(usize, usize, &str)],
    idx: &mut usize,
    line_of: &dyn Fn(usize) -> usize,
    state: &mut DeclScanState,
) -> Option<bool> {
    use super::markers::ScopeKind;
    match tok {
        "namespace" | "section" => open_section_or_namespace(
            if tok == "namespace" {
                ScopeKind::Namespace
            } else {
                ScopeKind::Section
            },
            tokens,
            idx,
            line_of,
            tok_line,
            tok == "namespace",
            state,
        ),
        "mutual" => {
            state.pending_hidden = false;
            state.pending_public = false;
            state.scopes.push((ScopeKind::Mutual, None));
        }
        "end" => return Some(handle_end_decl_scope(tokens, idx, line_of, tok_line, state)),
        "private" | "local" | "scoped" => state.pending_hidden = true,
        "public" => handle_public_decl_keyword(tokens, idx, line_of, state),
        "protected" | "noncomputable" | "partial" | "unsafe" | "meta" => {}
        _ => return None,
    }
    Some(true)
}

fn decl_is_visible(access: EvalWireAccess, state: &DeclScanState) -> bool {
    let in_public_section = state
        .scopes
        .iter()
        .any(|(kind, _)| *kind == super::markers::ScopeKind::PublicSection);
    match access {
        EvalWireAccess::LocalMain | EvalWireAccess::ImportAll => true,
        EvalWireAccess::NormalImport {
            target_has_module: false,
        } => !state.pending_hidden,
        EvalWireAccess::NormalImport {
            target_has_module: true,
        } => !state.pending_hidden && (state.pending_public || in_public_section),
    }
}

pub(super) fn file_declares_symbol(
    source: &str,
    stripped: &str,
    target: &str,
    decl_keywords: &[&str],
    allow_child: bool,
    access: EvalWireAccess,
) -> bool {
    let tokens = lean_code_tokens_with_offsets(source, stripped);
    let line_starts = line_start_offsets(source);
    let line_of = |pos: usize| line_starts.partition_point(|&start| start <= pos);
    let mut state = DeclScanState::default();
    let mut attr_depth = 0usize;
    let mut idx = 0;
    while idx < tokens.len() {
        let (start, _, raw_tok) = tokens[idx];
        let (saw_attr, tok) = consume_token_attributes(raw_tok, &mut attr_depth);
        if saw_attr && tok.is_empty() {
            idx += 1;
            continue;
        }
        let tok_line = line_of(start);
        if let Some(keep_going) =
            handle_decl_keyword_step(tok, tok_line, &tokens, &mut idx, &line_of, &mut state)
        {
            if !keep_going {
                return false;
            }
        } else if decl_keywords.contains(&tok) {
            let visible = decl_is_visible(access, &state);
            if let Some((_, _, next_tok)) = tokens.get(idx + 1) {
                if decl_matches_target(next_tok, &state.scopes, target, allow_child, visible) {
                    return true;
                }
                idx += 1;
            }
            state.pending_hidden = false;
            state.pending_public = false;
        } else {
            state.pending_hidden = false;
            state.pending_public = false;
        }
        idx += 1;
    }
    false
}

fn file_declares_eval_wire(
    source: &str,
    stripped: &str,
    canonical_mod_key: &str,
    access: EvalWireAccess,
) -> bool {
    let wire_target = format!("Specs.{canonical_mod_key}.evalWireJson");
    file_declares_symbol(
        source,
        stripped,
        &wire_target,
        &["def", "abbrev", "opaque"],
        false,
        access,
    )
}

fn active_namespace(scopes: &[(super::markers::ScopeKind, Option<String>)]) -> String {
    scopes
        .iter()
        .filter_map(|(kind, name)| {
            (*kind == super::markers::ScopeKind::Namespace)
                .then_some(name.as_deref())
                .flatten()
        })
        .collect::<Vec<_>>()
        .join(".")
}

pub(super) fn check_oracle_routes<'a>(
    features: impl IntoIterator<Item = super::discovery::FeatureIdentity<'a>>,
) -> Result<(), String> {
    let mut routes = BTreeSet::new();
    for feature in features {
        let slug = feature.slug;
        let short = strip_numeric_prefix(slug);
        for route in std::iter::once(slug).chain((short != slug).then_some(short)) {
            if !routes.insert(route) {
                return Err(format!("multiple features share oracle route {route:?}"));
            }
        }
    }
    Ok(())
}

pub(super) fn check_wire(root: &Path) -> Result<(), String> {
    let wire = root.join("formal/Specs/OracleWire.lean");
    if read_optional(&wire)?.as_deref() == Some(ORACLE_WIRE_TEMPLATE) {
        Ok(())
    } else {
        Err(out_of_sync(&wire))
    }
}

/// Checks the files that belong to one feature, and returns its Lean module.
/// [`check_entrypoints`] checks the ones all features share.
pub(super) fn check_generated(
    root: &Path,
    feature: &FeatureSpec,
    config_path: Option<&Path>,
    extra_language: Option<crate::verify::InitLanguage>,
) -> Result<String, String> {
    let path = spec_path(root, feature);
    let source = read(&path).map_err(|err| format!("{err}. Run `bluffproof compile`."))?;
    let types = render_types(feature);
    let wire = render_wire(feature);
    let examples = render_examples(feature)?;
    let blocks = [types.as_str(), wire.as_str(), examples.as_str()];
    let stripped = strip_lean_comments_and_literals(&source)?;
    let (_, examples_found) = extract_theorems_and_examples(&stripped)?;
    if !regions(&source).is_some_and(|ranges| {
        ranges
            .iter()
            .zip(blocks)
            .all(|(range, expected)| source[range.clone()] == *expected)
            && blocks_are_live(&source, &stripped, &ranges).unwrap_or(false)
            && blocks_in_namespace(&source, &stripped, &feature.module)
    }) || examples_found < feature.scenarios.len()
    {
        return Err(out_of_sync(&path));
    }
    if shadows_evaluate(&source, &stripped)? {
        return Err(format!(
            "{} shadows the generated evaluate reference with a notation",
            path.display()
        ));
    }
    check_wire(root)?;
    super::super::harness::check(root, feature, config_path, extra_language)?;
    Ok(source)
}

fn shadows_evaluate(source: &str, stripped: &str) -> Result<bool, String> {
    let notation_commands = line_offsets(stripped)
        .filter_map(|(offset, line)| {
            let start = line.trim_start();
            if start.is_empty() {
                return None;
            }
            let mut body = &stripped[offset + line.len() - start.len()..];
            while let Some(block) = body.strip_prefix('@') {
                let end = crate::lean_audit::square_bracket_end(block)?;
                body = block[end..].trim_start();
            }
            let body = body.trim_start();
            let body = ["local", "scoped"]
                .iter()
                .find_map(|prefix| {
                    body.strip_prefix(prefix)
                        .filter(|tail| tail.starts_with(char::is_whitespace))
                })
                .unwrap_or(body)
                .trim_start();
            let keyword = body
                .split(|ch: char| ch.is_whitespace() || ch == ':')
                .next();
            matches!(
                keyword,
                Some("notation" | "infix" | "infixl" | "infixr" | "prefix" | "postfix")
            )
            .then_some(stripped.len() - body.len())
        })
        .collect::<Vec<_>>();
    if notation_commands.is_empty() {
        return Ok(false);
    }
    let source = strip_lean_comments(source)?;
    Ok(notation_commands.into_iter().any(|offset| {
        stripped[offset..].find("=>").is_some_and(|end| {
            source[offset..offset + end]
                .split('"')
                .skip(1)
                .step_by(2)
                .any(|literal| literal.trim() == "evaluate")
        })
    }))
}

/// Checks the generated files that name every feature. They are read once, because reading them
/// for each feature would take quadratic time.
pub(super) fn check_entrypoints(
    root: &Path,
    features: &[FeatureSpec],
    active_modules: &BTreeSet<String>,
) -> Result<(), String> {
    if features.is_empty() {
        return Ok(());
    }
    check_lakefile(root)?;
    check_specs_entry(&root.join("formal/Specs.lean"), features)?;
    let formal_dir = root.join("formal");
    let spec_sources = load_spec_sources(&formal_dir.join("Specs"))?;
    let specs_entry = load_specs_entry(&formal_dir)?;
    let main = formal_dir.join("Main.lean");
    let dispatch = main_dispatch(
        &read(&main)?,
        &spec_sources,
        specs_entry.as_ref(),
        active_modules,
    )
    .ok_or_else(|| unrouted(&main, &spec_sources, active_modules))?;
    let imported = imported_stems(&dispatch.spec_imports);
    let routed = features.iter().all(|feature| {
        imported.contains(feature.module.as_str())
            && dispatch.routes(feature)
            && (dispatch.signed || !feature.uses_int())
    });
    if routed {
        Ok(())
    } else {
        Err(unrouted(&main, &spec_sources, active_modules))
    }
}

fn check_lakefile(root: &Path) -> Result<(), String> {
    let lakefile = root.join("formal/lakefile.toml");
    if read_optional(&lakefile)?
        .is_none_or(|source| source.trim_end() != LAKEFILE_TEMPLATE.trim_end())
    {
        return Err(out_of_sync(&lakefile));
    }
    let lean_config = root.join("formal/lakefile.lean");
    if fs::symlink_metadata(&lean_config).is_ok() {
        return Err(format!(
            "{} overrides the generated {}: Lake reads it first, so the oracle would not be the one Bluffproof generated. Remove it.",
            lean_config.display(),
            lakefile.display()
        ));
    }
    Ok(())
}

/// The file names of the imported spec modules.
fn imported_stems(imports: &[HeaderImport]) -> BTreeSet<&str> {
    imports
        .iter()
        .filter_map(|import| import.spec.as_ref())
        .map(|spec| spec.fs_stem.as_str())
        .collect()
}

/// `Specs.lean` holds nothing but plain imports, of each feature and its check module.
fn check_specs_entry(path: &Path, features: &[FeatureSpec]) -> Result<(), String> {
    let source = read(path)?;
    let stripped = strip_lean_comments_and_literals(&source)?;
    let (preamble, imports, after_imports) = parse_header(&source, &stripped);
    let only_plain_imports = !preamble.has_module
        && stripped[after_imports..].trim().is_empty()
        && imports
            .iter()
            .all(|import| import.spec.is_some() && import.modifiers.is_empty() && !import.has_all);
    let imported = imported_stems(&imports);
    let complete = imported.contains("OracleWire")
        && features.iter().all(|feature| {
            imported.contains(feature.module.as_str())
                && imported.contains(format!("{}Check", feature.module).as_str())
        });
    if only_plain_imports && complete {
        Ok(())
    } else {
        Err(out_of_sync(path))
    }
}

pub(super) fn significant_lines(source: &str) -> impl Iterator<Item = &str> {
    source
        .lines()
        .map(str::trim_end)
        .filter(|line| !line.trim().is_empty())
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct HeaderPreamble {
    pub(super) has_module: bool,
    pub(super) has_prelude: bool,
    pub(super) span_end: usize,
}

#[derive(Clone)]
pub(super) struct SpecImport {
    pub(super) lean_path: String,
    pub(super) fs_stem: String,
    pub(super) canonical_key: String,
}

#[derive(Clone)]
pub(super) struct HeaderImport {
    pub(super) modifiers: Vec<String>,
    pub(super) has_all: bool,
    pub(super) module_path: String,
    pub(super) is_root_specs: bool,
    pub(super) spec: Option<SpecImport>,
    pub(super) stmt_start: usize,
    pub(super) mod_end: usize,
    pub(super) span: Range<usize>,
}

impl HeaderImport {
    fn is_public(&self) -> bool {
        self.modifiers.iter().any(|m| m == "public")
    }

    fn is_meta(&self) -> bool {
        self.modifiers.iter().any(|m| m == "meta")
    }

    pub(super) fn render(&self) -> String {
        let mut parts = self.modifiers.clone();
        parts.push(String::from("import"));
        if self.has_all {
            parts.push(String::from("all"));
        }
        if let Some(spec) = &self.spec {
            parts.push(format!("Specs.{}", spec.lean_path));
        } else {
            parts.push(self.module_path.clone());
        }
        parts.join(" ")
    }

    pub(super) fn render_plain(&self) -> String {
        if let Some(spec) = &self.spec {
            format!("import Specs.{}", spec.lean_path)
        } else {
            format!("import {}", self.module_path)
        }
    }
}

pub(super) struct DispatchArm {
    pub(super) routes: Vec<String>,
    raw_arm: String,
    pub(super) rhs_code: String,
    code_tokens: Vec<String>,
    uses_input_json: bool,
    pub(super) imps: Vec<SpecImport>,
    pub(super) span: Range<usize>,
}

impl DispatchArm {
    fn render(&self) -> &str {
        &self.raw_arm
    }

    pub(super) fn is_canonical_for_module(&self, module: &str) -> bool {
        self.code_tokens.len() == 2
            && parse_lean_ident_segment(&self.code_tokens[1]) == Some("inputJson")
            && self.imps.len() == 1
            && self.imps[0].fs_stem.eq_ignore_ascii_case(module)
    }

    pub(super) fn has_generated_route_shape(&self, feature: &FeatureSpec) -> bool {
        if !self.is_canonical_for_module(&feature.module) {
            return false;
        }
        let short = strip_numeric_prefix(&feature.slug);
        match self.routes.as_slice() {
            [only] => only == short,
            [first, second] => {
                first == short
                    && second != short
                    && strip_numeric_prefix(second) == short
                    && second[..second.len() - short.len() - 1]
                        .bytes()
                        .all(|b| b.is_ascii_digit())
            }
            _ => false,
        }
    }

    pub(super) fn matches_feature(&self, feature: &FeatureSpec) -> bool {
        let short = strip_numeric_prefix(&feature.slug);
        let expected_routes: Vec<&str> = if short == feature.slug {
            vec![feature.slug.as_str()]
        } else {
            vec![short, feature.slug.as_str()]
        };
        let target_fn = format!("Specs.{}.evalWireJson", feature.module);
        self.routes.iter().map(String::as_str).eq(expected_routes)
            && self.code_tokens.len() == 2
            && canonical_lean_name(&self.code_tokens[0]).as_deref() == Some(target_fn.as_str())
            && parse_lean_ident_segment(&self.code_tokens[1]) == Some("inputJson")
    }
}

pub(super) fn strip_comments_keep_idents(raw: &str) -> Result<String, String> {
    Ok(restore_escaped_idents(raw, &strip_lean_comments(raw)?))
}

pub(super) fn parse_spec_module_segment(segment: &str) -> Option<&str> {
    parse_lean_ident_segment(segment)
        .filter(|inner| *inner != "." && *inner != ".." && !inner.contains(['/', '\\']))
}

fn parse_spec_module_parts(parts: &[&str]) -> Option<SpecImport> {
    let mut iter = parts.iter().copied();
    if parse_spec_module_segment(iter.next()?)? != "Specs" {
        return None;
    }
    let mut lean_parts = Vec::new();
    let mut fs_parts = Vec::new();
    for part in iter {
        let decoded = parse_spec_module_segment(part)?;
        lean_parts.push(canonical_lean_ident_segment(decoded));
        fs_parts.push(decoded);
    }
    if fs_parts.is_empty() {
        return None;
    }
    let lean_path = lean_parts.join(".");
    Some(SpecImport {
        canonical_key: lean_path.clone(),
        lean_path,
        fs_stem: fs_parts.join("/"),
    })
}

pub(super) fn parse_spec_module_path(raw: &str) -> Option<SpecImport> {
    let parts = split_lean_dots(raw)?;
    parse_spec_module_parts(&parts)
}

pub(super) fn lean_code_tokens<'a>(source: &'a str, stripped_code: &'a str) -> Vec<&'a str> {
    lean_code_tokens_with_offsets(source, stripped_code)
        .into_iter()
        .map(|(_, _, tok)| tok)
        .collect()
}

fn horizontal_line_start(source: &str, pos: usize) -> usize {
    let line_start = source[..pos].rfind('\n').map_or(0, |idx| idx + 1);
    if source[line_start..pos]
        .bytes()
        .all(|b| matches!(b, b' ' | b'\t'))
    {
        line_start
    } else {
        pos
    }
}

fn skip_block_comment(source: &str, mut i: usize) -> usize {
    let mut depth = 1usize;
    i += 2;
    while i < source.len() && depth > 0 {
        let rest = &source[i..];
        if rest.starts_with("/-") {
            depth += 1;
            i += 2;
        } else if rest.starts_with("-/") {
            depth -= 1;
            i += 2;
        } else {
            i += rest.chars().next().map_or(1, char::len_utf8);
        }
    }
    i
}

fn advance_past_trailing_line_comments(source: &str, stripped: &str, pos: usize) -> usize {
    let line_end = stripped[pos..]
        .find('\n')
        .map_or(stripped.len(), |idx| pos + idx + 1);
    if !stripped[pos..line_end].trim().is_empty() {
        return pos;
    }
    let mut i = pos;
    while i < source.len() {
        let rest = &source[i..];
        if rest.starts_with("--") {
            return source[i..].find('\n').map_or(source.len(), |n| i + n + 1);
        }
        if rest.starts_with("/-") {
            i = skip_block_comment(source, i);
        } else if rest.starts_with('\n') {
            return i + 1;
        } else if rest.as_bytes()[0].is_ascii_whitespace() {
            i += 1;
        } else {
            return i;
        }
    }
    source.len()
}

fn parse_header_preamble(
    source: &str,
    stripped: &str,
    tokens: &[(usize, usize, &str)],
) -> (HeaderPreamble, usize, usize) {
    let mut idx = 0;
    let mut after_imports = 0;
    let mut preamble = HeaderPreamble::default();
    while let Some(&(_, end, tok)) = tokens.get(idx) {
        match tok {
            "module" if !preamble.has_module => preamble.has_module = true,
            "prelude" if !preamble.has_prelude => preamble.has_prelude = true,
            _ => break,
        }
        after_imports = advance_past_trailing_line_comments(source, stripped, end);
        preamble.span_end = after_imports;
        idx += 1;
    }
    (preamble, idx, after_imports)
}

fn parse_next_header_import(
    source: &str,
    stripped: &str,
    tokens: &[(usize, usize, &str)],
    idx: &mut usize,
) -> Option<(HeaderImport, usize)> {
    let stmt_idx = *idx;
    let mut modifiers = Vec::new();
    while modifiers.len() < 4
        && tokens
            .get(*idx)
            .is_some_and(|(_, _, tok)| matches!(*tok, "public" | "private" | "meta"))
    {
        modifiers.push(tokens[*idx].2.to_owned());
        *idx += 1;
    }
    if tokens.get(*idx).is_none_or(|(_, _, tok)| *tok != "import") {
        return None;
    }
    let stmt_start = tokens[stmt_idx].0;
    *idx += 1;
    let has_all = tokens
        .get(*idx)
        .is_some_and(|(_, _, tok)| *tok == "all")
        .then(|| *idx += 1)
        .is_some();
    let &(_, mod_end, raw_mod) = tokens.get(*idx)?;
    let module_path = canonical_lean_name(raw_mod)?;
    *idx += 1;
    let is_root_specs = module_path == "Specs";
    let spec = parse_spec_module_path(raw_mod);
    let end = advance_past_trailing_line_comments(source, stripped, mod_end);
    let span_end = if end > mod_end
        && (end == source.len() || source.as_bytes().get(end - 1) == Some(&b'\n'))
    {
        end
    } else {
        mod_end
    };
    let span = horizontal_line_start(source, stmt_start)..span_end;
    Some((
        HeaderImport {
            modifiers,
            has_all,
            module_path,
            is_root_specs,
            spec,
            stmt_start,
            mod_end,
            span,
        },
        end,
    ))
}

pub(super) fn parse_header(
    source: &str,
    stripped: &str,
) -> (HeaderPreamble, Vec<HeaderImport>, usize) {
    let tokens = lean_code_tokens_with_offsets(source, stripped);
    let (preamble, mut idx, mut after_imports) = parse_header_preamble(source, stripped, &tokens);
    let mut imports = Vec::new();
    while let Some((imp, end)) = parse_next_header_import(source, stripped, &tokens, &mut idx) {
        after_imports = end;
        imports.push(imp);
    }
    (preamble, imports, after_imports)
}

pub(super) fn collect_spec_imports(source: &str, stripped_code: &str) -> Vec<SpecImport> {
    let tokens = lean_code_tokens(source, stripped_code);
    let mut imports = Vec::new();
    let mut idx = 0;
    while idx < tokens.len() {
        if tokens[idx] == "import" {
            let mut next = idx + 1;
            if tokens.get(next).copied() == Some("all") {
                next += 1;
            }
            if let Some(imp) = tokens
                .get(next)
                .and_then(|token| parse_spec_module_path(token))
            {
                imports.push(imp);
            }
        }
        idx += 1;
    }
    imports
}

pub(super) fn parse_route_literal(raw: &str) -> Option<String> {
    let inner = raw.trim().strip_prefix('"')?.strip_suffix('"')?;
    let route = decode_lean_string(inner)?;
    is_valid_slug(&route).then_some(route)
}

enum EscapedChar {
    Char(char),
    LineContinuation,
}

fn decode_simple_escape(escaped: char) -> Option<char> {
    [
        ('n', '\n'),
        ('t', '\t'),
        ('r', '\r'),
        ('\\', '\\'),
        ('"', '"'),
        ('\'', '\''),
    ]
    .into_iter()
    .find_map(|(key, val)| (key == escaped).then_some(val))
}

fn decode_lean_escape(chars: &mut std::str::Chars<'_>) -> Option<EscapedChar> {
    let ch = chars.next()?;
    if let Some(simple) = decode_simple_escape(ch) {
        return Some(EscapedChar::Char(simple));
    }
    match ch {
        'x' => hex_char(chars, 2).map(EscapedChar::Char),
        'u' => hex_char(chars, 4).map(EscapedChar::Char),
        '\n' => {
            let rest = chars.as_str().trim_start_matches([' ', '\t', '\r', '\n']);
            *chars = rest.chars();
            Some(EscapedChar::LineContinuation)
        }
        _ => None,
    }
}

/// The value of a Lean string literal body, so `"\x72ate"` and `"rate"` name the same route.
fn decode_lean_string(body: &str) -> Option<String> {
    let mut out = String::with_capacity(body.len());
    let mut chars = body.chars();
    while let Some(ch) = chars.next() {
        match ch {
            '"' => return None,
            '\\' => {
                if let EscapedChar::Char(escaped) = decode_lean_escape(&mut chars)? {
                    out.push(escaped);
                }
            }
            _ => out.push(ch),
        }
    }
    Some(out)
}

fn hex_char(chars: &mut std::str::Chars<'_>, digits: usize) -> Option<char> {
    let hex: String = chars.by_ref().take(digits).collect();
    if hex.len() != digits {
        return None;
    }
    char::from_u32(u32::from_str_radix(&hex, 16).ok()?)
}

fn parse_arm_routes(pat_comments: &str, pat_code: &str) -> Option<Vec<String>> {
    let mut routes = Vec::new();
    let mut start = 0;
    for (idx, byte) in pat_code.bytes().enumerate() {
        if byte == b'|' {
            routes.push(parse_route_literal(&pat_comments[start..idx])?);
            start = idx + 1;
        }
    }
    routes.push(parse_route_literal(&pat_comments[start..])?);
    (!routes.is_empty()).then_some(routes)
}

fn column_of_offset(source: &str, pos: usize) -> usize {
    let line_start = source[..pos].rfind('\n').map_or(0, |idx| idx + 1);
    source[line_start..pos].chars().count()
}

fn is_standalone_keyword(stripped_all: &str, idx: usize, kw: &str) -> bool {
    if !stripped_all[idx..].starts_with(kw) {
        return false;
    }
    let before = stripped_all[..idx].chars().next_back();
    let after = stripped_all[idx + kw.len()..].chars().next();
    let is_ident = |ch: char| is_lean_id_rest(ch) || matches!(ch, '«' | '»');
    before.is_none_or(|c| !is_ident(c)) && after.is_none_or(|c| !is_ident(c))
}

fn next_non_ws_is_alt_pipe(stripped_all: &str, idx: usize) -> bool {
    let rest = stripped_all[idx..].trim_start();
    rest.starts_with('|') && !rest.starts_with("||") && !rest.starts_with("|>")
}

fn nested_alt_keyword_len(stripped_all: &str, idx: usize) -> Option<usize> {
    if is_standalone_keyword(stripped_all, idx, "match") {
        return Some("match".len());
    }
    for kw in ["fun", "λ"] {
        if is_standalone_keyword(stripped_all, idx, kw)
            && next_non_ws_is_alt_pipe(stripped_all, idx + kw.len())
        {
            return Some(kw.len());
        }
    }
    None
}

fn is_arm_pipe_at(
    stripped_all: &str,
    idx: usize,
    from: usize,
    depth: usize,
    in_nested_alts: bool,
) -> bool {
    let bytes = stripped_all.as_bytes();
    bytes[idx] == b'|'
        && depth == 0
        && !in_nested_alts
        && idx > from
        && bytes[idx - 1].is_ascii_whitespace()
        && bytes.get(idx + 1).is_none_or(u8::is_ascii_whitespace)
}

fn bracket_delta(stripped_all: &str, idx: usize, b: u8) -> i32 {
    if stripped_all[idx..].starts_with('⟨') || matches!(b, b'(' | b'[' | b'{') {
        1
    } else if stripped_all[idx..].starts_with('⟩') || matches!(b, b')' | b']' | b'}') {
        -1
    } else {
        0
    }
}

fn find_next_arm_pipe(
    source: &str,
    stripped_all: &str,
    from: usize,
    outer_pipe_col: usize,
) -> Option<usize> {
    let bytes = stripped_all.as_bytes();
    let mut depth = 0usize;
    let mut in_nested_alts = false;
    let mut at_line_start = false;
    let mut idx = from;
    while idx < bytes.len() {
        let b = bytes[idx];
        if b == b'\n' {
            at_line_start = true;
            idx += 1;
            continue;
        }
        if at_line_start && !b.is_ascii_whitespace() {
            at_line_start = false;
            if depth == 0 && column_of_offset(source, idx) <= outer_pipe_col {
                in_nested_alts = false;
            }
        }
        let delta = bracket_delta(stripped_all, idx, b);
        if delta != 0 {
            depth = depth.saturating_add_signed(delta as isize);
        } else if depth == 0
            && let Some(kw_len) = nested_alt_keyword_len(stripped_all, idx)
        {
            in_nested_alts = true;
            idx += kw_len;
            continue;
        } else if is_arm_pipe_at(stripped_all, idx, from, depth, in_nested_alts) {
            return Some(idx);
        }
        idx += stripped_all[idx..].chars().next().map_or(1, char::len_utf8);
    }
    None
}

pub(super) fn parse_dispatch_arms(
    source: &str,
    stripped_all: &str,
    comments_only: &str,
) -> Option<(Vec<DispatchArm>, usize)> {
    let restored_all = restore_escaped_idents(source, stripped_all);
    let tokens = lean_code_tokens_with_offsets(source, &restored_all);
    let match_pos = tokens.windows(3).position(|w| {
        w[0].2 == "match" && w[2].2 == "with" && parse_lean_ident_segment(w[1].2) == Some("slug")
    })?;
    let start = tokens[match_pos + 2].1;
    parse_arms_from(source, stripped_all, comments_only, &restored_all, start)
}

/// A route table: the scrutinee and string-route arms of a `match`, and the offset of that
/// `match` keyword.
struct RouteTable {
    scrutinee: String,
    arms: Vec<DispatchArm>,
    match_offset: usize,
}

/// String-route arms of the first `match <ident> with` inside `region` that parses as a route
/// table. Other matches in the same declaration, such as one on a parse result, are skipped.
fn parse_route_arms_in(
    source: &str,
    stripped_all: &str,
    comments_only: &str,
    restored_all: &str,
    region: &Range<usize>,
) -> Option<RouteTable> {
    lean_code_tokens_with_offsets(source, restored_all)
        .windows(3)
        .filter(|w| region.contains(&w[0].0) && w[0].2 == "match" && w[2].2 == "with")
        .find_map(|w| {
            let scrutinee = canonical_lean_ident_segment(parse_lean_ident_segment(w[1].2)?);
            parse_arms_from(source, stripped_all, comments_only, restored_all, w[2].1)
                .map(|(arms, _)| arms)
                .filter(|arms| !arms.is_empty())
                .map(|arms| RouteTable {
                    scrutinee,
                    arms,
                    match_offset: w[0].0,
                })
        })
}

fn build_dispatch_arm(
    source: &str,
    restored_all: &str,
    pipe: usize,
    arrow: usize,
    span_end: usize,
    routes: Vec<String>,
) -> DispatchArm {
    let rhs_src = &source[arrow + 2..span_end];
    let rhs_code = &restored_all[arrow + 2..span_end];
    let code_tokens: Vec<String> = lean_code_tokens(rhs_src, rhs_code)
        .into_iter()
        .map(str::to_owned)
        .collect();
    let imps: Vec<SpecImport> = code_tokens
        .iter()
        .flat_map(|tok| lean_ident_segments(tok))
        .filter_map(split_eval_wire_ref)
        .collect();
    let uses_input_json = arm_uses_outer_input_json(rhs_code, column_of_offset(source, arrow + 2));
    let span = horizontal_line_start(source, pipe)..span_end;
    let raw_arm = source[span.clone()]
        .trim_end_matches([' ', '\t', '\r', '\n'])
        .to_owned();
    DispatchArm {
        routes,
        raw_arm,
        rhs_code: rhs_code.to_owned(),
        code_tokens,
        uses_input_json,
        imps,
        span,
    }
}

fn parse_arms_from(
    source: &str,
    stripped_all: &str,
    comments_only: &str,
    restored_all: &str,
    start: usize,
) -> Option<(Vec<DispatchArm>, usize)> {
    let mut pos = start;
    let mut arms = Vec::new();
    loop {
        let rel_pipe = restored_all[pos..]
            .bytes()
            .position(|b| !b.is_ascii_whitespace())?;
        let pipe = pos + rel_pipe;
        let bytes = restored_all.as_bytes();
        if bytes[pipe] != b'|' || matches!(bytes.get(pipe + 1), Some(b'|' | b'>')) {
            return None;
        }
        let arrow = pipe + 1 + stripped_all[pipe + 1..].find("=>")?;
        let pat_comments = &comments_only[pipe + 1..arrow];
        let pat_code = &stripped_all[pipe + 1..arrow];
        let pat_trimmed = pat_comments.trim();
        if !pat_code.contains('|')
            && (pat_trimmed == "_" || parse_lean_ident_segment(pat_trimmed).is_some())
        {
            return Some((arms, horizontal_line_start(source, pipe)));
        }
        let routes = parse_arm_routes(pat_comments, pat_code)?;
        let outer_pipe_col = column_of_offset(source, pipe);
        let next_pipe = find_next_arm_pipe(source, stripped_all, arrow + 2, outer_pipe_col)?;
        let span_end = horizontal_line_start(source, next_pipe);
        if source[arrow + 2..span_end].trim().is_empty() {
            return None;
        }
        arms.push(build_dispatch_arm(
            source,
            restored_all,
            pipe,
            arrow,
            span_end,
            routes,
        ));
        pos = next_pipe;
    }
}

fn is_input_json_binder_at(subtokens: &[CodeTok<'_>], i: usize) -> Option<(usize, bool)> {
    let CodeTokKind::Word(w) = subtokens[i].kind else {
        return None;
    };
    let ident @ ("inputJson" | "_inputJson") = parse_lean_ident_segment(w)? else {
        return None;
    };
    let is_colon = matches!(
        subtokens.get(i + 1).map(|t| t.kind),
        Some(CodeTokKind::Colon)
    );
    let CodeTokKind::Word(ty) = subtokens.get(i + 2).map(|t| t.kind)? else {
        return None;
    };
    let is_json = matches!(
        canonical_lean_name(ty).as_deref(),
        Some("Json" | "Lean.Json")
    );
    let is_close = matches!(
        subtokens.get(i + 3).map(|t| t.kind),
        Some(CodeTokKind::Close)
    );
    (is_colon && is_json && is_close).then_some((w.len(), ident == "_inputJson"))
}

fn dispatch_input_binder_span(source: &str, stripped_all: &str) -> Option<(Range<usize>, bool)> {
    let restored = restore_escaped_idents(source, stripped_all);
    let tokens = lean_code_tokens_with_offsets(source, &restored);
    let def_idx = tokens
        .windows(2)
        .position(|w| w[0].2 == "def" && w[1].2 == "dispatchSpec")?;
    let sig_start = tokens[def_idx + 1].1;
    let body_offset = tokens[def_idx + 2..]
        .iter()
        .find(|(_, _, tok)| *tok == ":=" || tok.starts_with(":="))
        .map_or(source.len(), |&(s, _, _)| s);
    let sig_restored = &restored[sig_start..body_offset];
    let subtokens = code_subtokens(sig_restored, column_of_offset(source, sig_start));
    let mut depth = 0usize;
    for (i, tok) in subtokens.iter().enumerate() {
        match tok.kind {
            CodeTokKind::Open => depth += 1,
            CodeTokKind::Close => depth = depth.saturating_sub(1),
            CodeTokKind::Word(_) if depth == 1 => {
                if let Some((len, is_under)) = is_input_json_binder_at(&subtokens, i) {
                    let start = sig_start + tok.byte_offset;
                    return Some((start..start + len, is_under));
                }
            }
            _ => {}
        }
    }
    None
}

/// The dispatcher's input binder after arms were pruned. Pruning only removes uses, so an
/// `_inputJson` that built before stays, and `inputJson` becomes `_inputJson` only when the scope
/// tracker finds no remaining use. The tracker is never trusted to add a use, because a wrong
/// guess there breaks `lake build --wfail` on a file that built.
pub(super) fn settle_input_binder(source: &str) -> Result<String, String> {
    let stripped = strip_lean_comments_and_literals(source)?;
    let comments = strip_comments_keep_idents(source)?;
    let Some((_, has_underscore)) = dispatch_input_binder_span(source, &stripped) else {
        return Ok(source.to_owned());
    };
    if has_underscore {
        return Ok(source.to_owned());
    }
    let used = parse_dispatch_arms(source, &stripped, &comments)
        .is_none_or(|(arms, _)| arms.iter().any(|arm| arm.uses_input_json));
    Ok(rewrite_dispatch_input_binder(source, &stripped, used))
}

pub(super) fn rewrite_dispatch_input_binder(
    source: &str,
    stripped_all: &str,
    uses_input: bool,
) -> String {
    let Some((span, _)) = dispatch_input_binder_span(source, stripped_all) else {
        return source.to_owned();
    };
    let replacement = if uses_input {
        "inputJson"
    } else {
        "_inputJson"
    };
    if &source[span.clone()] == replacement {
        return source.to_owned();
    }
    format!(
        "{}{replacement}{}",
        &source[..span.start],
        &source[span.end..]
    )
}

pub(super) struct MainDispatch {
    pub(super) spec_imports: Vec<HeaderImport>,
    arms: Vec<DispatchArm>,
    /// Whether the oracle reads negative numbers, for features with an `Int` field.
    pub(super) signed: bool,
}

/// The line of `processLine` that rejects every negative number, and the one that leaves the
/// sign to the types of each field.
pub(super) const UNSIGNED_TOKENS: &str = "    validateRawNumberTokens false line\n";
pub(super) const SIGNED_TOKENS: &str = "    validateRawNumberTokens true line\n";

impl MainDispatch {
    /// The same routes, able to read the numbers of `features`, or `None` when one has no route.
    pub(super) fn covering(mut self, features: &[FeatureSpec]) -> Option<Self> {
        // Another feature may need the sign already, so it is never turned off here.
        self.signed |= features.iter().any(FeatureSpec::uses_int);
        let routed = features.iter().all(|feature| self.routes(feature));
        routed.then_some(self)
    }

    pub(super) fn routes(&self, feature: &FeatureSpec) -> bool {
        self.arms.iter().any(|arm| arm.matches_feature(feature))
    }

    pub(super) fn render(&self) -> String {
        let mut imports = vec![
            String::from("import Lean.Data.Json"),
            String::from("import Specs.OracleWire"),
        ];
        let mut seen_specs = BTreeSet::from([String::from("OracleWire")]);
        let mut seen_other = BTreeSet::from([String::from("import Lean.Data.Json")]);
        for imp in &self.spec_imports {
            if let Some(spec) = &imp.spec {
                if seen_specs.insert(spec.canonical_key.clone()) {
                    imports.push(imp.render_plain());
                }
            } else {
                let line = imp.render_plain();
                if seen_other.insert(line.clone()) {
                    imports.push(line);
                }
            }
        }
        let body_arms: Vec<&str> = self.arms.iter().map(DispatchArm::render).collect();
        let mut base = empty_generated_main_lean().replace(
            "import Lean.Data.Json\nimport Specs.OracleWire",
            &imports.join("\n"),
        );
        if self.arms.iter().any(|arm| arm.uses_input_json) {
            base = base.replace("(_inputJson : Json)", "(inputJson : Json)");
        }
        if self.signed {
            base = base.replace(UNSIGNED_TOKENS, SIGNED_TOKENS);
        }
        if body_arms.is_empty() {
            base
        } else {
            base.replace(
                "  match slug with\n",
                &format!("  match slug with\n{}\n", body_arms.join("\n")),
            )
        }
    }
}

pub(super) fn main_dispatch(
    source: &str,
    spec_sources: &[SpecSource],
    specs_entry: Option<&SpecsEntry>,
    active_modules: &BTreeSet<String>,
) -> Option<MainDispatch> {
    if !is_generated_bdd_main(source).ok()? {
        return None;
    }
    let stripped_all = strip_lean_comments_and_literals(source).ok()?;
    let comments_only = strip_comments_keep_idents(source).ok()?;
    let (preamble, header_imports, _) = parse_header(source, &stripped_all);
    if preamble.has_module {
        return None;
    }
    let reachable = validate_and_collect_reachable(
        preamble.has_module,
        &header_imports,
        specs_entry,
        spec_sources,
        active_modules,
        Path::new("formal/Main.lean"),
    )
    .ok()?;
    let (parsed_arms, _) = parse_dispatch_arms(source, &stripped_all, &comments_only)?;
    let uses_input = parsed_arms.iter().any(|arm| arm.uses_input_json);
    let (_, has_underscore) = dispatch_input_binder_span(source, &stripped_all)?;
    if uses_input == has_underscore {
        return None;
    }
    let reaches_a_spec = |arm: &DispatchArm| {
        !arm.imps.is_empty()
            && arm.imps.iter().all(|target| {
                target.fs_stem == "OracleWire"
                    || declares_eval_wire_target(
                        spec_sources,
                        &reachable,
                        active_modules,
                        target,
                        Some((source, &stripped_all)),
                    )
            })
    };
    let mut routes = BTreeSet::new();
    let sound = parsed_arms.iter().all(|arm| {
        reaches_a_spec(arm) && arm.routes.iter().all(|route| routes.insert(route.clone()))
    });
    if !sound {
        return None;
    }
    Some(MainDispatch {
        spec_imports: header_imports,
        arms: parsed_arms,
        signed: stripped_all
            .lines()
            .any(|line| line.trim() == SIGNED_TOKENS.trim()),
    })
}

pub(crate) struct MainRouteMap {
    pub(crate) entry: String,
    pub(crate) routes: std::collections::BTreeMap<String, Option<String>>,
    /// Set when no route of the entry can be credited to any spec, with the reason.
    pub(crate) unproven: Option<String>,
}

impl MainRouteMap {
    pub(crate) fn unproven(entry: &Path, reason: String) -> Self {
        Self {
            entry: entry.display().to_string(),
            routes: std::collections::BTreeMap::new(),
            unproven: Some(reason),
        }
    }
}

pub(super) struct TopDecl {
    pub(super) qualified: String,
    namespace: Vec<String>,
    pub(super) region: Range<usize>,
    pub(super) callees: Vec<String>,
}

enum DeclScope {
    Namespace(Vec<String>),
    Section,
}

fn open_namespace(scopes: &[DeclScope]) -> Vec<String> {
    scopes
        .iter()
        .filter_map(|scope| match scope {
            DeclScope::Namespace(parts) => Some(parts.iter().cloned()),
            DeclScope::Section => None,
        })
        .flatten()
        .collect()
}

pub(super) fn lean_name_parts(word: &str) -> Vec<String> {
    split_lean_dots(word)
        .unwrap_or_default()
        .into_iter()
        .filter_map(parse_lean_ident_segment)
        .map(canonical_lean_ident_segment)
        .collect()
}

/// Top-level `def` and `abbrev` declarations with their namespace, source span and the
/// identifiers they mention.
pub(super) fn top_level_decls(restored_all: &str) -> Vec<TopDecl> {
    let tokens = code_subtokens(restored_all, 0);
    let mut decls: Vec<TopDecl> = Vec::new();
    let mut scopes = Vec::new();
    let mut current: Option<TopDecl> = None;
    let mut close = |current: &mut Option<TopDecl>, end: usize| {
        if let Some(mut decl) = current.take() {
            decl.region.end = end;
            decls.push(decl);
        }
    };
    let mut i = 0;
    while i < tokens.len() {
        let tok = tokens[i];
        let next = tokens.get(i + 1).and_then(|t| match t.kind {
            CodeTokKind::Word(w) => Some(w),
            _ => None,
        });
        let CodeTokKind::Word(w) = tok.kind else {
            i += 1;
            continue;
        };
        match (w, next) {
            ("def" | "abbrev", Some(name)) => {
                close(&mut current, tok.byte_offset);
                let mut qualified = open_namespace(&scopes);
                qualified.extend(lean_name_parts(name));
                // Lean resolves a body of `def A.f` inside namespace `A` as well.
                let namespace = qualified[..qualified.len().saturating_sub(1)].to_vec();
                current = Some(TopDecl {
                    qualified: qualified.join("."),
                    namespace,
                    region: tok.byte_offset..restored_all.len(),
                    callees: Vec::new(),
                });
                i += 2;
                continue;
            }
            ("namespace", Some(name)) => {
                close(&mut current, tok.byte_offset);
                scopes.push(DeclScope::Namespace(lean_name_parts(name)));
                i += 2;
                continue;
            }
            ("section", _) => {
                close(&mut current, tok.byte_offset);
                scopes.push(DeclScope::Section);
            }
            ("end", _) if tok.col == 0 => {
                close(&mut current, tok.byte_offset);
                scopes.pop();
            }
            (
                "theorem" | "lemma" | "example" | "structure" | "inductive" | "class" | "instance"
                | "open" | "mutual" | "initialize" | "builtin_initialize",
                _,
            ) if tok.col == 0 => close(&mut current, tok.byte_offset),
            _ => {
                if let Some(decl) = current.as_mut() {
                    decl.callees.extend(
                        lean_ident_segments(w)
                            .into_iter()
                            .filter(|ident| !is_lean_keyword(ident))
                            .map(str::to_owned),
                    );
                }
            }
        }
        i += 1;
    }
    close(&mut current, restored_all.len());
    decls
}

/// Resolves an identifier used inside `namespace` the way Lean does for names declared in this
/// file: innermost namespace first, then the root. A name that only an `open` could supply stays
/// unresolved, because the declaration it reaches may live in another module.
fn resolve_decl<'a>(
    ident: &str,
    namespace: &[String],
    names: &'a BTreeSet<String>,
) -> Option<&'a String> {
    let key = canonical_lean_name(ident)?;
    if let Some(rooted) = key.strip_prefix("_root_.") {
        return names.get(rooted);
    }
    (0..=namespace.len()).rev().find_map(|depth| {
        let candidate = if depth == 0 {
            key.clone()
        } else {
            format!("{}.{key}", namespace[..depth].join("."))
        };
        names.get(&candidate)
    })
}

/// Every declaration of this file that `ident` could name, including through an `open`. Used to
/// over-approximate what `main` reaches, so an extra dispatcher is never missed.
fn decl_candidates<'a>(
    ident: &str,
    namespace: &[String],
    names: &'a BTreeSet<String>,
) -> Vec<&'a String> {
    let Some(key) = canonical_lean_name(ident) else {
        return Vec::new();
    };
    let suffix = format!(".{key}");
    let mut found: Vec<&String> = names
        .iter()
        .filter(|name| name.ends_with(&suffix))
        .collect();
    found.extend(resolve_decl(ident, namespace, names));
    found.sort();
    found.dedup();
    found
}

fn reachable_from_main<'a>(decls: &'a [TopDecl], names: &BTreeSet<String>) -> Vec<&'a TopDecl> {
    let mut seen = BTreeSet::from([String::from("main")]);
    let mut queue = vec![String::from("main")];
    while let Some(name) = queue.pop() {
        for decl in decls.iter().filter(|decl| decl.qualified == name) {
            for ident in &decl.callees {
                for callee in decl_candidates(ident, &decl.namespace, names) {
                    if seen.insert(callee.clone()) {
                        queue.push(callee.clone());
                    }
                }
            }
        }
    }
    decls
        .iter()
        .filter(|decl| seen.contains(&decl.qualified))
        .collect()
}

fn is_word(tok: Option<&CodeTok<'_>>, word: &str) -> bool {
    tok.is_some_and(|t| matches!(t.kind, CodeTokKind::Word(w) if w == word))
}

fn simple_ident(tok: Option<&CodeTok<'_>>) -> Option<String> {
    match tok?.kind {
        CodeTokKind::Word(w) => match lean_name_parts(w).as_slice() {
            [only] if !is_lean_keyword(only) => Some(only.clone()),
            _ => None,
        },
        _ => None,
    }
}

fn collect_paren_params(
    region: &str,
    tokens: &[CodeTok<'_>],
    i: &mut usize,
    params: &mut Vec<String>,
) {
    let explicit = region[tokens[*i].byte_offset..].starts_with('(');
    let mut depth = 1;
    let mut before_colon = true;
    *i += 1;
    while depth > 0 {
        let Some(inner) = tokens.get(*i) else {
            return;
        };
        match inner.kind {
            CodeTokKind::Open => depth += 1,
            CodeTokKind::Close => depth -= 1,
            CodeTokKind::Colon if depth == 1 => before_colon = false,
            CodeTokKind::Word(_) if depth == 1 && before_colon && explicit => {
                params.extend(simple_ident(Some(inner)));
            }
            _ => {}
        }
        *i += 1;
    }
}

/// Names of the explicit parameters of a declaration, in the order a call passes them.
fn explicit_params(region: &str, tokens: &[CodeTok<'_>]) -> Vec<String> {
    let mut params = Vec::new();
    let mut i = 2;
    while let Some(tok) = tokens.get(i) {
        match tok.kind {
            CodeTokKind::Assign | CodeTokKind::Colon => break,
            CodeTokKind::Open => {
                collect_paren_params(region, tokens, &mut i, &mut params);
                continue;
            }
            CodeTokKind::Word(_) => params.extend(simple_ident(Some(tok))),
            _ => {}
        }
        i += 1;
    }
    params
}

fn binder_positions(tokens: &[CodeTok<'_>], name: &str) -> Vec<usize> {
    (0..tokens.len())
        .filter(|&i| {
            simple_ident(tokens.get(i)).as_deref() == Some(name)
                && i > 0
                && (matches!(
                    tokens[i - 1].kind,
                    CodeTokKind::Word("let" | "fun" | "λ" | "have" | "for" | "mut")
                        | CodeTokKind::Pipe
                ) || (matches!(tokens[i - 1].kind, CodeTokKind::Open)
                    && matches!(tokens.get(i + 1).map(|t| t.kind), Some(CodeTokKind::Colon))))
        })
        .collect()
}

/// The oracle entry with comments removed, as code with literals kept and as code with literals
/// blanked. Both keep the byte offsets of the original source.
struct EntryCode<'a> {
    with_literals: &'a str,
    restored_all: &'a str,
}

/// The whitespace-normalized line holding the one `let name` binder of `decl`.
fn sole_let_line(
    entry: &EntryCode<'_>,
    decl: &TopDecl,
    tokens: &[CodeTok<'_>],
    name: &str,
) -> Option<String> {
    let [at] = binder_positions(tokens, name)[..] else {
        return None;
    };
    let binder = tokens.get(at.checked_sub(1)?)?;
    if !is_word(Some(binder), "let") {
        return None;
    }
    let code = entry.with_literals;
    let offset = decl.region.start + binder.byte_offset;
    let start = code[..offset].rfind('\n').map_or(0, |i| i + 1);
    let end = code[offset..].find('\n').map_or(code.len(), |i| offset + i);
    Some(
        code[start..end]
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" "),
    )
}

/// The parameter `j` from which `caller` binds `name` once, exactly as the generated oracle binds
/// the request's `spec` string: `let specJson ← getObjField "envelope" "spec" j` and then
/// `let name ← specJson.getStr?`.
fn envelope_slug_source(entry: &EntryCode<'_>, caller: &TopDecl, name: &str) -> Option<String> {
    let region = &entry.restored_all[caller.region.clone()];
    let tokens = code_subtokens(region, 0);
    let slug_line = sole_let_line(entry, caller, &tokens, name)?;
    let spec_json = slug_line
        .strip_prefix(&format!("let {name} ← "))
        .and_then(|rest| rest.strip_suffix(".getStr?"))?;
    envelope_field_source(entry, caller, spec_json, "spec")
}

/// The parameter `j` from which `caller` binds `name` once, exactly as the generated oracle does:
/// `let name ← getObjField "envelope" "<field>" j`, where the body never rebinds `j`.
fn envelope_field_source(
    entry: &EntryCode<'_>,
    caller: &TopDecl,
    name: &str,
    field: &str,
) -> Option<String> {
    let region = &entry.restored_all[caller.region.clone()];
    let tokens = code_subtokens(region, 0);
    let field_line = sole_let_line(entry, caller, &tokens, name)?;
    let body = tokens
        .iter()
        .position(|tok| matches!(tok.kind, CodeTokKind::Assign))
        .unwrap_or(tokens.len());
    explicit_params(region, &tokens).into_iter().find(|j| {
        binder_positions(&tokens[body..], j).is_empty()
            && ["", "OracleWire.", "Specs.OracleWire."].iter().any(|ns| {
                field_line == format!("let {name} ← {ns}getObjField \"envelope\" \"{field}\" {j}")
            })
    })
}

fn verify_dispatcher_callers(
    entry: &EntryCode<'_>,
    reachable: &[&TopDecl],
    names: &BTreeSet<String>,
    dispatcher_name: &str,
    index: usize,
) -> Result<(), String> {
    let mut calls = 0;
    for caller in reachable
        .iter()
        .filter(|decl| decl.qualified != dispatcher_name)
    {
        let region = &entry.restored_all[caller.region.clone()];
        let tokens = code_subtokens(region, 0);
        for (i, tok) in tokens.iter().enumerate() {
            let CodeTokKind::Word(word) = tok.kind else {
                continue;
            };
            if !decl_candidates(word, &caller.namespace, names)
                .iter()
                .any(|n| *n == dispatcher_name)
            {
                continue;
            }
            calls += 1;
            let args = call_args(region, &tokens, i, 2);
            let slug_source = args[index]
                .as_deref()
                .and_then(|slug| envelope_slug_source(entry, caller, slug));
            let Some(envelope) = slug_source else {
                return Err(format!(
                    "cannot prove that {} passes the request's `spec` string to {dispatcher_name} unchanged",
                    caller.qualified
                ));
            };
            let input_source = args[1 - index]
                .as_deref()
                .and_then(|input| envelope_field_source(entry, caller, input, "input"));
            if input_source.as_deref() != Some(envelope.as_str()) {
                return Err(format!(
                    "cannot prove that {} passes the request's `input` value to {dispatcher_name} unchanged",
                    caller.qualified
                ));
            }
            if !call_is_decl_result(region, &tokens, i, 2) {
                return Err(format!(
                    "{} does not return the result of {dispatcher_name} as its own, so parity cannot prove that each reply is the evaluator's result unchanged",
                    caller.qualified
                ));
            }
        }
    }
    if calls == 0 {
        return Err(format!(
            "no declaration reachable from `main` calls {dispatcher_name}"
        ));
    }
    Ok(())
}

/// Checks that the dispatcher is the generated one: a root declaration with two explicit
/// parameters, whose body is the route `match` on the one every caller binds to the request's
/// `spec` string as the generated oracle does, and whose result every caller returns unchanged.
/// Returns the other parameter, the request input.
fn dispatcher_input(
    entry: &EntryCode<'_>,
    reachable: &[&TopDecl],
    names: &BTreeSet<String>,
    dispatcher: &TopDecl,
    table: &RouteTable,
) -> Result<String, String> {
    let scrutinee = table.scrutinee.as_str();
    let name = &dispatcher.qualified;
    if !dispatcher.namespace.is_empty() {
        return Err(format!(
            "the route table {name} is declared inside a namespace"
        ));
    }
    let region = &entry.restored_all[dispatcher.region.clone()];
    let tokens = code_subtokens(region, 0);
    let params = explicit_params(region, &tokens);
    let index = params
        .iter()
        .position(|param| param == scrutinee)
        .ok_or_else(|| {
            format!("the route `match {scrutinee}` in {name} does not scrutinize a parameter")
        })?;
    let [first, second] = params.as_slice() else {
        return Err(format!("{name} does not take exactly a slug and an input"));
    };
    let input = if index == 0 { second } else { first };
    let body = tokens
        .iter()
        .position(|tok| matches!(tok.kind, CodeTokKind::Assign))
        .unwrap_or(tokens.len());
    if let Some(rebound) = [scrutinee, input.as_str()]
        .into_iter()
        .find(|param| !binder_positions(&tokens[body..], param).is_empty())
    {
        return Err(format!("{name} rebinds {rebound} before its route `match`"));
    }
    let body_is_route_match = tokens.get(body + 1).is_some_and(|tok| {
        matches!(tok.kind, CodeTokKind::Word("match"))
            && dispatcher.region.start + tok.byte_offset == table.match_offset
    });
    if !body_is_route_match {
        return Err(format!(
            "the body of {name} is not its route `match` alone, so parity cannot prove that it returns the evaluator's result unchanged"
        ));
    }
    verify_dispatcher_callers(entry, reachable, names, name, index)?;
    Ok(input.clone())
}

/// A reachable declaration that names a target declaration, a call or a function value alike.
struct Reference<'a> {
    decl: &'a TopDecl,
    tokens: Vec<CodeTok<'a>>,
    found: Vec<usize>,
    /// Whether every name found can only be the target. A name that another declaration could
    /// also resolve to, such as one in an enclosing namespace, proves nothing about the target.
    unique: bool,
}

/// Each reachable declaration that names `target`. The name `target` declares in its own
/// header is not a reference.
fn references<'a>(
    entry: &EntryCode<'a>,
    reachable: &[&'a TopDecl],
    names: &BTreeSet<String>,
    target: &str,
) -> Vec<Reference<'a>> {
    reachable
        .iter()
        .filter_map(|decl| {
            let tokens = code_subtokens(&entry.restored_all[decl.region.clone()], 0);
            let mut unique = true;
            let mut found: Vec<usize> = tokens
                .iter()
                .enumerate()
                .filter(|(_, tok)| {
                    let CodeTokKind::Word(word) = tok.kind else {
                        return false;
                    };
                    let candidates = decl_candidates(word, &decl.namespace, names);
                    let is_target = candidates.iter().any(|name| *name == target);
                    unique &= !is_target || candidates.len() == 1;
                    is_target
                })
                .map(|(at, _)| at)
                .collect();
            if decl.qualified == target && !found.is_empty() {
                found.remove(0);
            }
            (!found.is_empty()).then_some(Reference {
                decl,
                tokens,
                found,
                unique,
            })
        })
        .collect()
}

fn check_printer_reply(
    entry: &EntryCode<'_>,
    reachable: &[&TopDecl],
    names: &BTreeSet<String>,
    printer: &Reference<'_>,
    line_name: &str,
    unreached: &mut Option<String>,
) -> Result<(), String> {
    let prints = printer.unique
        && printer.found.iter().all(|&at| {
            printed_stream(&printer.tokens, at).is_some_and(|stream| {
                writes_to_stdout(
                    entry,
                    reachable,
                    names,
                    printer.decl,
                    &stream,
                    &mut BTreeSet::new(),
                )
            })
        });
    if !prints {
        return Err(format!(
            "{} does not print the result of {line_name} to standard output, so parity cannot prove that each reply is the evaluator's result unchanged",
            printer.decl.qualified
        ));
    }
    let loop_name = &printer.decl.qualified;
    let why = match generated_loop_fit(entry, printer) {
        LayoutFit::Generated => match main_fit(entry, reachable, names, printer.decl) {
            LayoutFit::Generated => None,
            LayoutFit::BodyOnly => Some(String::from(
                "main is not the entry point `bluffproof compile` generates",
            )),
            LayoutFit::Other => Some(format!(
                "main does not hand every request line to {loop_name}"
            )),
        },
        LayoutFit::BodyOnly => Some(format!(
            "{loop_name} is not the read loop `bluffproof compile` generates"
        )),
        LayoutFit::Other => Some(format!(
            "{loop_name} does not print the result of {line_name} for every request line"
        )),
    };
    if let Some(why) = why {
        unreached.get_or_insert(format!(
            "{why}, so parity cannot prove that each reply is the evaluator's result unchanged"
        ));
    }
    Ok(())
}

fn check_payload_caller(
    entry: &EntryCode<'_>,
    reachable: &[&TopDecl],
    names: &BTreeSet<String>,
    caller: &Reference<'_>,
    payload_name: &str,
    unreached: &mut Option<String>,
) -> Result<(), String> {
    let line = caller.decl;
    let region = &entry.restored_all[line.region.clone()];
    let proven = match caller.found[..] {
        [call] => caller.unique && is_compressed_reply(region, &caller.tokens, call),
        _ => false,
    };
    if !proven {
        return Err(no_compressed_reply(&line.qualified, payload_name));
    }
    let printers = references(entry, reachable, names, &line.qualified);
    if printers.is_empty() {
        return Err(format!(
            "no declaration reachable from `main` prints the result of {}",
            line.qualified
        ));
    }
    for printer in printers {
        check_printer_reply(
            entry,
            reachable,
            names,
            &printer,
            &line.qualified,
            unreached,
        )?;
    }
    Ok(())
}

/// Checks the reply path of the generated oracle after the dispatcher: each declaration that
/// returns the dispatcher's result, `processPayload`, is named only by the generated
/// `processLine`, which replies with the compressed `.ok` value, and each `processLine` is named
/// only where the loop prints its result to standard output.
fn reply_path(
    entry: &EntryCode<'_>,
    reachable: &[&TopDecl],
    names: &BTreeSet<String>,
    dispatcher: &TopDecl,
) -> Result<(), String> {
    let payloads: Vec<&TopDecl> = references(entry, reachable, names, &dispatcher.qualified)
        .into_iter()
        .map(|reference| reference.decl)
        .filter(|decl| decl.qualified != dispatcher.qualified)
        .collect();
    // Reported only after every other reply-path check, which names a more specific cause.
    let mut unreached = None;
    for payload in payloads {
        let name = &payload.qualified;
        let callers = references(entry, reachable, names, name);
        if callers.is_empty() {
            return Err(format!(
                "no declaration reachable from `main` replies with the result of {name}"
            ));
        }
        for caller in &callers {
            check_payload_caller(entry, reachable, names, caller, name, &mut unreached)?;
        }
    }
    unreached.map_or(Ok(()), Err)
}

fn no_compressed_reply(caller: &str, payload: &str) -> String {
    format!(
        "{caller} does not reply with the compressed result of {payload}, so parity cannot prove that each reply is the evaluator's result unchanged"
    )
}

fn skip_type_annotation(tokens: &[CodeTok<'_>], mut at: usize) -> usize {
    if matches!(tokens.get(at).map(|tok| tok.kind), Some(CodeTokKind::Colon)) {
        at += 1;
        while matches!(
            tokens.get(at).map(|tok| tok.kind),
            Some(CodeTokKind::Word(_))
        ) {
            at += 1;
        }
    }
    at
}

fn outcome_do_block_range(region: &str, tokens: &[CodeTok<'_>]) -> Option<(String, usize, usize)> {
    let body = tokens
        .iter()
        .position(|tok| matches!(tok.kind, CodeTokKind::Assign))?;
    let let_at = body + 1;
    let outcome =
        simple_ident(tokens.get(let_at + 1)).filter(|_| is_word(tokens.get(let_at), "let"))?;
    let at = skip_type_annotation(tokens, let_at + 2);
    let assigns = tokens.get(at).is_some_and(|tok| {
        matches!(tok.kind, CodeTokKind::Assign) && region[tok.byte_offset..].starts_with(":=")
    });
    if !assigns || !is_word(tokens.get(at + 1), "do") {
        return None;
    }
    let first = at + 2;
    let let_tok = tokens[let_at];
    let match_at = (first..tokens.len())
        .find(|&i| tokens[i].line > let_tok.line && tokens[i].col <= let_tok.col)?;
    let is_outcome_match = tokens[match_at].col == let_tok.col
        && is_word(tokens.get(match_at), "match")
        && is_word(tokens.get(match_at + 1), &outcome)
        && is_word(tokens.get(match_at + 2), "with");
    is_outcome_match.then_some((outcome, first, match_at))
}

fn ends_with_single_call(
    tokens: &[CodeTok<'_>],
    first: usize,
    match_at: usize,
    call: usize,
) -> bool {
    let block = &tokens[first..match_at];
    let ends_with_call = call >= first
        && match_at == call + 2
        && simple_ident(tokens.get(call + 1)).is_some()
        && tokens[call + 1].line == tokens[call].line
        && tokens[call].col == tokens[first].col
        && (call == first
            || ends_statement(&tokens[call - 1]) && tokens[call - 1].line < tokens[call].line);
    let returns_early = block
        .iter()
        .any(|tok| matches!(tok.kind, CodeTokKind::Word("return")));
    ends_with_call && !returns_early
}

/// Whether the declaration `tokens` is the generated `processLine` around its one reference at
/// `call`, read from the layout:
///
/// ```text
/// let outcome : Except String Json := do
///   <statements without `return`>
///   <call> j
/// match outcome with
/// | Except.ok out => out.compress
/// | Except.error msg => <error reply>
/// ```
fn is_compressed_reply(region: &str, tokens: &[CodeTok<'_>], call: usize) -> bool {
    let Some((outcome, first, match_at)) = outcome_do_block_range(region, tokens) else {
        return false;
    };
    if !ends_with_single_call(tokens, first, match_at, call)
        || binder_positions(tokens, &outcome).len() != 1
    {
        return false;
    }
    replies_with_compressed_ok(tokens, match_at + 3)
}

/// Whether the `match` arms from `arms_at` to the end of `tokens` are exactly
/// `| Except.ok out => out.compress` and an `| Except.error msg =>` arm, in either order.
fn replies_with_compressed_ok(tokens: &[CodeTok<'_>], arms_at: usize) -> bool {
    let word_at = |at: usize| match tokens.get(at).map(|tok| tok.kind) {
        Some(CodeTokKind::Word(word)) => Some(word),
        _ => None,
    };
    let Some(pipe) = tokens
        .get(arms_at)
        .filter(|tok| matches!(tok.kind, CodeTokKind::Pipe))
    else {
        return false;
    };
    let mut starts: Vec<usize> = (arms_at..tokens.len())
        .filter(|&i| {
            matches!(tokens[i].kind, CodeTokKind::Pipe)
                && tokens[i].col == pipe.col
                && (i == arms_at || tokens[i - 1].line < tokens[i].line)
        })
        .collect();
    starts.push(tokens.len());
    // The constructor and the binder it names, after the arm's `|`.
    let pattern = |arm: usize, ctor: &str| {
        let qualified = format!("Except.{ctor}");
        if word_at(arm + 1) == Some(qualified.as_str()) {
            Some(arm + 2)
        } else if matches!(
            tokens.get(arm + 1).map(|tok| tok.kind),
            Some(CodeTokKind::Op("."))
        ) && word_at(arm + 2) == Some(ctor)
        {
            Some(arm + 3)
        } else {
            None
        }
        .filter(|&binder| {
            matches!(
                tokens.get(binder + 1).map(|tok| tok.kind),
                Some(CodeTokKind::Arrow)
            )
        })
    };
    let ok_arm = |arm: usize, end: usize| {
        pattern(arm, "ok").is_some_and(|binder| {
            simple_ident(tokens.get(binder)).is_some_and(|out| {
                end == binder + 3 && word_at(binder + 2) == Some(format!("{out}.compress").as_str())
            })
        })
    };
    let error_arm = |arm: usize| pattern(arm, "error").is_some();
    match starts[..] {
        [a, b, end] => (ok_arm(a, b) && error_arm(b)) || (error_arm(a) && ok_arm(b, end)),
        _ => false,
    }
}

/// Whether a line ending in `tok` cannot continue onto the next line at the same column. Lean
/// reads a term left open by `else`, `<|`, `<*` or `=>` on from the next line, even at the
/// column of the `do` statements, so such a line and the next one are a single statement.
fn ends_statement(tok: &CodeTok<'_>) -> bool {
    match tok.kind {
        CodeTokKind::Word(word) => !is_lean_keyword(word),
        CodeTokKind::Close => true,
        _ => false,
    }
}

/// The stream `s` when the reference at `at` is the whole statement `s.putStrLn (<name> x)`.
fn printed_stream(tokens: &[CodeTok<'_>], at: usize) -> Option<String> {
    let put = at.checked_sub(2)?;
    let CodeTokKind::Word(word) = tokens[put].kind else {
        return None;
    };
    let stream = word.strip_suffix(".putStrLn")?;
    let paren = matches!(tokens[put + 1].kind, CodeTokKind::Open);
    let closes = tokens
        .get(at + 2)
        .is_some_and(|tok| matches!(tok.kind, CodeTokKind::Close));
    let starts_line = put == 0 || tokens[put - 1].line < tokens[put].line;
    let ends_line = tokens
        .get(at + 3)
        .is_none_or(|next| next.line > tokens[at + 2].line);
    let simple = matches!(lean_name_parts(stream).as_slice(), [only] if !is_lean_keyword(only));
    let whole = simple
        && paren
        && closes
        && starts_line
        && ends_line
        && simple_ident(tokens.get(at + 1)).is_some()
        && tokens[at + 1].line == tokens[put].line;
    whole.then(|| stream.to_owned())
}

/// The read loop of the generated oracle, in upper case where a name may differ. `REPLY` is the
/// reply function, such as `processLine`. Any other path through a loop, a dead branch, an early
/// exit or a print after the recursive call, could answer a request line without the reply.
pub(super) const GENERATED_LOOP: &str = "\
def LOOP (STDIN STDOUT : IO.FS.Stream) : IO Unit := do
  let LINE ← STDIN.getLine
  if LINE.isEmpty then
    pure ()
  else
    let TRIMMED := LINE.trimAscii.toString
    if TRIMMED.isEmpty then
      STDOUT.putStrLn (Json.mkObj [(\"error\", toJson \"empty request line\")]).compress
      STDOUT.flush
    else
      STDOUT.putStrLn (REPLY TRIMMED)
      STDOUT.flush
    LOOP STDIN STDOUT
";

/// The generated loop without the empty-line reply, the shape hand-written oracles and test
/// fixtures use.
const UNGUARDED_LOOP: &str = "\
def LOOP (STDIN STDOUT : IO.FS.Stream) : IO Unit := do
  let LINE ← STDIN.getLine
  if LINE.isEmpty then
    pure ()
  else
    let TRIMMED := LINE.trimAscii.toString
    STDOUT.putStrLn (REPLY TRIMMED)
    STDOUT.flush
    LOOP STDIN STDOUT
";

pub(super) const GENERATED_MAIN: &str = "\
def main : IO Unit := do
  let STDIN ← IO.getStdin
  let STDOUT ← IO.getStdout
  LOOP STDIN STDOUT
";

const LAYOUT_NAMES: [&str; 6] = ["LOOP", "STDIN", "STDOUT", "LINE", "TRIMMED", "REPLY"];

/// Modifiers of the next declaration, which the region of a declaration ends with.
const DECL_MODIFIERS: [&str; 5] = ["private", "protected", "partial", "noncomputable", "unsafe"];

/// How a declaration compares with a generated layout. `BodyOnly` is a declaration whose `do`
/// block is the layout's but whose signature or trailing commands differ, which cannot change
/// the lines that reach the print, so it is reported as a shape mismatch.
enum LayoutFit {
    Generated,
    BodyOnly,
    Other,
}

/// How `printer`, which prints the reply function it names, compares with the generated read
/// loop.
fn generated_loop_fit(entry: &EntryCode<'_>, printer: &Reference<'_>) -> LayoutFit {
    let [at] = printer.found[..] else {
        return LayoutFit::Other;
    };
    let CodeTokKind::Word(reply) = printer.tokens[at].kind else {
        return LayoutFit::Other;
    };
    let code = &entry.with_literals[printer.decl.region.clone()];
    let fits = |body_only: bool| {
        [GENERATED_LOOP, UNGUARDED_LOOP].into_iter().any(|layout| {
            let bound = std::collections::BTreeMap::from([("REPLY", reply)]);
            if body_only {
                match_layout_body(code, layout, bound)
            } else {
                match_layout(code, layout, bound)
            }
            .is_some_and(|names| names.get("LOOP").is_some_and(|name| *name != reply))
        })
    };
    if fits(false) {
        LayoutFit::Generated
    } else if fits(true) {
        LayoutFit::BodyOnly
    } else {
        LayoutFit::Other
    }
}

/// How `main` compares with the generated entry point. Only `main` and `loop` itself may name
/// `loop`, and `main` only in its call.
fn main_fit(
    entry: &EntryCode<'_>,
    reachable: &[&TopDecl],
    names: &BTreeSet<String>,
    loop_decl: &TopDecl,
) -> LayoutFit {
    let callers = references(entry, reachable, names, &loop_decl.qualified);
    let mut fit = None;
    for caller in &callers {
        if caller.decl.qualified == loop_decl.qualified {
            continue;
        }
        if caller.decl.qualified != "main" || !caller.unique || fit.is_some() {
            return LayoutFit::Other;
        }
        let [at] = caller.found[..] else {
            return LayoutFit::Other;
        };
        let CodeTokKind::Word(name) = caller.tokens[at].kind else {
            return LayoutFit::Other;
        };
        let code = &entry.with_literals[caller.decl.region.clone()];
        let want = code_subtokens(GENERATED_MAIN, 0);
        // The call is the first of the last three tokens, `LOOP STDIN STDOUT`.
        let call = want.len() - 3;
        let bound = || std::collections::BTreeMap::from([("LOOP", name)]);
        let body_call =
            body_start(GENERATED_MAIN, &want).zip(body_start(code, &code_subtokens(code, 0)));
        fit = Some(
            if at == call && match_layout(code, GENERATED_MAIN, bound()).is_some() {
                LayoutFit::Generated
            } else if body_call
                .is_some_and(|(want_body, got_body)| at + want_body == call + got_body)
                && match_layout_body(code, GENERATED_MAIN, bound()).is_some()
            {
                LayoutFit::BodyOnly
            } else {
                return LayoutFit::Other;
            },
        );
    }
    fit.unwrap_or(LayoutFit::Other)
}

/// The index of the first token after the first `:= do` of `tokens`, read from `src`.
fn body_start(src: &str, tokens: &[CodeTok<'_>]) -> Option<usize> {
    tokens
        .windows(2)
        .position(|pair| {
            matches!(pair[0].kind, CodeTokKind::Assign)
                && src[pair[0].byte_offset..].starts_with(":=")
                && matches!(pair[1].kind, CodeTokKind::Word("do"))
        })
        .map(|at| at + 2)
}

/// The names `code` gives the upper-case names of `layout` when it is `layout` token for token:
/// the same words, symbols and literals, the same line breaks, the same spacing within a line
/// and the same order of line indents, so that Lean reads the same blocks. Distinct names stay
/// distinct. Only the modifiers of the next declaration may follow.
pub(super) fn match_layout<'a>(
    code: &'a str,
    layout: &str,
    bound: std::collections::BTreeMap<&'static str, &'a str>,
) -> Option<std::collections::BTreeMap<&'static str, &'a str>> {
    let want = code_subtokens(layout, 0);
    let got = code_subtokens(code, 0);
    if got.len() < want.len() {
        return None;
    }
    let (got, rest) = got.split_at(want.len());
    let tail_ok = rest
        .first()
        .is_none_or(|first| first.col == 0 && line_first_after(got, first))
        && rest
            .iter()
            .all(|tok| matches!(tok.kind, CodeTokKind::Word(w) if DECL_MODIFIERS.contains(&w)));
    if !tail_ok {
        return None;
    }
    same_tokens(layout, &want, code, got, bound)
}

/// Like `match_layout` for the `do` block of `layout` alone: what comes before the block may
/// differ, and so may what follows it from the next line at column 0, past the end of the block.
fn match_layout_body<'a>(
    code: &'a str,
    layout: &str,
    bound: std::collections::BTreeMap<&'static str, &'a str>,
) -> Option<std::collections::BTreeMap<&'static str, &'a str>> {
    let want = code_subtokens(layout, 0);
    let got = code_subtokens(code, 0);
    let want = &want[body_start(layout, &want)?..];
    let got = &got[body_start(code, &got)?..];
    if got.len() < want.len() {
        return None;
    }
    let (got, rest) = got.split_at(want.len());
    let ends_block = rest
        .first()
        .is_none_or(|first| first.col == 0 && line_first_after(got, first));
    if !ends_block {
        return None;
    }
    same_tokens(layout, want, code, got, bound)
}

/// The names `got`, tokens of `code`, gives the upper-case names of `want`, tokens of `layout`,
/// when the two are the same token for token, line for line and in the order of their indents.
fn same_tokens<'a>(
    layout: &str,
    want: &[CodeTok<'_>],
    code: &'a str,
    got: &[CodeTok<'a>],
    mut bound: std::collections::BTreeMap<&'static str, &'a str>,
) -> Option<std::collections::BTreeMap<&'static str, &'a str>> {
    for (i, (w, g)) in want.iter().zip(got).enumerate() {
        let same = match (w.kind, g.kind) {
            (CodeTokKind::Word(pattern), CodeTokKind::Word(word)) => {
                bind_layout_word(pattern, word, &mut bound)
            }
            (CodeTokKind::Op(a), CodeTokKind::Op(b)) => a == b,
            (a, b) => {
                std::mem::discriminant(&a) == std::mem::discriminant(&b)
                    && layout[w.byte_offset..].chars().next()
                        == code[g.byte_offset..].chars().next()
            }
        };
        if !same {
            return None;
        }
        if i > 0 {
            let same_line = |toks: &[CodeTok<'_>]| toks[i].line == toks[i - 1].line;
            if same_line(want) != same_line(got) {
                return None;
            }
            if same_line(got)
                && layout[token_end(layout, &want[i - 1])..w.byte_offset]
                    != code[token_end(code, &got[i - 1])..g.byte_offset]
            {
                return None;
            }
        }
    }
    let starts: Vec<usize> = (0..want.len())
        .filter(|&i| i == 0 || want[i].line != want[i - 1].line)
        .collect();
    let indents_agree = starts.iter().all(|&a| {
        starts
            .iter()
            .all(|&b| want[a].col.cmp(&want[b].col) == got[a].col.cmp(&got[b].col))
    });
    indents_agree.then_some(bound)
}

fn line_first_after(matched: &[CodeTok<'_>], next: &CodeTok<'_>) -> bool {
    matched.last().is_none_or(|last| last.line < next.line)
}

/// The byte just past the token `tok` of `src`.
fn token_end(src: &str, tok: &CodeTok<'_>) -> usize {
    let len = match tok.kind {
        CodeTokKind::Word(text) | CodeTokKind::Op(text) => text.len(),
        _ if src[tok.byte_offset..].starts_with(":=")
            || src[tok.byte_offset..].starts_with("=>") =>
        {
            2
        }
        _ => src[tok.byte_offset..]
            .chars()
            .next()
            .map_or(0, char::len_utf8),
    };
    tok.byte_offset + len
}

/// Whether `word` matches the layout word `pattern`. An upper-case name in the first segment of
/// `pattern` matches a plain identifier, the same one at every use and a different one from
/// every other name.
fn bind_layout_word<'a>(
    pattern: &str,
    word: &'a str,
    bound: &mut std::collections::BTreeMap<&'static str, &'a str>,
) -> bool {
    let (head, rest) = pattern
        .split_once('.')
        .map_or((pattern, None), |(head, rest)| (head, Some(rest)));
    let Some(&slot) = LAYOUT_NAMES.iter().find(|name| **name == head) else {
        return pattern == word;
    };
    let (name, word_rest) = match rest {
        None => (word, None),
        Some(_) => match word.split_once('.') {
            Some((name, word_rest)) => (name, Some(word_rest)),
            None => return false,
        },
    };
    let plain = matches!(lean_name_parts(name).as_slice(), [only] if only == name && !is_lean_keyword(name));
    if rest != word_rest || !plain {
        return false;
    }
    match bound.get(slot) {
        Some(known) => *known == name,
        None if bound.values().any(|known| *known == name) => false,
        None => {
            bound.insert(slot, name);
            true
        }
    }
}

/// Whether `stream` in `decl` is the process's standard output: bound once by
/// `let stream ← IO.getStdout`, or a parameter that every call of `decl` passes such a stream.
/// A recursive call that passes the parameter on is assumed to keep it.
fn writes_to_stdout(
    entry: &EntryCode<'_>,
    reachable: &[&TopDecl],
    names: &BTreeSet<String>,
    decl: &TopDecl,
    stream: &str,
    visiting: &mut BTreeSet<(String, String)>,
) -> bool {
    if !visiting.insert((decl.qualified.clone(), stream.to_owned())) {
        return true;
    }
    let region = &entry.restored_all[decl.region.clone()];
    let tokens = code_subtokens(region, 0);
    let body = tokens
        .iter()
        .position(|tok| matches!(tok.kind, CodeTokKind::Assign))
        .unwrap_or(tokens.len());
    match binder_positions(&tokens[body..], stream).len() {
        0 => {}
        1 => {
            return sole_let_line(entry, decl, &tokens, stream)
                .is_some_and(|line| line == format!("let {stream} ← IO.getStdout"));
        }
        _ => return false,
    }
    let params = explicit_params(region, &tokens);
    let Some(index) = params.iter().position(|param| param == stream) else {
        return false;
    };
    let callers = references(entry, reachable, names, &decl.qualified);
    !callers.is_empty()
        && callers.into_iter().all(|caller| {
            let region = &entry.restored_all[caller.decl.region.clone()];
            caller.unique
                && caller.found.into_iter().all(|at| {
                    call_args(region, &caller.tokens, at, params.len())[index]
                        .as_deref()
                        .is_some_and(|passed| {
                            writes_to_stdout(entry, reachable, names, caller.decl, passed, visiting)
                        })
                })
        })
}

fn call_span(
    region: &str,
    tokens: &[CodeTok<'_>],
    callee: usize,
    count: usize,
) -> Option<(usize, usize)> {
    let is_paren = |at: usize| {
        tokens.get(at).is_some_and(|tok| {
            matches!(tok.kind, CodeTokKind::Open) && region[tok.byte_offset..].starts_with('(')
        })
    };
    let is_close = |at: usize| {
        tokens
            .get(at)
            .is_some_and(|tok| matches!(tok.kind, CodeTokKind::Close))
    };
    let outer = (0..callee).rev().take_while(|&at| is_paren(at)).count();
    let start = callee - outer;
    let mut end = callee + 1;
    for _ in 0..count {
        let mut depth = 0;
        while is_paren(end) {
            depth += 1;
            end += 1;
        }
        simple_ident(tokens.get(end))?;
        end += 1;
        for _ in 0..depth {
            if !is_close(end) {
                return None;
            }
            end += 1;
        }
    }
    for _ in 0..outer {
        if !is_close(end) {
            return None;
        }
        end += 1;
    }
    Some((start, end))
}

fn has_balanced_parens_before(tokens: &[CodeTok<'_>], body: usize, start: usize) -> bool {
    let mut depth = 0_i32;
    for tok in &tokens[body + 1..start] {
        match tok.kind {
            CodeTokKind::Open => depth += 1,
            CodeTokKind::Close => depth -= 1,
            _ => {}
        }
    }
    depth == 0
}

/// Whether the call to `tokens[callee]` with `count` plain arguments is the whole result of the
/// declaration `tokens` come from. The call must sit in tail position, read from the layout: the
/// last statement of a `do` block, a `then` or `else` branch, or a `match` arm, each in turn in
/// tail position, up to the body. After the call only the closing branches of those constructs
/// (`else`, another arm) and the next top-level command may follow. Anything that could use the
/// result, such as `match`, `<$>`, `>>=`, `|>.`, a wrapping call, a binding, a later statement or
/// a `return`, fails. Branches that never reach the call are not checked.
fn call_is_decl_result(region: &str, tokens: &[CodeTok<'_>], callee: usize, count: usize) -> bool {
    let Some((start, end)) = call_span(region, tokens, callee, count) else {
        return false;
    };
    let Some(body) = tokens
        .iter()
        .position(|tok| matches!(tok.kind, CodeTokKind::Assign))
    else {
        return false;
    };
    let returns_early = tokens
        .iter()
        .any(|tok| matches!(tok.kind, CodeTokKind::Word("return")));
    if start <= body || returns_early {
        return false;
    }
    has_balanced_parens_before(tokens, body, start)
        && nothing_follows_tail(tokens, start, end)
        && tail_chain(tokens, body, start)
}

fn line_first(tokens: &[CodeTok<'_>], at: usize) -> bool {
    at == 0 || tokens[at - 1].line < tokens[at].line
}

/// Whether only the branches that close the constructs around the tail span `start..end` follow
/// it: each later line that starts at or left of the innermost open column is an `else` or a
/// `match` arm, until the next top-level command in column 0.
fn nothing_follows_tail(tokens: &[CodeTok<'_>], start: usize, end: usize) -> bool {
    let mut open_col = tokens[start].col;
    for (offset, tok) in tokens[end..].iter().enumerate() {
        let at = end + offset;
        let first = line_first(tokens, at);
        if offset == 0 && (!first || tok.col > open_col) {
            return false;
        }
        if !first || tok.col > open_col {
            continue;
        }
        match tok.kind {
            CodeTokKind::Word(_) | CodeTokKind::Op(_) if tok.col == 0 => {
                return matches!(tok.kind, CodeTokKind::Word(_))
                    || matches!(tok.kind, CodeTokKind::Op(op) if op.starts_with('@'));
            }
            CodeTokKind::Word("else") | CodeTokKind::Pipe => open_col = tok.col,
            _ => return false,
        }
    }
    true
}

fn tail_word(tokens: &[CodeTok<'_>], at: usize, wanted: &str) -> bool {
    tokens
        .get(at)
        .is_some_and(|tok| matches!(tok.kind, CodeTokKind::Word(w) if w == wanted))
}

fn tail_line_start(tokens: &[CodeTok<'_>], at: usize) -> usize {
    (0..=at).rev().find(|&i| line_first(tokens, i)).unwrap_or(0)
}

/// The `if` an `else` at the start of its line closes: the nearest earlier line that starts in
/// the same column with `if`, past `else if` lines of the same chain.
fn tail_if_of_else(tokens: &[CodeTok<'_>], at: usize) -> Option<usize> {
    let col = tokens[at].col;
    (0..at)
        .rev()
        .filter(|&i| line_first(tokens, i) && tokens[i].col <= col)
        .find(|&i| !(tokens[i].col == col && tail_word(tokens, i, "else")))
        .filter(|&i| tokens[i].col == col && tail_word(tokens, i, "if"))
}

fn tail_match_of_arrow(tokens: &[CodeTok<'_>], opener: usize) -> Option<usize> {
    let arm = tail_line_start(tokens, opener);
    if !matches!(tokens[arm].kind, CodeTokKind::Pipe) {
        return None;
    }
    let col = tokens[arm].col;
    (0..arm)
        .rev()
        .filter(|&i| line_first(tokens, i) && tokens[i].col <= col)
        .find(|&i| !(tokens[i].col == col && matches!(tokens[i].kind, CodeTokKind::Pipe)))
        .filter(|&i| tail_word(tokens, i, "match"))
}

fn prev_tok_ends_statement(tok: &CodeTok<'_>) -> bool {
    // A statement continues onto the next line after an operator, a binder or a
    // keyword, so only a word or a closing bracket ends the one before.
    match tok.kind {
        CodeTokKind::Word(w) => !lean_name_parts(w)
            .first()
            .is_some_and(|part| is_lean_keyword(part)),
        CodeTokKind::Close => true,
        _ => false,
    }
}

fn tail_opener(tokens: &[CodeTok<'_>], head: usize) -> Option<usize> {
    let prev = head.checked_sub(1)?;
    if tokens[prev].line == tokens[head].line {
        return Some(prev);
    }
    let col = tokens[head].col;
    let mut first = head;
    for at in (0..head).rev().filter(|&at| line_first(tokens, at)) {
        match tokens[at].col.cmp(&col) {
            std::cmp::Ordering::Greater => {}
            std::cmp::Ordering::Equal => first = at,
            std::cmp::Ordering::Less => break,
        }
    }
    if head != first && !prev_tok_ends_statement(&tokens[prev]) {
        return None;
    }
    first.checked_sub(1)
}

enum TailStep {
    Done(bool),
    Parent(usize),
}

fn tail_then_parent(tokens: &[CodeTok<'_>], opener: usize) -> TailStep {
    let at = tail_line_start(tokens, opener);
    let next = if tail_word(tokens, at, "if") {
        Some(at)
    } else if tail_word(tokens, at, "else") {
        tail_if_of_else(tokens, at)
    } else {
        None
    };
    next.map_or(TailStep::Done(false), TailStep::Parent)
}

fn tail_step_parent(tokens: &[CodeTok<'_>], body: usize, opener: usize) -> TailStep {
    match tokens[opener].kind {
        CodeTokKind::Assign => TailStep::Done(opener == body),
        CodeTokKind::Word("do") if opener == body + 1 => TailStep::Done(true),
        CodeTokKind::Word("do") => TailStep::Parent(opener),
        CodeTokKind::Word("then") => tail_then_parent(tokens, opener),
        CodeTokKind::Word("else") if line_first(tokens, opener) => {
            tail_if_of_else(tokens, opener).map_or(TailStep::Done(false), TailStep::Parent)
        }
        CodeTokKind::Arrow => {
            tail_match_of_arrow(tokens, opener).map_or(TailStep::Done(false), TailStep::Parent)
        }
        _ => TailStep::Done(false),
    }
}

/// Whether the expression that starts at `tokens[head]` is the declaration's result: walks out
/// through the blocks and branches that hold it until it reaches the body `:=` at `body`.
fn tail_chain(tokens: &[CodeTok<'_>], body: usize, mut head: usize) -> bool {
    loop {
        let Some(opener) = tail_opener(tokens, head) else {
            return false;
        };
        match tail_step_parent(tokens, body, opener) {
            TailStep::Done(res) => return res,
            TailStep::Parent(next) => head = next,
        }
    }
}

/// The `count` arguments of the call to `tokens[callee]`. An argument is `Some` when it is a plain
/// identifier, bare or wrapped in parentheses only, followed by the next argument or, for the last
/// one, by the end of the call: `(slug)` passes the same binding as `slug`, while `(f slug)`,
/// `(slug).field` or `slug |>.f` pass something else. After the first argument that is not plain,
/// every argument is `None`. Parentheses around the whole call are allowed. This checks the
/// arguments only. `call_is_decl_result` checks what the caller does with the result.
fn call_args(
    region: &str,
    tokens: &[CodeTok<'_>],
    callee: usize,
    count: usize,
) -> Vec<Option<String>> {
    let is_paren = |tok: &CodeTok<'_>| {
        matches!(tok.kind, CodeTokKind::Open) && region[tok.byte_offset..].starts_with('(')
    };
    let closes = |at: &mut usize, depth: usize| {
        for _ in 0..depth {
            if !tokens
                .get(*at)
                .is_some_and(|tok| matches!(tok.kind, CodeTokKind::Close))
            {
                return false;
            }
            *at += 1;
        }
        true
    };
    let plain_arg = |mut at: usize| {
        let mut depth = 0;
        while tokens.get(at).is_some_and(is_paren) {
            depth += 1;
            at += 1;
        }
        let name = simple_ident(tokens.get(at))?;
        at += 1;
        closes(&mut at, depth).then_some((name, at))
    };
    let outer = tokens[..callee]
        .iter()
        .rev()
        .take_while(|tok| is_paren(tok))
        .count();
    let ends_call = |mut at: usize| {
        if !closes(&mut at, outer) {
            return false;
        }
        let last_line = at
            .checked_sub(1)
            .and_then(|prev| tokens.get(prev))
            .map(|tok| tok.line);
        tokens.get(at).is_none_or(|next| match next.kind {
            CodeTokKind::Pipe | CodeTokKind::Semi => true,
            CodeTokKind::Word(word) => Some(next.line) > last_line || word == "else",
            _ => false,
        })
    };
    let mut args = vec![None; count];
    let mut at = callee + 1;
    for (slot, arg) in args.iter_mut().enumerate() {
        let Some((name, next)) = plain_arg(at) else {
            break;
        };
        let follows = if slot + 1 < count {
            tokens
                .get(next)
                .is_some_and(|tok| is_paren(tok) || matches!(tok.kind, CodeTokKind::Word(_)))
        } else {
            ends_call(next)
        };
        if !follows {
            break;
        }
        *arg = Some(name);
        at = next;
    }
    args
}

/// The spec module a route arm evaluates, when its right-hand side is the generated call
/// `Specs.<Module>.evalWireJson <input>` on the dispatcher's own input parameter. Custom helpers
/// are not credited, whatever they call.
fn arm_owner(arm: &DispatchArm, input: &str) -> Option<SpecImport> {
    let mut words = Vec::new();
    for tok in code_subtokens(&arm.rhs_code, 0) {
        match tok.kind {
            CodeTokKind::Word(w) => words.push(w),
            CodeTokKind::Open | CodeTokKind::Close | CodeTokKind::Op("<|" | "$") => {}
            _ => return None,
        }
    }
    let [callee, arg] = words[..] else {
        return None;
    };
    if !matches!(lean_name_parts(arg).as_slice(), [only] if only == input) {
        return None;
    }
    split_eval_wire_ref(callee).filter(|target| target.fs_stem != "OracleWire")
}

/// Checks every branch of the route `match`, not only the arms parity credits: each string arm
/// must be the generated evaluator call, no route may appear in two arms, and the catch-all must
/// be the generated unknown-route error. Lean runs the first arm that matches, so a constant arm
/// or catch-all could otherwise answer a request that the credited arm never sees.
fn check_route_branches(
    entry: &EntryCode<'_>,
    dispatcher: &TopDecl,
    table: &RouteTable,
    input: &str,
) -> Result<(), String> {
    let name = &dispatcher.qualified;
    let not_a_route = || {
        format!(
            "{name} has a branch that is not a route to a spec evaluator or the unknown-route error, so parity cannot prove that each reply comes from the evaluator"
        )
    };
    let mut seen = BTreeSet::new();
    for arm in &table.arms {
        if arm_owner(arm, input).is_none() {
            return Err(not_a_route());
        }
        if let Some(route) = arm.routes.iter().find(|route| !seen.insert(route.as_str())) {
            return Err(format!(
                "{name} matches {route:?} in more than one branch, so parity cannot prove which branch replies"
            ));
        }
    }
    let fallback_start = table
        .arms
        .last()
        .map_or(table.match_offset, |arm| arm.span.end);
    let fallback = entry
        .with_literals
        .get(fallback_start..dispatcher.region.end)
        .unwrap_or_default();
    if split_next_decl_header(fallback).is_some_and(is_unknown_route_error) {
        Ok(())
    } else {
        Err(not_a_route())
    }
}

/// The catch-all arm without the start of the next declaration. A declaration region ends at
/// the next `def` keyword, so it also holds that declaration's modifiers and attributes, such as
/// the `private` before the generated `processPayload`. Anything else after the arm stays in it.
fn split_next_decl_header(fallback: &str) -> Option<&str> {
    let first_line = fallback.find('\n').map_or(fallback.len(), |at| at + 1);
    let header = fallback[first_line..]
        .match_indices('\n')
        .map(|(at, _)| first_line + at + 1)
        .chain(std::iter::once(first_line))
        .filter(|&at| fallback[at..].starts_with(|ch: char| !ch.is_whitespace()))
        .min()
        .unwrap_or(fallback.len());
    let is_header_line = |line: &str| {
        let line = line.trim();
        (line.starts_with("@[") && line.ends_with(']'))
            || line.split_whitespace().all(|word| {
                matches!(
                    word,
                    "private" | "protected" | "partial" | "noncomputable" | "unsafe" | "nonrec"
                )
            })
    };
    fallback[header..]
        .lines()
        .all(is_header_line)
        .then(|| &fallback[..header])
}

/// Whether `arm` is the catch-all the generator writes, up to its message:
/// `| other => Except.error s!"unknown spec '{other}'"`, or a `_` pattern and a plain string.
fn is_unknown_route_error(arm: &str) -> bool {
    let Some((pattern, reply)) = arm
        .trim()
        .strip_prefix('|')
        .and_then(|a| a.split_once("=>"))
    else {
        return false;
    };
    let pattern = pattern.trim();
    if pattern != "_"
        && simple_ident(code_subtokens(pattern, 0).first()).as_deref() != Some(pattern)
    {
        return false;
    }
    let Some(message) = reply.trim().strip_prefix("Except.error") else {
        return false;
    };
    if !message.starts_with(char::is_whitespace) {
        return false;
    }
    let message = message.trim_start();
    if let Some(body) = message
        .strip_prefix("s!\"")
        .and_then(|rest| rest.strip_suffix('"'))
    {
        // Holes may hold only a plain name, so no hole can hide a nested string or a call.
        return !body.contains(['"', '\\'])
            && body.split('{').skip(1).all(|hole| {
                hole.split_once('}').is_some_and(|(name, _)| {
                    simple_ident(code_subtokens(name, 0).first()).as_deref() == Some(name)
                })
            })
            && body.matches('{').count() == body.matches('}').count();
    }
    message
        .strip_prefix('"')
        .and_then(|rest| rest.strip_suffix('"'))
        .is_some_and(|body| decode_lean_string(body).is_some())
}

/// The spec sources and imports a route proof reads, taken from the `Specs` directory Lake builds.
struct EntrySpecs {
    sources: Vec<SpecSource>,
    root_entry: Option<SpecsEntry>,
    has_module: bool,
    imports: Vec<HeaderImport>,
}

impl EntrySpecs {
    fn load(specs_root: &Path, source: &str, stripped_all: &str) -> Result<Self, String> {
        let (preamble, imports, _) = parse_header(source, stripped_all);
        let root_entry = match specs_root.parent() {
            Some(dir) => load_specs_entry(dir)?,
            None => None,
        };
        Ok(Self {
            sources: load_spec_sources(specs_root)?,
            root_entry,
            has_module: preamble.has_module,
            imports,
        })
    }

    fn reach(&self, imports: &[HeaderImport]) -> Result<ReachableSpecs, String> {
        collect_pruning_reachability(
            self.has_module,
            imports,
            self.root_entry.as_ref(),
            &self.sources,
        )
    }

    /// The first non-public declaration an arm names that only an `import all` makes visible,
    /// with that import. Parity credits no route through such a declaration, whether it is a
    /// private `evalWireJson` or another helper.
    fn private_through_import_all(
        &self,
        arms: &[DispatchArm],
    ) -> Result<Option<(String, String)>, String> {
        if !self.has_module || !self.imports.iter().any(|imp| imp.has_all) {
            return Ok(None);
        }
        let with_all = self.reach(&self.imports)?;
        let plain: Vec<HeaderImport> = self
            .imports
            .iter()
            .map(|imp| HeaderImport {
                has_all: false,
                ..imp.clone()
            })
            .collect();
        let without_all = self.reach(&plain)?;
        for arm in arms {
            for tok in code_subtokens(&arm.rhs_code, 0) {
                let CodeTokKind::Word(w) = tok.kind else {
                    continue;
                };
                for decl in lean_ident_segments(w)
                    .into_iter()
                    .filter_map(super::plan::spec_symbol_ref)
                {
                    if let Some(spec) = self.sources.iter().find(|spec| {
                        super::plan::symbol_accessible_with_reach(spec, &with_all, &decl)
                            && !super::plan::symbol_accessible_with_reach(spec, &without_all, &decl)
                    }) {
                        let import = super::plan::find_blocking_import_all(
                            &self.imports,
                            self.root_entry.as_ref(),
                            &spec.fs_stem,
                        );
                        return Ok(Some((decl, import)));
                    }
                }
            }
        }
        Ok(None)
    }
}

/// Why no route of `entry` can be credited, when one of its proven arms calls a
/// `Specs.<Module>.evalWireJson` that the entry does not reach through imports of `Specs` modules,
/// or reaches only as a private declaration.
fn unreached_eval_wire(
    entry: &Path,
    specs_root: &Path,
    specs: &EntrySpecs,
    arms: &[DispatchArm],
    input: &str,
) -> Result<Option<String>, String> {
    if let Some((decl, import)) = specs.private_through_import_all(arms)? {
        return Ok(Some(format!(
            "{} reaches the private {decl} only through `{import}` in Lean `module` mode. Parity credits only a public `Specs.<Module>.evalWireJson`, never a private helper, so mark it `public` and use a plain import",
            entry.display()
        )));
    }
    let reachable = specs.reach(&specs.imports)?;
    let outside: Vec<&str> = specs
        .imports
        .iter()
        .filter(|imp| imp.spec.is_none() && !imp.is_root_specs)
        .map(|imp| imp.module_path.as_str())
        .filter(|module| {
            !["Lean", "Std", "Init"]
                .iter()
                .any(|core| *module == *core || module.starts_with(&format!("{core}.")))
        })
        .collect();
    for target in arms.iter().filter_map(|arm| arm_owner(arm, input)) {
        // Only the module the name points at may answer for it: `Specs/Beta.lean` can declare
        // `Specs.Alpha.evalWireJson`, which runs Beta's code under Alpha's name.
        let owner = find_spec_source(&specs.sources, &target.fs_stem);
        if owner.is_some_and(|owner| {
            declares_eval_wire_target(
                std::slice::from_ref(owner),
                &reachable,
                &BTreeSet::new(),
                &target,
                None,
            )
        }) {
            continue;
        }
        let module = format_spec_module_name(&target.fs_stem);
        let through = if outside.is_empty() {
            String::new()
        } else {
            format!(
                " Bluffproof does not follow imports of modules outside Specs ({}).",
                outside.join(", ")
            )
        };
        return Ok(Some(format!(
            "{} routes to {module}.evalWireJson, but no import chain through {} reaches its declaration in {module} itself.{through} Declare it in {module} and import {module} directly in {}",
            entry.display(),
            specs_root.display(),
            entry.display()
        )));
    }
    Ok(None)
}

/// Maps each string route of the oracle entrypoint's dispatcher to the one spec module its arm
/// evaluates, or to `None` when the arm is not the generated `Specs.<Module>.evalWireJson` call.
/// Routes are read only from the single dispatcher reachable from `main`, and only when the
/// request's `spec` string reaches its `match` through the generated binding. Otherwise the map
/// is empty and says why.
#[cfg(test)]
pub(super) fn main_route_stems(root: &Path, entry: &Path) -> MainRouteMap {
    oracle_route_stems(root, entry, &root.join("formal/Specs"))
}

fn runs_before_main(path: &Path, initializer: &str) -> String {
    format!(
        "{} declares `{initializer}`, which runs before `main` and can print replies ahead of the evaluator's, so parity cannot prove that each reply is the evaluator's result unchanged",
        path.display()
    )
}

/// The one route table reachable from `main`. None, or several, leave every route unproven.
fn single_route_table<T>(mut tables: impl Iterator<Item = T>, entry: &Path) -> Result<T, String> {
    match (tables.next(), tables.next()) {
        (Some(found), None) => Ok(found),
        (None, _) => Err(format!(
            "no route table is reachable from `main` in {}",
            entry.display()
        )),
        (Some(_), Some(_)) => Err(format!(
            "several declarations reachable from `main` in {} hold route tables",
            entry.display()
        )),
    }
}

/// Like `main_route_stems`, for an entry whose spec modules live in `specs_root`, the `Specs`
/// directory Lake builds. A route is credited only when the entry reaches the public
/// `Specs.<Module>.evalWireJson` it calls through imports of `Specs` modules in that directory.
pub(crate) fn oracle_route_stems(root: &Path, entry: &Path, specs_root: &Path) -> MainRouteMap {
    let Ok(Some(source)) = read_optional(&root.join(entry)) else {
        return MainRouteMap::unproven(
            entry,
            format!("cannot read the oracle entry {}", entry.display()),
        );
    };
    let (Ok(stripped_all), Ok(comments_only)) = (
        strip_lean_comments_and_literals(&source),
        strip_comments_keep_idents(&source),
    ) else {
        return MainRouteMap::unproven(
            entry,
            format!("cannot parse the oracle entry {}", entry.display()),
        );
    };
    if let Some(initializer) = runtime_initializer(&stripped_all) {
        return MainRouteMap::unproven(entry, runs_before_main(entry, initializer));
    }
    let restored_all = restore_escaped_idents(&source, &stripped_all);
    let decls = top_level_decls(&restored_all);
    // A `Specs.<Module>.evalWireJson` declared here would make an arm look like the generated
    // call while running local code.
    if let Some(decl) = decls
        .iter()
        .find(|decl| decl.qualified.split('.').any(|part| part == "Specs"))
    {
        return MainRouteMap::unproven(
            entry,
            format!(
                "{} declares {} under a Specs namespace",
                entry.display(),
                decl.qualified
            ),
        );
    }
    let names: BTreeSet<String> = decls.iter().map(|decl| decl.qualified.clone()).collect();
    let reachable = reachable_from_main(&decls, &names);
    let tables = reachable.iter().filter_map(|decl| {
        parse_route_arms_in(
            &source,
            &stripped_all,
            &comments_only,
            &restored_all,
            &decl.region,
        )
        .map(|table| (*decl, table))
    });
    let (dispatcher, table) = match single_route_table(tables, entry) {
        Ok(found) => found,
        Err(reason) => return MainRouteMap::unproven(entry, reason),
    };
    let code = EntryCode {
        with_literals: &comments_only,
        restored_all: &restored_all,
    };
    let input = match dispatcher_input(&code, &reachable, &names, dispatcher, &table)
        .and_then(|input| reply_path(&code, &reachable, &names, dispatcher).map(|()| input))
    {
        Ok(input) => input,
        Err(reason) => {
            return MainRouteMap::unproven(entry, format!("{reason} in {}", entry.display()));
        }
    };
    let specs_label = specs_root.strip_prefix(root).unwrap_or(specs_root);
    if let Some(reason) = EntrySpecs::load(specs_root, &source, &stripped_all)
        .and_then(|specs| {
            // Lean runs the initializers of every imported module before `main`.
            if let Some((spec, initializer)) = specs.sources.iter().find_map(|spec| {
                runtime_initializer(&spec.stripped).map(|initializer| (spec, initializer))
            }) {
                let path = format!("{}/{}.lean", specs_label.display(), spec.fs_stem);
                return Ok(Some(runs_before_main(Path::new(&path), initializer)));
            }
            unreached_eval_wire(entry, specs_label, &specs, &table.arms, &input)
        })
        .unwrap_or_else(|err| {
            Some(format!(
                "cannot read the spec modules {}: {err}",
                specs_label.display()
            ))
        })
    {
        return MainRouteMap::unproven(entry, reason);
    }
    if let Err(reason) = check_route_branches(&code, dispatcher, &table, &input) {
        return MainRouteMap::unproven(entry, format!("{reason} in {}", entry.display()));
    }
    let mut map = MainRouteMap {
        entry: entry.display().to_string(),
        routes: std::collections::BTreeMap::new(),
        unproven: None,
    };
    for arm in table.arms {
        let owner = arm_owner(&arm, &input).map(|target| target.fs_stem);
        for route in &arm.routes {
            map.routes.insert(route.clone(), owner.clone());
        }
    }
    map
}

/// Why `main` cannot route to the specs in `modules`, which are their names in lowercase.
pub(super) fn unrouted(
    main: &Path,
    spec_sources: &[SpecSource],
    modules: &BTreeSet<String>,
) -> String {
    let mut wired = spec_sources
        .iter()
        .filter(|spec| modules.contains(&spec.fs_stem.to_ascii_lowercase()));
    let imports = wired.clone().try_for_each(|spec| {
        spec.imports.iter().try_for_each(|imp| {
            check_module_mode(&spec.fs_stem, spec.has_module, imp, spec_sources, main)
        })
    });
    if let Err(reason) = imports {
        return reason;
    }
    wired.find(|spec| spec.has_module).map_or_else(
        || out_of_sync(main),
        |spec| {
            format!(
                "{} starts with `module`, which hides its generated `evalWireJson` from {}. {NO_MODULE_MODE}",
                spec_file_beside(main, &spec.fs_stem).display(),
                main.display()
            )
        },
    )
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum CodeTokKind<'a> {
    Open,
    Close,
    Semi,
    Comma,
    Colon,
    Assign,
    Arrow,
    Pipe,
    Op(&'a str),
    Word(&'a str),
}

#[derive(Clone, Copy)]
pub(super) struct CodeTok<'a> {
    line: usize,
    col: usize,
    byte_offset: usize,
    pub(super) kind: CodeTokKind<'a>,
}

fn is_word_start_char(ch: char) -> bool {
    ch == '«' || is_lean_id_first(ch) || ch.is_ascii_digit()
}

fn is_subtoken_delimiter(restored: &str, idx: usize) -> bool {
    let rest = &restored[idx..];
    let Some(ch) = rest.chars().next() else {
        return true;
    };
    ch.is_ascii_whitespace()
        || matches!(
            ch,
            '(' | ')' | '[' | ']' | '{' | '}' | '⟨' | '⟩' | ';' | ',' | ':' | '←'
        )
        || rest.starts_with("=>")
        || (ch == '|' && !rest.starts_with("||") && !rest.starts_with("|>"))
}

fn scan_subtoken_word<'a>(restored: &'a str, i: &mut usize) -> &'a str {
    let start = *i;
    while *i < restored.len() {
        let rest = &restored[*i..];
        let Some(ch) = rest.chars().next() else {
            break;
        };
        if ch == '«' {
            // Lean rejects an unclosed `«`, so it only becomes a word of its own here.
            match rest['«'.len_utf8()..].find('»') {
                Some(end) => *i += '«'.len_utf8() + end + '»'.len_utf8(),
                None if *i == start => {
                    *i += '«'.len_utf8();
                    break;
                }
                None => break,
            }
        } else if ch == '.' {
            let next = rest[1..].chars().next();
            if next.is_some_and(|c| c == '«' || is_lean_id_first(c) || c.is_ascii_digit()) {
                *i += 1;
            } else {
                break;
            }
        } else if is_lean_id_rest(ch) {
            *i += ch.len_utf8();
        } else {
            break;
        }
    }
    &restored[start..*i]
}

fn scan_subtoken_op<'a>(restored: &'a str, i: &mut usize) -> &'a str {
    let start = *i;
    while let Some(ch) = restored[*i..].chars().next() {
        if *i > start
            && (is_subtoken_delimiter(restored, *i)
                || is_word_start_char(ch)
                || ch == '"'
                || char_literal_len(&restored[*i..]).is_some())
        {
            break;
        }
        *i += ch.len_utf8();
        if ch == '.' {
            break;
        }
    }
    &restored[start..*i]
}

/// The length of the Lean character literal at the start of `rest`, such as `'a'` or `'\n'`.
fn char_literal_len(rest: &str) -> Option<usize> {
    let body = rest.strip_prefix('\'')?;
    let mut chars = body.char_indices();
    let (_, first) = chars.next()?;
    let close = match first {
        '\'' | '\n' => return None,
        '\\' => {
            chars
                .take(10)
                .take_while(|&(_, ch)| ch != '\n')
                .find(|&(at, ch)| ch == '\'' && at > 1)?
                .0
        }
        _ => chars.next().filter(|&(_, ch)| ch == '\'')?.0,
    };
    Some(1 + close + 1)
}

/// The length of the raw string literal `r"..."` or `r#"..."#` at the start of `rest`, up to the
/// end of `rest` when it never closes.
fn raw_string_len(rest: &str) -> Option<usize> {
    let after_r = rest.strip_prefix('r')?;
    let hashes = after_r.bytes().take_while(|&b| b == b'#').count();
    let body = after_r[hashes..].strip_prefix('"')?;
    let close = format!("\"{}", "#".repeat(hashes));
    let open = 2 + hashes;
    Some(
        body.find(&close)
            .map_or(rest.len(), |end| open + end + close.len()),
    )
}

/// The end of the string literal text that starts at `start`, just past an opening quote or past
/// the `}` that closes an interpolation hole, and whether it stops before the `{` of a hole. An
/// escape always takes the character after its backslash, and an unclosed literal runs to the end.
fn string_segment_end(src: &str, start: usize, interpolated: bool) -> (usize, bool) {
    let mut chars = src[start..].char_indices();
    while let Some((at, ch)) = chars.next() {
        match ch {
            '\\' => {
                chars.next();
            }
            '"' => return (start + at + 1, false),
            '{' if interpolated => return (start + at, true),
            _ => {}
        }
    }
    (src.len(), false)
}

fn advance_position(text: &str, line: &mut usize, line_col: &mut usize) {
    match text.rfind('\n') {
        Some(last) => {
            *line += text.matches('\n').count();
            *line_col = text[last + 1..].chars().count();
        }
        None => *line_col += text.chars().count(),
    }
}

/// The interpolation holes `code_subtokens` is inside.
#[derive(Default)]
struct InterpolationHoles {
    /// The brace depth inside each open hole, innermost last.
    depths: Vec<usize>,
    /// Set when string text stopped before a hole, so the next `{` opens it.
    opens_next: bool,
}

impl InterpolationHoles {
    fn open_brace(&mut self) {
        if std::mem::take(&mut self.opens_next) {
            self.depths.push(0);
        } else if let Some(depth) = self.depths.last_mut() {
            *depth += 1;
        }
    }

    /// Whether this `}` closes a hole, so that string text follows it.
    fn close_brace(&mut self) -> bool {
        match self.depths.last_mut() {
            Some(0) => {
                self.depths.pop();
                true
            }
            Some(depth) => {
                *depth -= 1;
                false
            }
            None => false,
        }
    }
}

fn consume_resumed_string<'a>(
    restored: &'a str,
    i: &mut usize,
    line: &mut usize,
    line_col: &mut usize,
    holes: &mut InterpolationHoles,
    out: &mut Vec<CodeTok<'a>>,
) {
    let (end, opens) = string_segment_end(restored, *i, true);
    if end > *i {
        let kind = CodeTokKind::Op(&restored[*i..end]);
        out.push(CodeTok {
            line: *line,
            col: *line_col,
            byte_offset: *i,
            kind,
        });
        advance_position(&restored[*i..end], line, line_col);
        *i = end;
    }
    holes.opens_next = opens;
}

fn scan_delim_or_string<'a>(
    restored: &'a str,
    bytes: &[u8],
    i: &mut usize,
    holes: &mut InterpolationHoles,
    resume_string: &mut bool,
) -> Option<CodeTokKind<'a>> {
    let byte_offset = *i;
    let ch = bytes[byte_offset];
    let rest = &restored[byte_offset..];
    if ch == b'"' {
        // `s!"..."`, `m!"..."` and the like interpolate, a plain `"..."` does not.
        let interpolated = byte_offset > 0 && bytes[byte_offset - 1] == b'!';
        let (end, opens) = string_segment_end(restored, byte_offset + 1, interpolated);
        *i = end;
        holes.opens_next = opens;
        return Some(CodeTokKind::Op(&restored[byte_offset..end]));
    }
    if rest.starts_with('⟨') || matches!(ch, b'(' | b'[' | b'{') {
        if ch == b'{' {
            holes.open_brace();
        }
        *i += rest.chars().next().map_or(1, char::len_utf8);
        return Some(CodeTokKind::Open);
    }
    if rest.starts_with('⟩') || matches!(ch, b')' | b']' | b'}') {
        *resume_string = ch == b'}' && holes.close_brace();
        *i += rest.chars().next().map_or(1, char::len_utf8);
        return Some(CodeTokKind::Close);
    }
    if let Some(len) = raw_string_len(rest).or_else(|| char_literal_len(rest)) {
        *i += len;
        return Some(CodeTokKind::Op(&restored[byte_offset..*i]));
    }
    None
}

fn scan_word_or_op<'a>(restored: &'a str, i: &mut usize) -> CodeTokKind<'a> {
    let rest = &restored[*i..];
    if rest.starts_with('←') {
        *i += '←'.len_utf8();
        CodeTokKind::Assign
    } else if rest.starts_with('λ') {
        // `λ` is a binder keyword like `fun`, although it is not an identifier character.
        *i += 'λ'.len_utf8();
        CodeTokKind::Word("λ")
    } else if rest.chars().next().is_some_and(is_word_start_char) {
        CodeTokKind::Word(scan_subtoken_word(restored, i))
    } else {
        CodeTokKind::Op(scan_subtoken_op(restored, i))
    }
}

fn scan_punct_or_word<'a>(restored: &'a str, bytes: &[u8], i: &mut usize) -> CodeTokKind<'a> {
    let byte_offset = *i;
    let ch = bytes[byte_offset];
    let rest = &restored[byte_offset..];
    if ch == b';' {
        *i += 1;
        CodeTokKind::Semi
    } else if ch == b',' {
        *i += 1;
        CodeTokKind::Comma
    } else if rest.starts_with(":=") {
        *i += 2;
        CodeTokKind::Assign
    } else if ch == b':' {
        *i += 1;
        CodeTokKind::Colon
    } else if rest.starts_with("=>") {
        *i += 2;
        CodeTokKind::Arrow
    } else if ch == b'|' && !rest.starts_with("||") && !rest.starts_with("|>") {
        *i += 1;
        CodeTokKind::Pipe
    } else {
        scan_word_or_op(restored, i)
    }
}

/// Splits code into tokens. On code with its literals kept, each string or character literal is
/// one `Op` token, and the code in a hole of an interpolated string such as `s!"{x}"` is
/// tokenized as code between an `Open` and a `Close`, with the text around it as `Op` tokens.
/// Every step consumes input, so no source text can stall the scan.
pub(super) fn code_subtokens(restored: &str, initial_col: usize) -> Vec<CodeTok<'_>> {
    let bytes = restored.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    let mut line = 0usize;
    let mut line_col = initial_col;
    let mut holes = InterpolationHoles::default();
    // Set when string text resumes after the `}` that closes a hole.
    let mut resume_string = false;
    while i < bytes.len() {
        if std::mem::take(&mut resume_string) {
            consume_resumed_string(
                restored,
                &mut i,
                &mut line,
                &mut line_col,
                &mut holes,
                &mut out,
            );
            continue;
        }
        let ch = bytes[i];
        if ch == b'\n' {
            line += 1;
            i += 1;
            line_col = 0;
            continue;
        }
        if ch.is_ascii_whitespace() {
            line_col += 1;
            i += 1;
            continue;
        }
        let col = line_col;
        let byte_offset = i;
        let mut kind =
            scan_delim_or_string(restored, bytes, &mut i, &mut holes, &mut resume_string)
                .unwrap_or_else(|| scan_punct_or_word(restored, bytes, &mut i));
        if i == byte_offset {
            i += restored[byte_offset..]
                .chars()
                .next()
                .map_or(1, char::len_utf8);
            kind = CodeTokKind::Op(&restored[byte_offset..i]);
        }
        advance_position(&restored[byte_offset..i], &mut line, &mut line_col);
        out.push(CodeTok {
            line,
            col,
            byte_offset,
            kind,
        });
    }
    out
}

#[derive(Clone, Copy)]
enum BindWait {
    Fun {
        frame_depth: usize,
        min_col: usize,
        shadows: bool,
        type_depth: Option<usize>,
    },
    Let {
        frame_depth: usize,
        col: usize,
        shadows: bool,
        in_rhs: bool,
        rhs_line: usize,
        type_depth: Option<usize>,
        is_if_let: bool,
    },
}

impl BindWait {
    fn frame_depth(self) -> usize {
        match self {
            Self::Fun { frame_depth, .. } | Self::Let { frame_depth, .. } => frame_depth,
        }
    }
}

#[derive(Clone, Copy)]
enum ScopeFrame {
    Root {
        shadowed: bool,
    },
    Delim {
        shadowed: bool,
    },
    Then {
        delim_depth: usize,
        shadowed: bool,
        else_shadowed: bool,
    },
    Else {
        delim_depth: usize,
        body_col: Option<usize>,
        shadowed: bool,
    },
    Fun {
        delim_depth: usize,
        min_col: usize,
        arrow_line: usize,
        shadowed: bool,
    },
    Do {
        delim_depth: usize,
        body_col: Option<usize>,
        shadowed: bool,
    },
    Match {
        delim_depth: usize,
        in_scrutinee: bool,
        pipe_col: Option<usize>,
        in_pattern: bool,
        entry_shadowed: bool,
        arm_shadowed: bool,
    },
}

impl ScopeFrame {
    fn is_delim(self) -> bool {
        matches!(self, Self::Delim { .. } | Self::Root { .. })
    }

    fn shadowed(self) -> bool {
        match self {
            Self::Root { shadowed }
            | Self::Delim { shadowed }
            | Self::Then { shadowed, .. }
            | Self::Else { shadowed, .. }
            | Self::Fun { shadowed, .. }
            | Self::Do { shadowed, .. } => shadowed,
            Self::Match { arm_shadowed, .. } => arm_shadowed,
        }
    }

    fn set_shadowed(&mut self, val: bool) {
        match self {
            Self::Root { shadowed }
            | Self::Delim { shadowed }
            | Self::Then { shadowed, .. }
            | Self::Else { shadowed, .. }
            | Self::Fun { shadowed, .. }
            | Self::Do { shadowed, .. } => *shadowed = val,
            Self::Match { arm_shadowed, .. } => *arm_shadowed = val,
        }
    }
}

fn word_uses_outer_input_json(word: &str) -> bool {
    let Some(parts) = split_lean_dots(word) else {
        return false;
    };
    parts
        .first()
        .and_then(|first| parse_lean_ident_segment(first))
        == Some("inputJson")
}

fn word_binds_input_json(word: &str) -> bool {
    parse_lean_ident_segment(word) == Some("inputJson")
}

fn should_pop_fun_frame(
    delim_depth: usize,
    cur_delim: usize,
    min_col: usize,
    arrow_line: usize,
    tok: &CodeTok<'_>,
) -> bool {
    delim_depth == cur_delim
        && (matches!(tok.kind, CodeTokKind::Comma | CodeTokKind::Semi)
            || (tok.line > arrow_line && tok.col <= min_col))
}

fn should_pop_layout_frame(frame: ScopeFrame, cur_delim: usize, tok: &CodeTok<'_>) -> bool {
    match frame {
        ScopeFrame::Do {
            delim_depth,
            body_col: Some(c),
            ..
        }
        | ScopeFrame::Else {
            delim_depth,
            body_col: Some(c),
            ..
        } => delim_depth == cur_delim && tok.col < c,
        ScopeFrame::Fun {
            delim_depth,
            min_col,
            arrow_line,
            ..
        } => should_pop_fun_frame(delim_depth, cur_delim, min_col, arrow_line, tok),
        ScopeFrame::Match {
            delim_depth,
            in_scrutinee: false,
            pipe_col: Some(c),
            ..
        } => delim_depth == cur_delim && !matches!(tok.kind, CodeTokKind::Pipe) && tok.col < c,
        _ => false,
    }
}

struct InputJsonTracker {
    frames: Vec<ScopeFrame>,
    delim_depth: usize,
    binders: Vec<BindWait>,
    pending_ifs: Vec<(usize, bool)>,
    last_was_if: bool,
}

impl InputJsonTracker {
    fn new() -> Self {
        Self {
            frames: vec![ScopeFrame::Root { shadowed: false }],
            delim_depth: 0,
            binders: Vec::new(),
            pending_ifs: Vec::new(),
            last_was_if: false,
        }
    }

    fn cur_shadowed(&self) -> bool {
        self.frames.last().is_some_and(|f| f.shadowed())
    }

    fn apply_shadow(&mut self, shadows: bool) {
        if shadows && let Some(top) = self.frames.last_mut() {
            top.set_shadowed(true);
        }
    }

    fn prune_binders_above_frames(&mut self) {
        let len = self.frames.len();
        while self.binders.last().is_some_and(|b| b.frame_depth() > len) {
            self.binders.pop();
        }
    }

    fn finish_let_if_ended(&mut self, tok: &CodeTok<'_>) -> bool {
        let depth = self.frames.len();
        if let Some(BindWait::Let {
            frame_depth,
            col,
            shadows,
            in_rhs: true,
            rhs_line,
            ..
        }) = self.binders.last().copied()
            && depth == frame_depth
            && (matches!(
                tok.kind,
                CodeTokKind::Semi | CodeTokKind::Comma | CodeTokKind::Word("in" | "else")
            ) || (tok.line > rhs_line && tok.col <= col))
        {
            self.binders.pop();
            self.apply_shadow(shadows);
            return matches!(tok.kind, CodeTokKind::Semi | CodeTokKind::Word("in"));
        }
        false
    }

    fn pop_layout_frames(&mut self, tok: &CodeTok<'_>) {
        while self
            .frames
            .last()
            .copied()
            .is_some_and(|frame| should_pop_layout_frame(frame, self.delim_depth, tok))
        {
            self.frames.pop();
            self.prune_binders_above_frames();
        }
        if let Some(
            ScopeFrame::Do {
                delim_depth,
                body_col,
                ..
            }
            | ScopeFrame::Else {
                delim_depth,
                body_col,
                ..
            },
        ) = self.frames.last_mut()
            && *delim_depth == self.delim_depth
            && body_col.is_none()
        {
            *body_col = Some(tok.col);
        }
    }

    fn handle_close(&mut self) {
        while let Some(frame) = self.frames.pop() {
            if frame.is_delim() {
                break;
            }
        }
        if self.frames.is_empty() {
            self.frames.push(ScopeFrame::Root { shadowed: false });
        } else {
            self.delim_depth = self.delim_depth.saturating_sub(1);
        }
        self.prune_binders_above_frames();
        let depth = self.frames.len();
        for b in &mut self.binders {
            match b {
                BindWait::Fun { type_depth, .. } | BindWait::Let { type_depth, .. } => {
                    if type_depth.is_some_and(|td| td > depth) {
                        *type_depth = None;
                    }
                }
            }
        }
        while self
            .pending_ifs
            .last()
            .is_some_and(|&(d, _)| d > self.delim_depth)
        {
            self.pending_ifs.pop();
        }
    }

    fn handle_then(&mut self) {
        let base_shadowed = self.cur_shadowed();
        // Only an `if let` binding ends at `then`, and it scopes over the `then` branch alone.
        // A plain `let` whose initializer holds this `if` is not in scope until it ends.
        let mut if_let_shadow = false;
        if let Some(BindWait::Let {
            frame_depth,
            shadows,
            in_rhs: true,
            is_if_let: true,
            ..
        }) = self.binders.last().copied()
            && frame_depth == self.frames.len()
        {
            self.binders.pop();
            if_let_shadow = shadows;
        }
        let if_shadow = self
            .pending_ifs
            .last()
            .is_some_and(|&(d, _)| d == self.delim_depth)
            && self.pending_ifs.pop().is_some_and(|(_, s)| s);
        self.frames.push(ScopeFrame::Then {
            delim_depth: self.delim_depth,
            shadowed: base_shadowed || if_shadow || if_let_shadow,
            else_shadowed: base_shadowed || if_shadow,
        });
    }

    fn handle_else(&mut self) {
        let mut else_shadowed = None;
        while let Some(top) = self.frames.last().copied() {
            match top {
                ScopeFrame::Then {
                    delim_depth,
                    else_shadowed: es,
                    ..
                } if delim_depth == self.delim_depth => {
                    else_shadowed = Some(es);
                    self.frames.pop();
                    break;
                }
                f if !f.is_delim() => {
                    self.frames.pop();
                }
                _ => break,
            }
        }
        self.prune_binders_above_frames();
        let shadowed = else_shadowed.unwrap_or_else(|| self.cur_shadowed());
        self.frames.push(ScopeFrame::Else {
            delim_depth: self.delim_depth,
            body_col: None,
            shadowed,
        });
    }

    fn handle_non_keyword_word(&mut self, w: &str) -> bool {
        if let Some(
            BindWait::Fun {
                shadows,
                type_depth,
                ..
            }
            | BindWait::Let {
                in_rhs: false,
                shadows,
                type_depth,
                ..
            },
        ) = self.binders.last_mut()
            && type_depth.is_none()
        {
            if word_binds_input_json(w) {
                *shadows = true;
            }
            return false;
        }
        if let Some(ScopeFrame::Match {
            in_pattern: true,
            arm_shadowed,
            ..
        }) = self.frames.last_mut()
        {
            if word_binds_input_json(w) {
                *arm_shadowed = true;
            }
            return false;
        }
        !self.cur_shadowed() && word_uses_outer_input_json(w)
    }

    fn handle_binder_keyword(&mut self, w: &str, tok: &CodeTok<'_>) {
        let depth = self.frames.len();
        match w {
            "fun" | "λ" => self.binders.push(BindWait::Fun {
                frame_depth: depth,
                min_col: tok.col,
                shadows: false,
                type_depth: None,
            }),
            "let" | "have" => self.binders.push(BindWait::Let {
                frame_depth: depth,
                col: tok.col,
                shadows: false,
                in_rhs: false,
                rhs_line: tok.line,
                type_depth: None,
                is_if_let: self.last_was_if,
            }),
            "do" => self.frames.push(ScopeFrame::Do {
                delim_depth: self.delim_depth,
                body_col: None,
                shadowed: self.cur_shadowed(),
            }),
            _ => {}
        }
    }

    fn handle_word(&mut self, w: &str, tok: &CodeTok<'_>) -> bool {
        match w {
            "fun" | "λ" | "let" | "have" | "do" => self.handle_binder_keyword(w, tok),
            "if" => self.pending_ifs.push((self.delim_depth, false)),
            "then" => self.handle_then(),
            "else" => self.handle_else(),
            "match" => {
                let s = self.cur_shadowed();
                self.frames.push(ScopeFrame::Match {
                    delim_depth: self.delim_depth,
                    in_scrutinee: true,
                    pipe_col: None,
                    in_pattern: false,
                    entry_shadowed: s,
                    arm_shadowed: s,
                });
            }
            "with" => {
                if let Some(ScopeFrame::Match { in_scrutinee, .. }) = self.frames.last_mut() {
                    *in_scrutinee = false;
                }
            }
            _ => return self.handle_non_keyword_word(w),
        }
        false
    }

    fn handle_colon(&mut self, depth: usize) {
        if let Some(
            BindWait::Fun { type_depth, .. }
            | BindWait::Let {
                in_rhs: false,
                type_depth,
                ..
            },
        ) = self.binders.last_mut()
        {
            type_depth.get_or_insert(depth);
        }
    }

    fn handle_assign(&mut self, depth: usize, line: usize) {
        if let Some(BindWait::Let {
            frame_depth,
            in_rhs,
            rhs_line,
            type_depth,
            ..
        }) = self.binders.last_mut()
            && *frame_depth == depth
            && !*in_rhs
        {
            *in_rhs = true;
            *rhs_line = line;
            *type_depth = None;
        }
    }

    fn handle_pipe(&mut self, col: usize) {
        if let Some(ScopeFrame::Match {
            delim_depth,
            in_scrutinee: false,
            pipe_col,
            in_pattern,
            entry_shadowed,
            arm_shadowed,
        }) = self.frames.last_mut()
            && *delim_depth == self.delim_depth
        {
            pipe_col.get_or_insert(col);
            *arm_shadowed = *entry_shadowed;
            *in_pattern = true;
        }
    }

    fn handle_arrow(&mut self, depth: usize, line: usize) {
        if let Some(BindWait::Fun {
            frame_depth,
            min_col,
            shadows,
            ..
        }) = self.binders.last().copied()
            && frame_depth == depth
        {
            self.binders.pop();
            self.frames.push(ScopeFrame::Fun {
                delim_depth: self.delim_depth,
                min_col,
                arrow_line: line,
                shadowed: self.cur_shadowed() || shadows,
            });
        } else if let Some(ScopeFrame::Match { in_pattern, .. }) = self.frames.last_mut() {
            *in_pattern = false;
        }
    }

    fn step(&mut self, tok: CodeTok<'_>) -> bool {
        let uses_outer = self.step_token(tok);
        self.last_was_if = matches!(tok.kind, CodeTokKind::Word("if"));
        uses_outer
    }

    fn step_token(&mut self, tok: CodeTok<'_>) -> bool {
        if self.finish_let_if_ended(&tok) {
            return false;
        }
        if !matches!(tok.kind, CodeTokKind::Close) {
            self.pop_layout_frames(&tok);
        }
        let depth = self.frames.len();
        match tok.kind {
            CodeTokKind::Open => {
                self.delim_depth += 1;
                self.frames.push(ScopeFrame::Delim {
                    shadowed: self.cur_shadowed(),
                });
            }
            CodeTokKind::Close => self.handle_close(),
            CodeTokKind::Semi | CodeTokKind::Comma | CodeTokKind::Op(_) => {}
            CodeTokKind::Colon => self.handle_colon(depth),
            CodeTokKind::Assign => self.handle_assign(depth, tok.line),
            CodeTokKind::Pipe => self.handle_pipe(tok.col),
            CodeTokKind::Arrow => self.handle_arrow(depth, tok.line),
            CodeTokKind::Word(w) => return self.handle_word(w, &tok),
        }
        false
    }
}

pub(super) fn arm_uses_outer_input_json(rhs_code: &str, initial_col: usize) -> bool {
    let mut tracker = InputJsonTracker::new();
    let tokens = code_subtokens(rhs_code, initial_col);
    let mut i = 0;
    while i < tokens.len() {
        let tok = tokens[i];
        if let CodeTokKind::Word("fun" | "λ") = tok.kind
            && matches!(tokens.get(i + 1).map(|t| t.kind), Some(CodeTokKind::Pipe))
        {
            tracker.pop_layout_frames(&tok);
            let s = tracker.cur_shadowed();
            tracker.frames.push(ScopeFrame::Match {
                delim_depth: tracker.delim_depth,
                in_scrutinee: false,
                pipe_col: None,
                in_pattern: false,
                entry_shadowed: s,
                arm_shadowed: s,
            });
            i += 1;
            continue;
        }
        if let CodeTokKind::Word("if") = tok.kind
            && let Some(CodeTokKind::Word(binder)) = tokens.get(i + 1).map(|t| t.kind)
            && matches!(tokens.get(i + 2).map(|t| t.kind), Some(CodeTokKind::Colon))
            && let Some(ident) = parse_lean_ident_segment(binder)
            && !is_lean_keyword(ident)
        {
            tracker.pop_layout_frames(&tok);
            tracker
                .pending_ifs
                .push((tracker.delim_depth, word_binds_input_json(binder)));
            i += 3;
            continue;
        }
        if tracker.step(tok) {
            return true;
        }
        i += 1;
    }
    false
}

#[cfg(test)]
mod tests {
    use super::{consume_open_attr_depth, track_attr_brackets};

    #[test]
    fn attr_bracket_helpers_track_nested_and_unclosed_depths() {
        let mut depth = 1;
        assert_eq!(
            consume_open_attr_depth("foo[bar]]rest", &mut depth),
            Some("rest")
        );
        assert_eq!(depth, 0);

        let mut depth = 1;
        assert_eq!(consume_open_attr_depth("still[open", &mut depth), None);
        assert_eq!(depth, 2);

        let mut depth = 0;
        track_attr_brackets("[a[b]c", &mut depth);
        assert_eq!(depth, 1);
    }
}
