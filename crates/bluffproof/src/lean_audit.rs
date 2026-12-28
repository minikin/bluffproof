mod audit_check;
mod bdd;
mod discovery;
mod forbidden;
mod strip;
#[cfg(test)]
mod tests;
mod tokens;

use std::collections::BTreeMap;

use serde::Deserialize;

use audit_check::TheoremRecord;

pub(crate) use audit_check::{module_axioms, parse_audit, verify_audit, verify_meaning};
pub(crate) use bdd::{
    bdd_rules, bdd_theorem_rules, check_bdd_theorems, require_bdd_rule_coverage, rule_theorems,
};
pub(crate) use discovery::{
    collect_lean_files, discover_specs, extract_theorems_and_examples, listed_names,
    nothing_discovered, public_theorems, theorem_statements, trivial_theorems,
};
pub(crate) use forbidden::{runtime_initializer, scan_forbidden_tokens_with_main};
#[cfg(test)]
pub(crate) use forbidden::{scan_forbidden_tokens, scanned_words};
pub(crate) use strip::{
    LeanText, line_offsets, restore_escaped_idents, strip_lean_comments,
    strip_lean_comments_and_literals,
};
pub(crate) use tokens::{
    canonical_lean_ident_segment, canonical_lean_name, format_spec_module_name, is_lean_id_first,
    is_lean_id_rest, is_lean_keyword, is_reserved_member, lean_code_tokens_with_offsets,
    lean_field_name, parse_lean_ident_segment, split_lean_dots, square_bracket_end,
    strip_lean_decl_suffix,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct DiscoveredSpec {
    pub(crate) module_name: String,
    pub(crate) rel_path: String,
    pub(crate) theorems: Vec<String>,
    /// Theorems declared `private`, `local` or `scoped`. No Check file can name them, so they
    /// need no `#print axioms` line, but the audit still collects their axioms.
    pub(crate) private_theorems: Vec<String>,
    pub(crate) example_count: usize,
}

impl DiscoveredSpec {
    /// The module of the paired Check file.
    pub(crate) fn check_module(&self) -> String {
        let stem = self
            .rel_path
            .strip_prefix("Specs/")
            .unwrap_or(&self.rel_path);
        let stem = stem.strip_suffix(".lean").unwrap_or(stem);
        format_spec_module_name(&format!("{stem}Check"))
    }
}

/// A module outside the toolchain that the audit loaded.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
pub(crate) struct AuditedModule {
    pub(crate) name: String,
    /// Whether a selected spec or its Check file imports it. The oracle entry alone may import
    /// more.
    pub(crate) proves: bool,
    /// How many constants the module declares.
    pub(crate) declarations: usize,
    /// The modules outside the toolchain that it imports itself.
    pub(crate) imports: Vec<String>,
}

/// The records of a complete run of the main audit.
#[derive(Debug, Default)]
pub(crate) struct AuditRecords {
    pub(crate) modules: Vec<AuditedModule>,
    forbidden: Vec<(String, String, String)>,
    disallowed: Vec<(String, String)>,
    theorems: Vec<TheoremRecord>,
}

/// An audited theorem, keyed by its declaring module and the full name Lean prints for it. In a
/// `module` file a theorem without `public` prints as a private name, not as its source name.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct AuditedTheorem {
    pub(crate) module: String,
    pub(crate) printed: String,
}

pub(crate) type AxiomAudit = BTreeMap<AuditedTheorem, Vec<String>>;
