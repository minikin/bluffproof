/// Rejected wherever they appear in code. The audit of the built modules catches what these add,
/// but by then the build has run them.
pub(super) const FORBIDDEN_KEYWORDS: &[&str] = &[
    "sorry",
    "admit",
    "axiom",
    "partial",
    "unsafe",
    "implemented_by",
    "extern",
    "opaque",
    "native_decide",
    "bv_decide",
    "set_option",
    "run_cmd",
    "run_elab",
    "run_meta",
    "elab",
    "elab_rules",
    "macro",
    "macro_rules",
    "syntax",
    "initialize",
    "builtin_initialize",
    "command_elab",
    "term_elab",
    "by_elab",
    "elab_stx_quot",
    "run_tac",
    "skipKernelTC",
    "simproc",
    "dsimproc",
    "sevalproc",
    "cbv_simproc",
    "simproc_decl",
    "dsimproc_decl",
    "cbv_simproc_decl",
    "simproc_pattern",
    "dsimproc_pattern",
    "cbv_simproc_pattern",
    "builtin_simproc",
    "builtin_dsimproc",
    "builtin_sevalproc",
    "builtin_cbv_simproc",
    "builtin_simproc_decl",
    "builtin_dsimproc_decl",
    "builtin_cbv_simproc_decl",
    "simprocAttr",
    "sevalprocAttr",
    "cbvSimprocAttr",
    "grind_propagator",
    "builtin_grind_propagator",
    "declare_syntax_cat",
    "declare_simp_like_tactic",
    "declare_config_elab",
    "declare_core_config_elab",
    "declare_term_config_elab",
    "declare_command_config_elab",
    "register_option",
    "register_builtin_option",
    "register_parser_alias",
    "register_simp_attr",
    "register_label_attr",
    "register_grind_attr",
    // Names the compiler looks up instead of the definition they extend.
    "_unsafe_rec",
    "_redArg",
];

/// The entries of [`FORBIDDEN_KEYWORDS`] that also have an effect as the name of a declaration.
/// Any other entry inside «» is an ordinary name, except in an attribute list.
pub(super) const FORBIDDEN_NAMES: &[&str] = &[
    "skipKernelTC",
    "simprocAttr",
    "sevalprocAttr",
    "cbvSimprocAttr",
    "_unsafe_rec",
    "_redArg",
];

/// Names that Lean gives to the declarations it derives from a type. A constructor or field with
/// such a name does not compile.
const GENERATED_NAMES: &[&str] = &[
    "below",
    "brecOn",
    "casesOn",
    "ctorElim",
    "ctorElimType",
    "ctorIdx",
    "ibelow",
    "mk",
    "noConfusion",
    "noConfusionType",
    "ofNat",
    "ofNat_ctorIdx",
    "rec",
    "recOn",
    "sizeOf_spec",
    "toCtorIdx",
    "_sizeOf_1",
    "_sizeOf_inst",
];

// Lean 4.36.0 parser token table entries that are rejected when written unquoted in syntax positions.
const LEAN_KEYWORD_TOKENS: [&str; 227] = [
    "!",
    "?",
    "Prop",
    "Sort",
    "StateRefT",
    "Type",
    "_",
    "abbrev",
    "add_decl_doc",
    "assert!",
    "assert_not_exists",
    "assert_not_imported",
    "at",
    "attribute",
    "axiom",
    "bif",
    "binder_predicate",
    "break",
    "builtin_cbv_simproc",
    "builtin_cbv_simproc_decl",
    "builtin_dsimproc",
    "builtin_dsimproc_decl",
    "builtin_grind_propagator",
    "builtin_initialize",
    "builtin_simproc",
    "builtin_simproc_decl",
    "by",
    "by?",
    "by_elab",
    "calc",
    "catch",
    "cbv_eval",
    "cbv_simproc",
    "cbv_simproc_decl",
    "class",
    "coinductive",
    "coinductive_fixpoint",
    "continue",
    "dbg_trace",
    "debug_assert!",
    "declare_bitwise_int_theorems",
    "declare_bitwise_uint_theorems",
    "declare_command_config_elab",
    "declare_command_config_elab_legacy",
    "declare_config_elab",
    "declare_config_elab_legacy",
    "declare_core_config_elab",
    "declare_decidable_int_quantifiers",
    "declare_decidable_uint_quantifiers",
    "declare_eval_bin",
    "declare_eval_bin_bitwise",
    "declare_eval_bin_bool_pred",
    "declare_int_theorems",
    "declare_simp_like_tactic",
    "declare_sint_simprocs",
    "declare_syntax_cat",
    "declare_term_config_elab",
    "declare_uint_simprocs",
    "declare_uint_theorems",
    "decreasing_by",
    "def",
    "def_eval_config_item",
    "deprecated_module",
    "deprecated_syntax",
    "deriving",
    "do",
    "docs_to_verso",
    "dsimproc",
    "dsimproc_decl",
    "elab",
    "elab_rules",
    "elab_stx_quot",
    "else",
    "end",
    "eval_prec",
    "eval_prio",
    "example",
    "exists",
    "export",
    "extends",
    "f!",
    "finally",
    "for",
    "forall",
    "from",
    "fun",
    "generalizing",
    "grind_annotated",
    "grind_pattern",
    "grind_propagator",
    "have",
    "haveI",
    "hiding",
    "idbg",
    "if",
    "import",
    "in",
    "include",
    "include_str",
    "inductive",
    "inductive_fixpoint",
    "inferInstanceAs",
    "infix",
    "infixl",
    "infixr",
    "init_grind_norm",
    "init_quot",
    "initialize",
    "instance",
    "leading_parser",
    "let",
    "letI",
    "let_delayed",
    "let_expr",
    "let_fun",
    "let_tmp",
    "local",
    "logNamedError",
    "logNamedErrorAt",
    "logNamedWarning",
    "logNamedWarningAt",
    "m!",
    "macro",
    "macro_rules",
    "match",
    "match_expr",
    "matches",
    "max_prec",
    "meta",
    "mod_cast",
    "monotonicity_by",
    "mut",
    "mutual",
    "namespace",
    "nat_lit",
    "no_index",
    "nofun",
    "nomatch",
    "noncomputable",
    "nonrec",
    "norm_cast_add_elim",
    "notation",
    "omit",
    "opaque",
    "open",
    "panic!",
    "partial",
    "partial_fixpoint",
    "postfix",
    "prefix",
    "println!",
    "private",
    "protected",
    "public",
    "recall",
    "recall?",
    "recommended_spelling",
    "register_builtin_option",
    "register_error_explanation",
    "register_grind_attr",
    "register_label_attr",
    "register_linter_set",
    "register_option",
    "register_parser_alias",
    "register_simp_attr",
    "register_sym_dsimp",
    "register_sym_simp",
    "register_sym_simp_attr",
    "register_tactic_tag",
    "register_try?_tactic",
    "renaming",
    "repeat",
    "reportDbgIssue!",
    "reportEMatchIssue!",
    "reportIssue!",
    "reprove",
    "return",
    "run_cmd",
    "run_elab",
    "run_meta",
    "s!",
    "scoped",
    "seal",
    "section",
    "set_library_suggestions",
    "set_option",
    "show",
    "show_panel_widgets",
    "show_term",
    "show_term_elab",
    "simproc",
    "simproc_decl",
    "sorry",
    "structure",
    "suffices",
    "syntax",
    "tactic_alt",
    "tactic_extension",
    "tactic_name",
    "tactic_tag",
    "termination_by",
    "termination_by?",
    "test_extern",
    "then",
    "theorem",
    "throwError",
    "throwErrorAt",
    "throwNamedError",
    "throwNamedErrorAt",
    "trailing_parser",
    "try",
    "unif_hint",
    "universe",
    "unless",
    "unlock_limits",
    "unreachable!",
    "unsafe",
    "unseal",
    "until",
    "using",
    "using!",
    "variable",
    "where",
    "while",
    "with",
    "with_weak_namespace",
    "without_expected_type",
];

/// Whether a field or an enum variant of a feature cannot have this name in Lean, even in «».
pub(crate) fn is_reserved_member(name: &str) -> bool {
    GENERATED_NAMES.contains(&name) || FORBIDDEN_NAMES.contains(&name)
}

/// `field` as it is declared in Lean, in «» when it is a word that Lean or the scan reads as
/// something else.
pub(crate) fn lean_field_name(field: &str) -> String {
    if is_lean_keyword(field) || FORBIDDEN_KEYWORDS.contains(&field) {
        format!("«{field}»")
    } else {
        field.to_owned()
    }
}

pub(crate) fn square_bracket_end(source: &str) -> Option<usize> {
    let source = source.strip_prefix('[')?;
    let mut depth = 1;
    for (offset, byte) in source.bytes().enumerate() {
        match byte {
            b'[' => depth += 1,
            b']' => {
                depth -= 1;
                if depth == 0 {
                    return Some(offset + 2);
                }
            }
            _ => {}
        }
    }
    None
}

fn is_lean_letter_like(ch: char) -> bool {
    const RANGES: [(u32, u32); 8] = [
        (0x03b1, 0x03c9),
        (0x0391, 0x03a9),
        (0x03ca, 0x03fb),
        (0x1f00, 0x1ffe),
        (0x2100, 0x214f),
        (0x1d49c, 0x1d59f),
        (0x00c0, 0x00ff),
        (0x0100, 0x017f),
    ];
    const EXCLUDED: [u32; 5] = [0x03bb, 0x03a0, 0x03a3, 0x00d7, 0x00f7];
    let u = ch as u32;
    !EXCLUDED.contains(&u) && RANGES.iter().any(|&(lo, hi)| (lo..=hi).contains(&u))
}

fn is_lean_subscript_alnum(ch: char) -> bool {
    const RANGES: [(u32, u32); 4] = [
        (0x2080, 0x2089),
        (0x2090, 0x209c),
        (0x1d62, 0x1d6a),
        (0x2c7c, 0x2c7c),
    ];
    let u = ch as u32;
    RANGES.iter().any(|&(lo, hi)| (lo..=hi).contains(&u))
}

pub(crate) fn is_lean_id_first(ch: char) -> bool {
    ch.is_ascii_alphabetic() || ch == '_' || is_lean_letter_like(ch)
}

pub(crate) fn is_lean_id_rest(ch: char) -> bool {
    ch.is_ascii_alphanumeric()
        || matches!(ch, '_' | '\'' | '!' | '?')
        || is_lean_letter_like(ch)
        || is_lean_subscript_alnum(ch)
}

pub(super) fn is_ident_char(ch: char) -> bool {
    is_lean_id_rest(ch)
}

fn is_lean_module_ident(name: &str) -> bool {
    let mut chars = name.chars();
    chars.next().is_some_and(is_lean_id_first) && chars.all(is_lean_id_rest)
}

pub(crate) fn format_spec_module_name(stem: &str) -> String {
    let formatted: Vec<String> = stem.split('/').map(canonical_lean_ident_segment).collect();
    format!("Specs.{}", formatted.join("."))
}

pub(crate) fn split_lean_dots(raw: &str) -> Option<Vec<&str>> {
    let mut parts = Vec::new();
    let mut i = 0;
    let mut seg_start = 0;
    while i < raw.len() {
        let ch = raw[i..].chars().next()?;
        if ch == '«' {
            let after = i + '«'.len_utf8();
            let close = raw[after..].find('»')?;
            i = after + close + '»'.len_utf8();
        } else if ch == '.' {
            parts.push(&raw[seg_start..i]);
            i += 1;
            seg_start = i;
        } else {
            i += ch.len_utf8();
        }
    }
    parts.push(&raw[seg_start..]);
    Some(parts)
}

fn scan_token_end(stripped_code: &str, mut i: usize) -> usize {
    while let Some(c) = stripped_code[i..].chars().next() {
        if c.is_whitespace() {
            break;
        }
        if c == '«'
            && let Some(end) = stripped_code[i + '«'.len_utf8()..].find('»')
        {
            i += '«'.len_utf8() + end + '»'.len_utf8();
        } else {
            i += c.len_utf8();
        }
    }
    i
}

pub(crate) fn lean_code_tokens_with_offsets<'a>(
    source: &'a str,
    stripped_code: &'a str,
) -> Vec<(usize, usize, &'a str)> {
    let mut tokens = Vec::new();
    let mut i = 0;
    while let Some(ch) = stripped_code[i..].chars().next() {
        if ch.is_whitespace() {
            i += ch.len_utf8();
            continue;
        }
        let start = i;
        i = scan_token_end(stripped_code, i);
        tokens.push((start, i, &source[start..i]));
    }
    tokens
}

pub(crate) fn parse_lean_ident_segment(segment: &str) -> Option<&str> {
    if let Some(inner) = segment.strip_prefix('«').and_then(|s| s.strip_suffix('»')) {
        (!inner.is_empty() && !inner.contains(['«', '»', '\n', '\r', '\0'])).then_some(inner)
    } else {
        is_lean_module_ident(segment).then_some(segment)
    }
}

pub(crate) fn is_lean_keyword(name: &str) -> bool {
    LEAN_KEYWORD_TOKENS.binary_search(&name).is_ok()
}

pub(crate) fn canonical_lean_ident_segment(decoded: &str) -> String {
    if is_lean_module_ident(decoded) && !is_lean_keyword(decoded) {
        decoded.to_owned()
    } else {
        format!("«{decoded}»")
    }
}

pub(crate) fn canonical_lean_name(raw: &str) -> Option<String> {
    let parts = split_lean_dots(raw)?;
    let mut out = Vec::with_capacity(parts.len());
    for seg in parts {
        out.push(canonical_lean_ident_segment(parse_lean_ident_segment(seg)?));
    }
    (!out.is_empty()).then(|| out.join("."))
}

pub(crate) fn strip_lean_decl_suffix(token: &str) -> &str {
    let mut i = 0;
    while let Some(ch) = token[i..].chars().next() {
        let rest = &token[i..];
        if ch == '«'
            && let Some(end) = rest['«'.len_utf8()..].find('»')
        {
            i += '«'.len_utf8() + end + '»'.len_utf8();
            continue;
        }
        if rest.starts_with(".{") || matches!(ch, ':' | '(' | '{' | '[') {
            return &token[..i];
        }
        i += ch.len_utf8();
    }
    token
}
