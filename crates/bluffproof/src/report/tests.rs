use std::fmt::Write as _;
use std::path::Path;
use std::str::FromStr;

use serde_json::{Value, json};

use crate::diagnostics::{self, Counterexample, Diagnostic};
use crate::gherkin::inputs::code::CodeConstants;
use crate::proof_cache::Source;

use super::format::{
    clip_inline, clip_log, count, escape_text, excerpt, extract_evidence, format_duration,
    join_words, truncate_bytes_utf8,
};
use super::github::{
    axiom_summary, domain_of, render_diagnostics, render_markdown, render_pass_body,
    specs_evidence, split_words,
};
use super::*;

const MARKER: &str = "<!-- bluffproof-report -->";

const SPEC_NAMES: [&str; 36] = [
    "TokenBucket",
    "LeakyBucket",
    "Gcra",
    "SlidingWindow",
    "CircuitBreaker",
    "AimdBackoff",
    "RetryBudget",
    "RaftVote",
    "TwoPhaseCommit",
    "LeaseLock",
    "QuorumRead",
    "LamportClock",
    "VectorClock",
    "HybridClock",
    "GCounter",
    "PnCounter",
    "OrSet",
    "LwwRegister",
    "Leb128",
    "Utf8Validator",
    "Base64",
    "Crc32",
    "JsonPointer",
    "JsonMergePatch",
    "Semver",
    "Ipv4Cidr",
    "HttpByteRange",
    "SnowflakeId",
    "Ulid",
    "DoubleEntryLedger",
    "RingBuffer",
    "LfuCache",
    "IntervalMerge",
    "ConsistentHash",
    "BloomFilter",
    "Pagination",
];

fn spec(name: &str, index: usize) -> SpecReportEntry {
    SpecReportEntry {
        module_name: format!("Specs.{name}"),
        rel_path: format!("Specs/{name}.lean"),
        theorem_count: 4 + index % 4,
        example_count: 8 + index % 7,
        axioms: if index % 7 == 3 {
            vec![String::from("propext")]
        } else {
            Vec::new()
        },
        passed: true,
        comparisons: 0,
    }
}

fn suite(language: &str, command: &str, duration_ms: u64) -> SuiteReportEntry {
    SuiteReportEntry {
        language: String::from(language),
        command: String::from(command),
        passed: true,
        duration_ms,
        detail: String::new(),
        oracle_replies: None,
        suite_reported_comparisons: None,
        comparison_mode: None,
    }
}

fn passing_report() -> VerifyReport {
    let specs: Vec<SpecReportEntry> = SPEC_NAMES
        .iter()
        .enumerate()
        .map(|(index, name)| spec(name, index))
        .collect();
    VerifyReport {
        passed: true,
        toolchain: String::from("leanprover/lean4:v4.36.0"),
        specs_total: specs.len(),
        specs_passed: specs.len(),
        theorems_verified: specs.iter().map(|s| s.theorem_count).sum(),
        examples_verified: specs.iter().map(|s| s.example_count).sum(),
        forbidden_scan: GateStatus::Passed,
        lake_build: GateStatus::Passed,
        kernel_check: GateStatus::Passed,
        axiom_audit: GateStatus::Passed,
        oracle_parity: GateStatus::Passed,
        failure_excerpt: None,
        specs,
        suites: vec![
            suite("Rust", "cargo test --locked --workspace", 3_412),
            suite(
                "TypeScript",
                "/home/runner/work/app/app/node_modules/.bin/vitest run",
                2_180,
            ),
            suite("Python", "pytest", 4_870),
        ],
        total_duration_ms: Some(48_230),
        commit_sha: Some(String::from("a1b2c3d4e5f60718293a4b5c6d7e8f9012345678")),
        run_url: Some(String::from(
            "https://github.com/acme/limiter/actions/runs/7350012345",
        )),
        ..VerifyReport::default()
    }
}

const FAST_CHECK_LOG: &str = "\u{1b}[31m FAIL \u{1b}[39m tests/lean_oracle_token_bucket.test.ts > token bucket > matches the Lean oracle\nError: Property failed after 37 tests\n{ seed: -1819918769, path: \"36:2:1\", endOnFailure: true }\nCounterexample: [{\"capacity\":5,\"refillPerTick\":1,\"requests\":[{\"id\":0,\"cost\":5,\"at\":0},{\"id\":1,\"cost\":1,\"at\":1}]}]\nShrunk 4 time(s)\nGot error: AssertionError: expected { allowedCount: 1, ...(2) } to strictly equal { allowedCount: 2, ...(2) }\n\n- Expected\n+ Received\n\n  Object {\n-   \"allowedCount\": 2,\n+   \"allowedCount\": 1,\n    \"deniedCount\": 0,\n  }\n\n Test Files  1 failed | 17 passed (18)\n";

fn suite_failure_report() -> VerifyReport {
    let mut report = passing_report();
    report.passed = false;
    report.suites[1].passed = false;
    report.suites[1].detail = String::from(FAST_CHECK_LOG);
    report.failure_excerpt = Some(format!(
        "TypeScript ({}):\n{FAST_CHECK_LOG}",
        report.suites[1].command
    ));
    report
}

fn lake_failure_report() -> VerifyReport {
    VerifyReport {
        toolchain: String::from("leanprover/lean4:v4.36.0"),
        specs_total: 36,
        forbidden_scan: GateStatus::Passed,
        lake_build: GateStatus::Failed,
        failure_excerpt: Some(String::from(
            "lake build --wfail failed:\n✖ [14/74] Building Specs.TokenBucket\nerror: Specs/TokenBucket.lean:212:8: unsolved goals\ncase succ\nn : Nat\n⊢ refill (n + 1) ≤ capacity\nerror: Lean exited with code 1\nSome required targets logged failures:\n- Specs.TokenBucket\nerror: build failed\n",
        )),
        total_duration_ms: Some(9_300),
        ..VerifyReport::default()
    }
}

fn count_of(haystack: &str, needle: &str) -> usize {
    haystack.matches(needle).count()
}

fn assert_well_formed(comment: &str) {
    assert!(
        comment.len() <= MAX_COMMENT_CHARS,
        "bytes: {}",
        comment.len()
    );
    assert!(comment.chars().count() <= MAX_COMMENT_CHARS);
    assert_eq!(
        count_of(comment, "<details"),
        count_of(comment, "</details>"),
        "unbalanced <details>"
    );
    let fences = comment
        .lines()
        .filter(|line| line.trim_start_matches("> ").starts_with("```"))
        .count();
    assert_eq!(fences % 2, 0, "unbalanced code fences");
    for banned in [
        '\u{2014}', '\u{2026}', '\u{201c}', '\u{201d}', '\u{2018}', '\u{2019}',
    ] {
        assert!(!strip_fences(comment).contains(banned), "banned {banned:?}");
    }
}

/// Drops fenced code so prose checks do not trip on quoted logs.
fn strip_fences(comment: &str) -> String {
    let mut inside = false;
    comment
        .lines()
        .filter(|line| {
            let is_fence = line.trim_start_matches("> ").starts_with("```");
            inside ^= is_fence;
            !is_fence && !inside
        })
        .fold(String::new(), |mut out, line| {
            out.push_str(line);
            out.push('\n');
            out
        })
}

#[test]
fn clean_pass_renders_strip_scorecard_matrix_and_footer() {
    let comment = render_pr_comment(&passing_report(), MARKER);
    assert_well_formed(&comment);
    assert!(
        comment.starts_with(
            "<!-- bluffproof-report -->\n### ✅ Bluffproof verified · 36 of 36 specs\n"
        )
    );
    assert!(comment.contains(
        "<kbd>✓ Forbidden Scan</kbd> → <kbd>✓ Lake Build</kbd> → <kbd>✓ Kernel Check</kbd> → <kbd>✓ Axiom Audit</kbd> → <kbd>✓ Oracle Parity</kbd> ∎\n"
    ));
    assert!(comment.contains("| **Specs verified** | **36 / 36** | `████████████` 100% · "));
    assert!(comment.contains("0 `sorry` · 31 of 36 specs axiom-free · `propext` in 5"));
    assert!(comment.contains("✓ Rust `proptest` 3.4s"));
    assert!(comment.contains("✓ TypeScript `fast-check` 2.1s"));
    assert!(comment.contains("✓ Python `hypothesis` 4.8s"));
    assert!(comment.contains("| **Differential suites** | **3 / 3** |"));
    assert!(!comment.contains("[!CAUTION]"));
    assert!(!comment.contains("<details open>"));
    assert!(comment.ends_with(
        "<sub>Lean toolchain <code>leanprover/lean4:v4.36.0</code> · verified in 48.2s · commit <a href=\"https://github.com/acme/limiter/commit/a1b2c3d4e5f60718293a4b5c6d7e8f9012345678\"><code>a1b2c3d</code></a> · <a href=\"https://github.com/acme/limiter/actions/runs/7350012345\">CI run</a></sub>\n"
    ));
}

#[test]
fn clean_pass_matrix_lists_every_spec_grouped_by_domain() {
    let comment = render_pr_comment(&passing_report(), MARKER);
    assert!(comment.contains("<summary><b>Specification matrix</b> · 36 specs · "));
    for name in SPEC_NAMES {
        assert_eq!(count_of(&comment, &format!("| `{name}` |")), 1, "{name}");
    }
    assert!(comment.contains("| **Rate limiting** | `Gcra` | "));
    assert!(comment.contains("|  | `LeakyBucket` | "));
    assert!(comment.contains("| **General** | `Pagination` | "));
    let rate = comment.find("**Rate limiting**").unwrap_or(usize::MAX);
    let general = comment.find("**General**").unwrap_or(0);
    assert!(rate < general, "General sorts last");
    assert!(comment.contains("| `propext` | ✓ |"));
    assert!(comment.contains("| none | ✓ |"));
}

#[test]
fn a_parity_failure_after_passing_suites_is_not_shown_as_passed() {
    let mut report = passing_report();
    report.passed = false;
    report.oracle_parity = GateStatus::Failed;
    report.failure_excerpt = Some("no suite ran tests/01_clamp_oracle.rs".into());
    let human = render_human(&report);
    for line in ["Failed stage: Oracle Parity", "Parity: failed"] {
        assert!(human.contains(line), "{line}: {human}");
    }
    assert!(!human.contains("Parity: passed"), "{human}");
}

#[test]
fn a_narrowed_run_names_what_it_left_out() {
    let mut report = passing_report();
    assert!(!render_human(&report).contains("Not run"));
    assert!(!report.to_json().contains("notRun"));
    report.not_run = NotRun {
        specs: (0..12).map(|index| format!("Specs.S{index}")).collect(),
        suites: vec!["python".into()],
    };
    let line = "Not run: specs Specs.S0, Specs.S1, Specs.S2, Specs.S3, Specs.S4, Specs.S5, Specs.S6, Specs.S7, Specs.S8, Specs.S9 and 2 more (because of --spec); suites python (because of --suite)";
    assert!(render_human(&report).contains(line));
    assert!(render_markdown(&report).contains("Not run: specs Specs.S0"));
    assert!(report.to_json().contains("\"notRun\""));
}

#[test]
fn constants_that_were_not_tried_are_named_in_every_report() {
    let mut report = passing_report();
    report.code_constants = vec![CodeConstants {
        numbers: 91,
        left_out: 3,
        partly_tried: 90,
        near_partly_tried: 91,
        inputs: 3_000,
        ..CodeConstants::default()
    }];
    let line = "Constants from the code: 91 numbers and 0 texts gave 3,000 more inputs; 3 constants left out; 90 constants not tried in every field; 91 constants without the numbers next to them in every field";
    assert!(render_human(&report).contains(line));
    let comment = render_pr_comment(&report, MARKER);
    assert!(comment.contains(line), "{comment}");
    let json = report.to_json();
    assert!(
        json.contains("\"leftOut\"") && json.contains("\"partlyTried\""),
        "{json}"
    );
}

#[test]
fn cached_proofs_are_named_in_every_text_report() {
    let mut cache = ProofCacheReport::new(Source::Trusted);
    cache.used = true;
    cache.key = Some("sha256:0123456789abcdef".into());
    let mut report = VerifyReport {
        passed: true,
        proof_cache: Some(cache),
        ..VerifyReport::default()
    };
    for text in [
        render_human(&report),
        render_pr_comment(&report, DEFAULT_MARKER),
    ] {
        assert!(text.contains("proofs were not checked again"), "{text}");
        assert!(text.contains("trusted cache"), "{text}");
    }
    report.proof_cache = Some(ProofCacheReport::new(Source::Local));
    assert!(!render_human(&report).contains("Proof cache"));
    report.proof_cache = Some(ProofCacheReport::unusable("it is damaged".into()));
    assert!(render_human(&report).contains("Proof cache: it is damaged"));
}

#[test]
fn pass_without_suites_warns_and_omits_the_proof_mark() {
    let mut report = passing_report();
    report.oracle_parity = GateStatus::Pending;
    report.suites.clear();
    let comment = render_pr_comment(&report, MARKER);
    assert_well_formed(&comment);
    assert!(comment.contains("<kbd>○ Oracle Parity</kbd>\n"));
    assert!(!comment.contains('∎'));
    assert!(comment.contains("> [!WARNING]\n> No differential suite ran."));
    assert!(comment.contains("| **Differential suites** | **0 / 0** | none detected |"));
}

#[test]
fn suite_failure_shows_caution_failing_row_and_counterexample() {
    let comment = render_pr_comment(&suite_failure_report(), MARKER);
    assert_well_formed(&comment);
    assert!(comment.starts_with(
        "<!-- bluffproof-report -->\n### ❌ Bluffproof verification failed · Oracle Parity\n"
    ));
    assert!(comment.contains(
        "> [!CAUTION]\n> **Oracle Parity failed.**\n> 1 of 3 differential suites failed: **TypeScript**.\n> The Lean gates passed for all 36 specs.\n"
    ));
    assert!(comment.contains("<kbd>✓ Axiom Audit</kbd> → <kbd><b>✗ Oracle Parity</b></kbd>\n"));
    assert!(!comment.contains('∎'));
    assert!(comment.contains(
        "| ✗ **TypeScript** `fast-check` | suite · 2.1s | `vitest run` exited with a failure |"
    ));
    assert!(comment.contains(
        "<details open>\n<summary><b>Counterexample</b> · TypeScript suite</summary>\n\n```diff\n"
    ));
    assert!(comment.contains("! FAIL  tests/lean_oracle_token_bucket.test.ts"));
    assert!(comment.contains("! Counterexample: [{\"capacity\":5,"));
    assert!(comment.contains("-   \"allowedCount\": 2,\n+   \"allowedCount\": 1,\n"));
    assert!(!comment.contains('\u{1b}'), "ANSI escapes are stripped");
    assert_eq!(
        count_of(&comment, "<details open>"),
        1,
        "joined excerpt is not repeated"
    );
    assert!(comment.contains("> [!TIP]\n> Reproduce locally with the same five gates CI ran:\n>\n> ```sh\n> bluffproof verify\n> ```\n"));
    let table = comment.find("| Failing check |").unwrap_or(usize::MAX);
    let matrix = comment
        .find("<summary><b>Specification matrix")
        .unwrap_or(0);
    assert!(
        table < matrix,
        "failing rows come before the collapsed matrix"
    );
    assert!(comment.contains("failed after 48.2s"));
}

#[test]
fn lake_build_failure_names_the_gate_the_module_and_a_spec_command() {
    let comment = render_pr_comment(&lake_failure_report(), MARKER);
    assert_well_formed(&comment);
    assert!(comment.contains("### ❌ Bluffproof verification failed · Lake Build\n"));
    assert!(comment.contains("> **Lake Build failed.**\n> 0 of 36 specs verified. Later stages did not run.\n> The first errors point at `Specs.TokenBucket`.\n"));
    assert!(comment.contains(
        "<kbd>✓ Forbidden Scan</kbd> → <kbd><b>✗ Lake Build</b></kbd> → <kbd>○ Kernel Check</kbd> → <kbd>○ Axiom Audit</kbd> → <kbd>○ Oracle Parity</kbd>\n"
    ));
    assert!(comment.contains("| ✗ **Lake Build** | gate | `lake build --wfail` reported an error or a warning · `Specs.TokenBucket` |"));
    assert!(comment.contains("<summary><b>Diagnostics</b> · Lake Build</summary>"));
    assert!(comment.contains(
        "```diff\n! error: Specs/TokenBucket.lean:212:8: unsolved goals\n! case succ\n! n : Nat\n! ⊢ refill (n + 1) ≤ capacity\n! error: Lean exited with code 1\n! error: build failed\n```\n"
    ));
    assert!(comment.contains("> bluffproof verify --spec Specs.TokenBucket\n"));
    assert!(comment.contains("| **Specs verified** | **0 / 36** | `░░░░░░░░░░░░` 0% |"));
    assert!(comment.contains("0 `sorry` · axiom audit not run"));
    assert!(comment.contains("| **Differential suites** | **0 / 0** | not run |"));
    assert!(!comment.contains("Specification matrix"));
}

#[test]
fn failure_without_a_failed_gate_names_the_stage_where_the_run_stopped() {
    let mut report = passing_report();
    report.passed = false;
    report.oracle_parity = GateStatus::Pending;
    report.suites.clear();
    report.failure_excerpt = Some(String::from(
        "compiled Lean oracle binary not found under formal/.lake/build/bin",
    ));
    let comment = render_pr_comment(&report, MARKER);
    assert_well_formed(&comment);
    assert!(comment.contains("failed · Oracle Parity\n"));
    assert!(
        comment
            .contains("> **The pipeline stopped before Oracle Parity.**\n> Cause: `compiled Lean oracle binary not found under formal/.lake/build/bin`\n")
    );
    assert!(
        comment
            .contains("| ✗ **Oracle Parity** | gate | no suite ran because the compiled Lean oracle was not available |")
    );

    let mut require_suites = passing_report();
    require_suites.passed = false;
    require_suites.oracle_parity = GateStatus::Failed;
    require_suites.suites.clear();
    require_suites.failure_excerpt = Some(String::from(
        "no differential test suites were detected (--require-suites)",
    ));
    let comment = render_pr_comment(&require_suites, MARKER);
    assert_well_formed(&comment);
    assert!(comment.contains("failed · Oracle Parity\n"));
    assert!(comment.contains("> **Oracle Parity failed.**\n"));
    assert!(comment.contains("no differential test suite ran (`--require-suites`)"));

    let discovery = VerifyReport {
        forbidden_scan: GateStatus::Passed,
        failure_excerpt: Some(String::from(
            "Spec discovery failed:\nno matching spec modules discovered under formal/Specs",
        )),
        ..VerifyReport::default()
    };
    let comment = render_pr_comment(&discovery, MARKER);
    assert_well_formed(&comment);
    assert!(comment.contains(
        "> **The pipeline stopped before Lake Build.**\n> Cause: `no matching spec modules discovered under formal/Specs`\n"
    ));
    assert!(comment.contains("spec discovery stopped the run before the build"));
}

#[test]
fn failed_spec_rows_stay_outside_collapsed_details() {
    let mut report = passing_report();
    report.passed = false;
    report.axiom_audit = GateStatus::Failed;
    report.specs_passed = 35;
    report.specs[2].passed = false;
    report.specs[2].axioms = vec![String::from("sorryAx")];
    report.suites.clear();
    report.failure_excerpt = Some(String::from(
        "Axiom audit failed:\nsorryAx detected in Lean axiom audit output",
    ));
    let comment = render_pr_comment(&report, MARKER);
    assert_well_formed(&comment);
    assert!(comment.contains("> 1 of 36 specs failed: `Specs.Gcra`.\n"));
    let row = "| ✗ `Specs.Gcra` | spec · Rate limiting | ";
    let position = comment.find(row).unwrap_or(usize::MAX);
    let first_details = comment.find("<details").unwrap_or(0);
    assert!(
        position < first_details,
        "failed spec row precedes every <details>"
    );
    assert!(comment.contains("| **Rate limiting** | `Gcra` | 6 | 10 | `sorryAx` | ✗ **failed** |"));
    assert!(comment.contains("> bluffproof verify --spec Specs.Gcra\n"));
    assert!(comment.contains("| **Specs verified** | **35 / 36** | `███████████░` 97% · "));
}

#[test]
fn json_counterexample_record_becomes_a_diff() {
    let mut report = suite_failure_report();
    report.suites[1].detail = String::from(
        "{\"spec\":\"TokenBucket\",\"input\":{\"capacity\":5},\"expected\":{\"allowed\":true},\"actual\":{\"allowed\":false}}",
    );
    let comment = render_pr_comment(&report, MARKER);
    assert_well_formed(&comment);
    assert!(comment.contains(
        "```diff\n! spec: \"TokenBucket\"\n! input: {\"capacity\":5}\n- expected: {\"allowed\":true}\n+ actual: {\"allowed\":false}\n```\n"
    ));

    report.suites[1].detail = String::from("{\"error\":\"oracle closed the pipe\",\"code\":32}");
    let comment = render_pr_comment(&report, MARKER);
    assert!(comment.contains(
        "<summary><b>Failure log</b> · TypeScript suite</summary>\n\n```json\n{\n  \"code\": 32,\n"
    ));
}

#[test]
fn framework_banners_are_recognized_as_counterexamples() {
    let proptest = "thread 'prop_matches_oracle' panicked at tests/gcra.rs:88:9:\nTest failed: oracle mismatch.\nminimal failing input: input = Request {\n    burst: 1,\n    at: 0,\n}\n\tsuccesses: 12\n";
    let evidence = extract_evidence(proptest);
    assert!(evidence.counterexample);
    assert_eq!(
        evidence.diff().lines().next().unwrap(),
        "! thread 'prop_matches_oracle' panicked at tests/gcra.rs:88:9:"
    );
    assert_eq!(
        evidence.diff().lines().nth(1).unwrap(),
        "! minimal failing input: input = Request {"
    );
    assert_eq!(evidence.diff().lines().nth(2).unwrap(), "!     burst: 1,");

    let hypothesis = "Falsifying example: test_matches_oracle(\n    payload={'capacity': 0},\n)\nE   AssertionError: assert {'ok': False} == {'ok': True}\n";
    let evidence = extract_evidence(hypothesis);
    assert!(evidence.counterexample);
    assert_eq!(evidence.lines.len(), 3);
    assert_eq!(
        evidence.diff().lines().nth(2).unwrap(),
        "! E   AssertionError: assert {'ok': False} == {'ok': True}"
    );

    let rust_assert = "assertion `left == right` failed: oracle mismatch\n  left: Decision { allowed: false }\n right: Decision { allowed: true }\n";
    let evidence = extract_evidence(rust_assert);
    assert_eq!(
        evidence.diff().lines().nth(1).unwrap(),
        "- left: Decision { allowed: false }"
    );
    assert_eq!(
        evidence.diff().lines().nth(2).unwrap(),
        "+ right: Decision { allowed: true }"
    );

    let quiet = extract_evidence("everything is fine\nnothing to see\n");
    assert!(quiet.lines.is_empty() && !quiet.counterexample);
}

fn huge_report(filler: &str) -> VerifyReport {
    let specs: Vec<SpecReportEntry> = (1..=600)
        .map(|i| SpecReportEntry {
            module_name: format!(
                "Specs.Überprüfung証明{filler}VeryLongSpecificationModuleNumber{i}"
            ),
            rel_path: format!("Specs/Module{i}.lean"),
            theorem_count: 5,
            example_count: 2,
            axioms: vec![String::from("propext"), String::from("Classical.choice")],
            comparisons: 0,
            passed: i % 97 != 0,
        })
        .collect();
    let noisy_line = format!("{filler}日本語のログ 🚀 error: mismatch {filler}\n");
    let mut report = passing_report();
    report.passed = false;
    report.specs_total = specs.len();
    report.specs_passed = specs.iter().filter(|s| s.passed).count();
    report.specs = specs;
    for suite in &mut report.suites {
        suite.passed = false;
        suite.detail = noisy_line.repeat(40_000);
    }
    report.failure_excerpt = Some(noisy_line.repeat(60_000));
    report
}

#[test]
fn a_shortened_report_counts_what_each_list_lost() {
    let mut report = huge_report("");
    report.suites = vec![report.suites[0].clone(); 30];
    report.diagnostics = (0..50)
        .map(|index| {
            Diagnostic::new(
                diagnostics::Stage::LakeBuild,
                diagnostics::Code::Mismatch,
                format!("failure {index}"),
            )
        })
        .collect();
    let shown: Value = serde_json::from_str(&diagnostics::fit(&report)).expect("JSON");
    for (list, total) in [("diagnostics", 50), ("specs", 600), ("suites", 30)] {
        let kept = shown[list].as_array().expect("list").len();
        assert!(kept > 0 && kept < total, "{list}: {kept}");
        assert_eq!(shown["omitted"][list], total - kept, "{list}");
    }
    assert_eq!(shown["specs"][0]["passed"], false, "failures come first");
    report.passed = true;
    let whole: Value = serde_json::from_str(&report.to_json()).expect("JSON");
    assert_eq!(whole["specs"].as_array().expect("specs").len(), 600);
    assert!(whole.get("omitted").is_none());
}

#[test]
fn huge_reports_stay_under_the_cap_on_every_character_alignment() {
    for filler in ["", "a", "ab", "abc", "é", "証", "🚀", "a🚀é証"] {
        let report = huge_report(filler);
        let comment = render_pr_comment(&report, MARKER);
        assert_well_formed(&comment);
        assert!(comment.starts_with("<!-- bluffproof-report -->\n### ❌"));
        assert!(comment.contains("> [!CAUTION]\n"));
        assert!(comment.contains("> bluffproof verify\n"));
        assert!(comment.contains("not listed, to keep this comment under GitHub's size limit"));
        assert!(comment.contains("<summary><b>Specification matrix</b> · showing "));
        assert!(
            comment.trim_end().ends_with("</sub>"),
            "footer survives truncation"
        );
        assert!(
            comment.len() > MAX_COMMENT_CHARS / 2,
            "budget is used, not wasted"
        );
    }
}

#[test]
fn cap_holds_across_spec_counts_and_excerpt_sizes() {
    for specs in [0_usize, 1, 36, 300, 520, 600, 5_000] {
        for excerpt_chars in [0_usize, 1, 4_000, 250_000] {
            let mut report = huge_report("é");
            report.specs.truncate(specs.min(600));
            while report.specs.len() < specs {
                report.specs.push(spec("LateArrival証", report.specs.len()));
            }
            report.specs_total = specs;
            report.suites.truncate(excerpt_chars % 3);
            report.failure_excerpt = Some("🚀".repeat(excerpt_chars));
            let comment = render_pr_comment(&report, MARKER);
            assert_well_formed(&comment);
            assert!(comment.trim_end().ends_with("</sub>"));
            report.passed = true;
            assert_well_formed(&render_pr_comment(&report, MARKER));
        }
    }
}

#[test]
fn truncated_matrix_survives_every_budget_alignment() {
    let mut report = passing_report();
    report.specs = (0..2_000)
        .map(|index| spec(&format!("Module{index}"), index))
        .collect();
    report.specs_total = 2_000;
    report.specs_passed = 2_000;
    for shift in 0..=160 {
        // Each extra toolchain byte moves the matrix budget by one byte.
        report.toolchain = "x".repeat(shift % 80 + 1);
        report.specs[0].module_name = format!("Specs.Module0{}", "y".repeat(shift / 4));
        let comment = render_pr_comment(&report, MARKER);
        assert_well_formed(&comment);
        assert!(
            comment.contains("<summary><b>Specification matrix</b> · showing "),
            "matrix dropped at shift {shift}"
        );
        assert!(comment.contains("more specs not listed"), "shift {shift}");
        assert!(MAX_COMMENT_CHARS - comment.len() < 64, "shift {shift}");
    }
}

#[test]
fn joined_suite_excerpt_is_not_repeated_when_the_first_suite_printed_nothing() {
    let mut report = suite_failure_report();
    report.suites[0].passed = false;
    report.failure_excerpt = Some(format!(
        "Rust (cargo test --locked --workspace):\n\n\nTypeScript ({}):\n{FAST_CHECK_LOG}",
        report.suites[1].command
    ));
    let comment = render_pr_comment(&report, MARKER);
    assert_well_formed(&comment);
    assert_eq!(count_of(&comment, "<details open>"), 1);
    assert!(comment.contains("> 2 of 3 differential suites failed: **Rust**, **TypeScript**.\n"));
}

#[test]
fn six_hundred_passing_specs_keep_the_closing_tags_and_footer() {
    let mut report = huge_report("証🚀");
    report.passed = true;
    report.failure_excerpt = None;
    for spec in &mut report.specs {
        spec.passed = true;
    }
    for suite in &mut report.suites {
        suite.passed = true;
        suite.detail.clear();
    }
    let comment = render_pr_comment(&report, MARKER);
    assert_well_formed(&comment);
    let notice = comment.find("more specs not listed").unwrap_or(usize::MAX);
    let close = comment.rfind("</details>").unwrap_or(0);
    let footer = comment.rfind("<sub>Lean toolchain").unwrap_or(0);
    assert!(notice < close && close < footer);
    assert!(
        MAX_COMMENT_CHARS - comment.len() < 400,
        "rows fill the budget"
    );
}

#[test]
fn hostile_strings_cannot_break_tables_fences_or_mentions() {
    let mut report = suite_failure_report();
    report.specs[0].module_name = String::from("Specs.Bad|Name`<script>");
    report.specs[0].passed = false;
    report.suites[1].language = String::from("Type|Script @octocat <b>");
    report.suites[1].detail =
        String::from("```\nerror: fence breaker\n````\n</details>\n\u{1b}]0;title\u{7}done\n");
    report.toolchain = String::from("lean\n<img src=x>");
    report.run_url = Some(String::from("javascript:alert(1)"));
    report.commit_sha = Some(String::from("not-a-sha"));
    let comment = render_pr_comment(&report, MARKER);
    assert!(comment.len() <= MAX_COMMENT_CHARS);
    assert!(!comment.contains("<script>") && !comment.contains("<img"));
    assert!(!comment.contains("@octocat") && !comment.contains("javascript:"));
    assert!(comment.contains("<code>Specs.Bad&#124;Name&#96;&lt;script&gt;</code>"));
    assert!(comment.contains("**Type&#124;Script &#64;octocat &lt;b&gt;**"));
    assert!(
        comment.contains("`````text\n```\nerror: fence breaker\n````\n</details>\ndone\n`````\n")
    );
    assert!(
        comment.contains("<sub>Lean toolchain <code>lean &lt;img src=x&gt;</code> · failed after")
    );
    assert!(!comment.contains("commit"));
    assert!(
        !comment.contains("> bluffproof verify --spec"),
        "unsafe names never reach a shell command"
    );
}

#[test]
fn custom_marker_is_trimmed_and_stays_on_line_one() {
    let comment = render_pr_comment(&passing_report(), "  <!-- team-a:lean -->\n");
    assert!(comment.starts_with("<!-- team-a:lean -->\n### ✅"));
    assert!(!comment.contains(MARKER));
    assert!(render_markdown(&passing_report()).starts_with("<!-- bluffproof-report -->\n"));
    assert!(
        render_pr_comment(&suite_failure_report(), "<!-- x -->").starts_with("<!-- x -->\n### ❌")
    );
    assert!(validate_comment_marker("<!-->").is_err());
    assert!(validate_comment_marker("<!--->").is_err());
}

#[test]
fn oversized_marker_yields_to_the_size_cap() {
    let marker = "証".repeat(MAX_COMMENT_CHARS);
    let comment = render_pr_comment(&huge_report("é"), &marker);
    assert!(comment.len() <= MAX_COMMENT_CHARS);
    assert!(comment.chars().all(|c| c == '証' || c == '\n'));

    let near = format!("<!-- {} -->", "m".repeat(MAX_COMMENT_CHARS - 2_000));
    let comment = render_pr_comment(&huge_report("é"), &near);
    assert!(comment.len() <= MAX_COMMENT_CHARS);
    assert!(comment.starts_with(&format!("{near}\n### ❌")));
}

#[test]
fn truncate_bytes_utf8_never_splits_a_character() {
    let sample = "aé証🚀";
    for max in 0..=sample.len() + 2 {
        let cut = truncate_bytes_utf8(sample, max);
        assert!(cut.len() <= max && sample.starts_with(cut));
    }
    assert_eq!(truncate_bytes_utf8(sample, 2), "a");
    assert_eq!(truncate_bytes_utf8(sample, 6), "aé証");
    assert_eq!(clip_line("証証証証", 9), "証証...");
    assert_eq!(clip_inline("  a\n\tb\u{1b}[1mc\u{1b}[0m  ", 40), "a  bc");
}

#[test]
fn durations_counts_and_bars_are_formatted_for_scanning() {
    assert_eq!(format_duration(0), "0ms");
    assert_eq!(format_duration(420), "420ms");
    assert_eq!(format_duration(3_449), "3.4s");
    assert_eq!(format_duration(59_999), "59.9s");
    assert_eq!(format_duration(125_000), "2m 05s");
    assert_eq!(format_duration(3_725_000), "1h 02m");
    assert_eq!(format_duration(u64::MAX), "5124095576030h 25m");
    assert_eq!(group_digits(0), "0");
    assert_eq!(group_digits(999), "999");
    assert_eq!(group_digits(1_000), "1,000");
    assert_eq!(group_digits(1_234_567), "1,234,567");
    assert_eq!(count(1, "spec"), "1 spec");
    assert_eq!(count(2_000, "spec"), "2,000 specs");
    assert_eq!(join_words(&["A", "B", "C"]), "A, B and C");

    let mut report = passing_report();
    report.specs_total = 600;
    report.specs_passed = 1;
    assert!(specs_evidence(&report).starts_with("`█░░░░░░░░░░░` 0%"));
    report.specs_passed = 599;
    assert!(specs_evidence(&report).starts_with("`███████████░` 99%"));
    report.specs_passed = usize::MAX;
    report.specs_total = usize::MAX;
    assert!(specs_evidence(&report).starts_with("`████████████` 100%"));
}

#[test]
fn domains_come_from_namespaces_then_vocabulary_then_general() {
    assert_eq!(domain_of("Specs.TokenBucket"), "Rate limiting");
    assert_eq!(domain_of("Specs.CircuitBreaker"), "Resilience");
    assert_eq!(domain_of("Specs.TwoPhaseCommit"), "Coordination");
    assert_eq!(domain_of("Specs.VectorClock"), "Logical clocks");
    assert_eq!(domain_of("Specs.GCounter"), "CRDTs");
    assert_eq!(domain_of("Specs.OrSet"), "CRDTs");
    assert_eq!(domain_of("Specs.LWWRegister"), "CRDTs");
    assert_eq!(domain_of("Specs.Utf8Validator"), "Encoding");
    assert_eq!(domain_of("Specs.JsonMergePatch"), "Data formats");
    assert_eq!(domain_of("Specs.Ipv4Cidr"), "Networking");
    assert_eq!(domain_of("Specs.SnowflakeId"), "Identifiers");
    assert_eq!(domain_of("Specs.DoubleEntryLedger"), "Ledgers and money");
    assert_eq!(domain_of("Specs.ring_buffer"), "Data structures");
    assert_eq!(domain_of("Specs.Billing.ProrationRule"), "Billing");
    assert_eq!(domain_of("Specs.RateLimit.TokenBucket"), "Rate limit");
    assert_eq!(domain_of("Specs.HTTPCache.Etag"), "HTTP cache");
    assert_eq!(domain_of("Specs.ShoppingCart"), "General");
    assert_eq!(domain_of("Payments.Refund"), "Payments");
    assert_eq!(domain_of(""), "General");
    assert_eq!(split_words("LWWRegister"), ["LWW", "Register"]);
    assert_eq!(split_words("Ipv4Cidr"), ["Ipv4", "Cidr"]);
}

#[test]
fn clip_log_keeps_head_and_tail_within_the_byte_budget() {
    let text = (1..=5_000).fold(String::new(), |mut acc, i| {
        let _ = writeln!(acc, "line {i} 証");
        acc
    });
    let log = clip_log(&text, 1_000, 40);
    assert!(log.body.len() <= 1_000);
    assert_eq!(log.total, 5_000);
    assert!(log.shown <= 40 && log.shown > 20);
    assert!(log.body.starts_with("line 1 証\n"));
    assert!(log.body.ends_with("line 5000 証"));
    assert!(log.body.contains(&format!(
        "[{} lines omitted]",
        group_digits(5_000 - log.shown)
    )));

    let short = clip_log("a\nb\n", 1_000, 40);
    assert_eq!(
        (short.body.as_str(), short.shown, short.total),
        ("a\nb", 2, 2)
    );

    let wide = clip_log(&"x".repeat(5_000), 1_000, 40);
    assert!(wide.body.len() <= 1_000);
}

#[test]
fn a_short_excerpt_names_the_failing_input_before_the_rest() {
    let filler = "a line of the test runner that says nothing\n".repeat(40);
    let important = "counterexample input: {\"balance\":0,\"change\":-1,\"limit\":null}\nexpected: {\"accepted\":true,\"balance\":-1,\"owed\":1}\nactual: {\"accepted\":false,\"balance\":0,\"owed\":null}\n";
    let seed = "seed: 3734035561 (set BLUFFPROOF_PARITY_SEED=3734035561 to repeat this run)\n";
    let log = format!("{filler}{important}{seed}{filler}last line");
    let all: Vec<_> = important.lines().chain([seed.trim_end()]).collect();
    for (bytes, kept) in [(4_000, 4), (1_000, 3), (700, 2), (400, 1)] {
        let text = excerpt(&log, bytes);
        assert!(text.len() <= bytes, "{}: {text}", text.len());
        let found: Vec<_> = text.lines().filter(|line| all.contains(line)).collect();
        assert_eq!(found, all[..kept], "{bytes}: {text}");
    }
    // An input that is too long itself does not push out the other lines.
    let oversized = log.replace(":null}", &format!(":{}}}", "1".repeat(300)));
    assert!(excerpt(&oversized, 1_000).contains("expected: "));
}

#[test]
fn omega_constraints_are_not_a_counterexample() {
    let log = "lake build --wfail failed:\nerror: Specs/Shipping.lean:52:2: omega could not prove the goal:\na possible counterexample may satisfy the constraints\n  a ≥ 0\nwhere\n a := ↑input.total\nexpected: a\nactual: b";
    let mut report = VerifyReport {
        forbidden_scan: GateStatus::Passed,
        lake_build: GateStatus::Failed,
        failure_excerpt: Some(log.into()),
        ..VerifyReport::default()
    };
    let human = render_human(&report);
    let comment = render_diagnostics(&report, pipeline(&report), 10_000);
    for text in [&human, &comment] {
        assert!(
            !text.contains("Counterexample") && !text.contains("Input:"),
            "{text}"
        );
        assert!(
            text.contains("Specs/Shipping.lean:52:2: omega could not"),
            "{text}"
        );
        assert!(text.contains("a ≥ 0"), "{text}");
    }
    report.lake_build = GateStatus::Passed;
    report.bdd_scenarios = Some(GateStatus::Failed);
    assert!(render_human(&report).contains("Counterexample (Corpus)"));
}

#[test]
fn a_pass_needs_comparisons_of_every_feature_with_the_built_oracle() {
    let checked = VerifyReport {
        comparisons: 100,
        ..passing_report()
    };
    assert_eq!(checked.decide(0), Decision::Passed);
    for code in [1, 2] {
        assert_eq!(checked.decide(code), Decision::Error);
    }
    for code in [10, 11, 12, 13] {
        assert_eq!(checked.decide(code), Decision::Failed);
    }
    for (gap, reason) in [
        (
            VerifyReport {
                comparisons: 0,
                ..checked.clone()
            },
            "no suite compared the implementation with the model",
        ),
        (
            VerifyReport {
                oracle_parity: GateStatus::Pending,
                ..checked.clone()
            },
            "no suite compared the implementation with the model",
        ),
        (
            VerifyReport {
                oracle_override_unmatched: true,
                ..checked.clone()
            },
            "an oracle this run did not build",
        ),
        (
            VerifyReport {
                uncompared: vec!["Specs.Refunds".into()],
                ..checked.clone()
            },
            "with Specs.Refunds",
        ),
    ] {
        let mut gap = gap;
        gap.decision = gap.decide(0);
        assert_eq!(gap.decision, Decision::NotChecked);
        let human = render_human(&gap);
        assert!(
            human.contains("Not checked: ") && human.contains(reason),
            "{human}"
        );
        let comment = render_pass_body(&gap, pipeline(&gap), 10_000);
        assert!(comment.contains(reason), "{comment}");
        let outputs = render_github_output(&gap, 0, None);
        assert!(outputs.contains("\ndecision=not_checked\n"), "{outputs}");
    }
    // A report from before the field existed never reads as a pass.
    assert_eq!(VerifyReport::default().decision, Decision::Error);
}

#[test]
fn json_keeps_camel_case_keys_and_accepts_reports_without_metadata() {
    let json = serde_json::to_value(passing_report()).unwrap_or_default();
    assert_eq!(json["specsPassed"], 36);
    assert_eq!(json["theoremsVerified"], 198);
    assert_eq!(json["forbiddenScan"], "passed");
    assert_eq!(json["totalDurationMs"], 48_230);
    assert_eq!(json["specs"][0]["moduleName"], "Specs.TokenBucket");

    let bare = serde_json::to_string(&VerifyReport::default()).unwrap_or_default();
    assert!(!bare.contains("totalDurationMs") && !bare.contains("commitSha"));
    assert!(!bare.contains("runUrl"));
    let parsed: VerifyReport = serde_json::from_str(&bare).unwrap_or_else(|_| passing_report());
    assert!(!parsed.passed && parsed.commit_sha.is_none());
    assert_eq!(parsed.lake_build, GateStatus::Pending);
}

#[test]
fn github_outputs_include_all_action_keys_and_multiline_paths() {
    let path = Path::new("reports/\nBLUFFPROOF_OUTPUT\ncomment.md");
    let text = render_github_output(&suite_failure_report(), 1, Some(path));
    assert!(text.starts_with(
        "status=failed\nexit-code=1\nfailed-stage=Oracle Parity\nspecs=36\ntheorems=198\naxiom-free=31\noracle-suites=3\nfailed-suites=1\n"
    ));
    assert!(text.ends_with(
        "report-path<<BLUFFPROOF_OUTPUT_\nreports/\nBLUFFPROOF_OUTPUT\ncomment.md\nBLUFFPROOF_OUTPUT_\n"
    ));
}

#[test]
fn axiom_summary_reports_standard_axioms_when_none_are_free() {
    let mut entry = spec("TokenBucket", 0);
    entry.axioms = vec!["propext".into()];
    assert_eq!(axiom_summary(&[entry]), "standard axioms only");
}

#[test]
fn human_counterexample_reads_bare_expected_and_actual_labels() {
    let mut report = suite_failure_report();
    report.suites[1].detail = String::from("counterexample input: 0\nexpected: 0\nactual: 1\n");
    report.failure_excerpt = None;
    let text = render_human(&report);
    assert!(text.contains("  Input: 0\n  Expected: 0\n  Actual: 1\n"));
    assert_eq!(text.matches("  Input: ").count(), 1);
}

#[test]
fn custom_suite_name_omits_framework_label() {
    let mut report = passing_report();
    report.suites.push(suite("Integration", "just parity", 420));
    let comment = render_pr_comment(&report, MARKER);
    assert!(comment.contains("✓ Integration 420ms"));
}

#[test]
fn human_counterexample_deduplicates_multi_shrink_proptest_output() {
    let mut report = suite_failure_report();
    report.suites[1].detail = String::from(concat!(
        "thread 'det' panicked:\n",
        "assertion `left == right` failed: counterexample input: q1\n",
        "  left: false\n",
        " right: true\n",
        "thread 'prop' panicked:\n",
        "assertion `left == right` failed: counterexample input: q2\n",
        "  left: false\n",
        " right: true\n",
        "minimal failing input: query = q2\n",
    ));
    report.failure_excerpt = None;
    let text = render_human(&report);
    assert!(text.contains("  Input: q1\n  Expected: false\n  Actual: true\n"));
    assert_eq!(text.matches("  Input: ").count(), 1);
    assert_eq!(text.matches("  Expected: ").count(), 1);
    assert_eq!(text.matches("  Actual: ").count(), 1);
}

#[test]
fn human_summary_renders_status_counts_and_failure_details() {
    let text = render_human(&suite_failure_report());
    assert!(text.starts_with("bluffproof verify FAILED: 36/36 specs, 198 theorems, "));
    assert!(text.contains("  [ok] Rust (3.4s): cargo test --locked --workspace\n"));
    assert!(text.contains("  [FAIL] TypeScript (2.1s): "));
    assert!(text.contains("Failed stage: Oracle Parity"));
    assert!(text.contains("Proofs: passed | Corpus: passed | Parity: failed"));
    assert!(text.contains("  Input: [{\"capacity\":5"));
    assert!(text.contains("  Expected:   \"allowedCount\": 2,"));
    assert!(text.contains("  Actual:   \"allowedCount\": 1,"));
    assert!(text.contains("TypeScript suite details:"));
}

#[test]
fn human_counterexample_handles_python_scaffold_pytest_output() {
    let mut report = suite_failure_report();
    report.suites[1].language = String::from("Python");
    report.suites[1].detail = String::from(concat!(
        "    for expected, value in zip(responses, values):\n",
        "        actual = evaluate(value)\n",
        ">       assert expected == actual, _mismatch(value, expected, actual)\n",
        "E       AssertionError: counterexample input: 3\n",
        "E       expected: {'result': 3}\n",
        "E       actual: {'result': 4}\n",
        "E       assert {'result': 3} == {'result': 4}\n",
    ));
    report.failure_excerpt = None;
    let text = render_human(&report);
    assert!(text.contains("  Input: 3\n  Expected: {'result': 3}\n  Actual: {'result': 4}\n"));
    assert_eq!(text.matches("  Expected: ").count(), 1);
    assert_eq!(text.matches("  Actual: ").count(), 1);
}

#[test]
fn spec_discovery_failure_reports_spec_discovery_and_skips_corpus() {
    let discovery = VerifyReport {
        forbidden_scan: GateStatus::Passed,
        failure_excerpt: Some(String::from(
            "Spec discovery failed:\nno matching spec modules discovered under formal/Specs",
        )),
        ..VerifyReport::default()
    };
    let human = render_human(&discovery);
    assert!(human.contains("Failed stage: Spec Discovery\n"));
    assert!(human.contains("Proofs: failed | Corpus: skipped | Parity: skipped\n"));
    let gh = render_github_output(&discovery, 1, None);
    assert!(gh.contains("failed-stage=Spec Discovery\n"));
}

#[test]
fn openspec_summary_names_what_was_left_out() {
    let names = |count: usize| (0..count).map(|n| format!("c{n}")).collect::<Vec<_>>();
    let summary = OpenSpecReport {
        capabilities: names(2),
        unverified_capabilities: names(12),
        changes: names(1),
        pending_changes: Vec::new(),
    }
    .summary("in this run");
    assert_eq!(
        summary,
        "2 of 14 capabilities in this run; not verified: c0, c1, c2, c3, c4, c5, c6, c7, c8, c9 and 2 more; changes applied: c0"
    );
}

#[test]
fn output_format_marker_and_comparison_mode_validate_inputs() {
    assert_eq!(OutputFormat::from_str("human"), Ok(OutputFormat::Human));
    assert_eq!(OutputFormat::from_str("json"), Ok(OutputFormat::Json));
    assert_eq!(
        OutputFormat::from_str("markdown"),
        Ok(OutputFormat::Markdown)
    );
    assert_eq!(
        OutputFormat::from_str("pr-comment"),
        Ok(OutputFormat::PrComment)
    );
    assert!(OutputFormat::from_str("xml").is_err());

    assert!(validate_comment_marker("").is_err());
    assert!(validate_comment_marker("<!-- a\nb -->").is_err());
    assert!(validate_comment_marker("not a comment").is_err());
    assert!(validate_comment_marker("<!-- a --> b -->").is_err());
    assert_eq!(
        validate_comment_marker("  <!-- ok -->  "),
        Ok(String::from("<!-- ok -->"))
    );

    for (raw, expected) in [
        ("null", None),
        ("\"suite_reported\"", Some("suite_reported")),
        ("\"suite_assertions\"", Some("suite_assertions")),
        ("\"runner\"", Some("runner")),
    ] {
        let entry: SuiteReportEntry = serde_json::from_value(json!({
            "language": "Rust",
            "command": "cargo test",
            "passed": true,
            "durationMs": 10,
            "detail": "",
            "comparisonMode": serde_json::from_str::<Value>(raw).unwrap()
        }))
        .unwrap();
        assert_eq!(entry.comparison_mode, expected);
    }
    assert!(
        serde_json::from_value::<SuiteReportEntry>(json!({
            "language": "Rust",
            "command": "cargo test",
            "passed": true,
            "durationMs": 10,
            "detail": "",
            "comparisonMode": "other"
        }))
        .is_err()
    );
}

#[test]
fn all_lean_gates_and_corpus_statuses_render_in_github_and_human() {
    for (scan, build, kernel, audit, bdd, expected_detail) in [
        (
            GateStatus::Failed,
            GateStatus::Pending,
            GateStatus::Pending,
            GateStatus::Pending,
            None,
            "a banned construct",
        ),
        (
            GateStatus::Passed,
            GateStatus::Passed,
            GateStatus::Failed,
            GateStatus::Pending,
            None,
            "`leanchecker` reported",
        ),
        (
            GateStatus::Passed,
            GateStatus::Passed,
            GateStatus::Passed,
            GateStatus::Failed,
            None,
            "`#print axioms` reported",
        ),
        (
            GateStatus::Passed,
            GateStatus::Passed,
            GateStatus::Passed,
            GateStatus::Passed,
            Some(GateStatus::Failed),
            "Corpus",
        ),
    ] {
        let mut report = passing_report();
        report.passed = false;
        report.forbidden_scan = scan;
        report.lake_build = build;
        report.kernel_check = kernel;
        report.axiom_audit = audit;
        report.bdd_scenarios = bdd;
        report.suites.clear();
        let comment = render_pr_comment(&report, MARKER);
        assert_well_formed(&comment);
        assert!(comment.contains(expected_detail), "{comment}");
        assert_ne!(render_human(&report), "");
    }
}

#[test]
fn optional_report_sections_render_in_both_human_and_markdown() {
    let mut report = passing_report();
    report.proof_only = true;
    report.oracle_override = Some(String::from("/tmp/custom-oracle"));
    report.toolchain_path = Some(String::from("/tmp/toolchain"));
    report.toolchain_in_project = Some(true);
    report.warnings = vec![String::from("adapter catches exceptions")];
    report.openspec = Some(OpenSpecReport {
        capabilities: vec![String::from("billing")],
        unverified_capabilities: vec![String::from("auth")],
        changes: Vec::new(),
        pending_changes: vec![String::from("v2")],
    });
    report.ranges = (0..55)
        .map(|i| RangeReport {
            spec: format!("Specs.S{i}"),
            field: String::from("amount"),
            min: 0,
            max: 100,
            input: i % 2 == 0,
            output: i % 2 == 1,
        })
        .collect();
    report.bdd_scenarios = Some(GateStatus::Passed);
    report.total_duration_ms = None;
    report.suites[0].suite_reported_comparisons = Some(42);
    report.suites[0].comparison_mode = Some("runner");
    report.suites[1].suite_reported_comparisons = Some(10);
    report.suites[1].comparison_mode = Some("suite_reported");
    report.suites[2].oracle_replies = Some(99);

    let human = render_human(&report);
    assert!(human.contains("42 comparisons matched oracle"));
    assert!(human.contains("10 suite-reported comparisons matched oracle"));
    assert!(human.contains("99 oracle replies, suite-asserted"));
    assert!(human.contains("5 more, listed in the JSON report"));
    assert!(human.contains("Lean proofs passed. Oracle parity skipped."));

    let comment = render_pr_comment(&report, MARKER);
    assert_well_formed(&comment);
    assert!(comment.contains("<kbd>✓ Corpus</kbd>"));
    assert!(comment.contains("suites ran for"));
    assert!(comment.contains("oracle override"));
    assert!(comment.contains("Ranges:"));

    // Empty specs, empty toolchain, and >4 axioms branches
    let mut bare = VerifyReport {
        passed: true,
        specs_total: 0,
        suites: vec![],
        ..VerifyReport::default()
    };
    let bare_comment = render_pr_comment(&bare, MARKER);
    assert!(bare_comment.contains("### ✅ Bluffproof verified\n"));
    assert!(bare_comment.contains("<code>bluffproof verify</code>"));
    bare.specs = (0..6)
        .map(|i| SpecReportEntry {
            module_name: format!("Specs.A{i}"),
            rel_path: format!("Specs/A{i}.lean"),
            theorem_count: 1,
            example_count: 1,
            axioms: if i == 0 {
                Vec::new()
            } else {
                vec![format!("ax{i}")]
            },
            passed: true,
            comparisons: 0,
        })
        .collect();
    assert!(axiom_summary(&bare.specs).contains("1 more"));

    // Oversized passing marker falls back to render_minimal
    let huge_marker = "a".repeat(MAX_COMMENT_CHARS);
    assert!(render_pr_comment(&bare, &huge_marker).len() <= MAX_COMMENT_CHARS);
}

#[test]
fn counterexample_steps_escape_text_and_full_log_helpers() {
    let mut report = suite_failure_report();
    report.diagnostics = (0..8)
        .map(|i| {
            let mut diag = Diagnostic::new(
                diagnostics::Stage::OracleParity,
                diagnostics::Code::Mismatch,
                format!("mismatch {i}"),
            );
            if i == 0 {
                diag.counterexample = Some(Counterexample {
                    input: json!({"x": 1}),
                    expected: json!({"y": 2}),
                    actual: json!({"y": 3}),
                    suite: Some(String::from("Rust")),
                    seed: Some(7),
                    steps: Some(String::from("\n  Step 1: init")),
                });
            }
            diag
        })
        .collect();
    let human = render_human(&report);
    assert!(human.contains("Counterexample (Rust suite)\n  Step 1: init"));
    assert!(human.contains("and 2 more"));

    let log = full_log(&report);
    assert!(log.contains("TypeScript suite:"));
    assert!(counterexample("counterexample input: 1\nexpected: 2\nactual: 3\n", None).is_some());
    assert_eq!(
        escape_text("&<>\"|`*_[]~\\#@a"),
        "&amp;&lt;&gt;&quot;&#124;&#96;&#42;&#95;&#91;&#93;&#126;&#92;&#35;&#64;a"
    );
}
