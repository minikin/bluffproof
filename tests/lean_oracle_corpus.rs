use std::path::Path;

use bluffproof_specs::specs;
use proptest::prelude::*;
use proptest::test_runner::FileFailurePersistence;
use serde::Deserialize;
use serde_json::Value;

mod corpus_support;
mod oracle_support;

use oracle_support::{query_raw_oracle, report_comparison};

fn query_envelope_json(slug: &str, raw_input_json: &str) -> Value {
    let envelope = format!(r#"{{"spec":"{slug}","input":{raw_input_json}}}"#);
    let reply = query_raw_oracle(&envelope);
    serde_json::from_str(&reply).unwrap_or_else(|err| {
        panic!("oracle returned invalid JSON ({err}) for {envelope}: {reply}")
    })
}

fn assert_boundaries_and_rejections(
    slug: &str,
    evaluate_wire_fn: fn(&str) -> Result<Value, bluffproof_specs::WireError>,
    boundaries: &[String],
    invalids: &[String],
) {
    assert!(
        boundaries.len() >= 4,
        "[{slug}] expected at least 4 boundary inputs, found {}",
        boundaries.len()
    );
    for raw in boundaries {
        let impl_val = evaluate_wire_fn(raw)
            .unwrap_or_else(|err| panic!("[{slug}] Rust rejected valid boundary '{raw}': {err}"));
        report_comparison(slug, raw, &impl_val.to_string());
        let oracle_val = query_envelope_json(slug, raw);
        assert!(
            oracle_val.get("error").is_none(),
            "[{slug}] Lean oracle rejected valid boundary '{raw}': {oracle_val}"
        );
        assert_eq!(
            oracle_val, impl_val,
            "[{slug}] boundary mismatch; counterexample input: {raw}"
        );
    }

    assert!(
        invalids.len() >= 4,
        "[{slug}] expected at least 4 invalid inputs, found {}",
        invalids.len()
    );
    for raw in invalids {
        let impl_res = evaluate_wire_fn(raw);
        assert!(
            impl_res.is_err(),
            "[{slug}] Rust accepted invalid wire input: {raw}"
        );
        let oracle_val = query_envelope_json(slug, raw);
        assert!(
            oracle_val.get("error").is_some(),
            "[{slug}] Lean accepted invalid wire input '{raw}': {oracle_val}"
        );
    }
}

fn assert_generated_case(
    slug: &str,
    evaluate_wire_fn: fn(&str) -> Result<Value, bluffproof_specs::WireError>,
    raw: &str,
) -> Result<(), TestCaseError> {
    let impl_val = evaluate_wire_fn(raw).map_err(|err| {
        TestCaseError::fail(format!(
            "[{slug}] Rust failed on generated input: {err}\ninput: {raw}"
        ))
    })?;
    report_comparison(slug, raw, &impl_val.to_string());
    let oracle_val = query_envelope_json(slug, raw);
    if oracle_val.get("error").is_some() {
        return Err(TestCaseError::fail(format!(
            "[{slug}] Lean rejected generated input: {oracle_val}\ninput: {raw}"
        )));
    }
    prop_assert!(
        oracle_val == impl_val,
        "[{slug}] counterexample input: {raw}\nexpected: {oracle_val}\nactual: {impl_val}"
    );
    Ok(())
}

#[derive(Deserialize)]
struct SharedFixtureCase {
    spec: String,
    reason: String,
    raw: String,
}

#[derive(Deserialize)]
struct SharedWireFixture {
    rejections: Vec<SharedFixtureCase>,
    acceptances: Vec<SharedFixtureCase>,
}

fn evaluate_slug_wire(slug: &str, raw: &str) -> Result<Value, String> {
    match slug {
        "token-bucket" => bluffproof_specs::evaluate_wire(raw)
            .map_err(|err| err.to_string())
            .and_then(|resp| serde_json::to_value(resp).map_err(|err| err.to_string())),
        "leaky-bucket" => specs::leaky_bucket::evaluate_wire(raw).map_err(|err| err.to_string()),
        "gcra" => specs::gcra::evaluate_wire(raw).map_err(|err| err.to_string()),
        "sliding-window" => {
            specs::sliding_window::evaluate_wire(raw).map_err(|err| err.to_string())
        }
        "circuit-breaker" => {
            specs::circuit_breaker::evaluate_wire(raw).map_err(|err| err.to_string())
        }
        "aimd-backoff" => specs::aimd_backoff::evaluate_wire(raw).map_err(|err| err.to_string()),
        "ipv4-cidr" => specs::ipv4_cidr::evaluate_wire(raw).map_err(|err| err.to_string()),
        "semver" => specs::semver::evaluate_wire(raw).map_err(|err| err.to_string()),
        "leb128" => specs::leb128::evaluate_wire(raw).map_err(|err| err.to_string()),
        "utf8-validator" => {
            specs::utf8_validator::evaluate_wire(raw).map_err(|err| err.to_string())
        }
        "json-pointer" => specs::json_pointer::evaluate_wire(raw).map_err(|err| err.to_string()),
        "json-merge-patch" => {
            specs::json_merge_patch::evaluate_wire(raw).map_err(|err| err.to_string())
        }
        "lamport-clock" => specs::lamport_clock::evaluate_wire(raw).map_err(|err| err.to_string()),
        "vector-clock" => specs::vector_clock::evaluate_wire(raw).map_err(|err| err.to_string()),
        "raft-vote" => specs::raft_vote::evaluate_wire(raw).map_err(|err| err.to_string()),
        "two-phase-commit" => {
            specs::two_phase_commit::evaluate_wire(raw).map_err(|err| err.to_string())
        }
        "lease-lock" => specs::lease_lock::evaluate_wire(raw).map_err(|err| err.to_string()),
        "snowflake-id" => specs::snowflake_id::evaluate_wire(raw).map_err(|err| err.to_string()),
        "g-counter" => specs::g_counter::evaluate_wire(raw).map_err(|err| err.to_string()),
        "pn-counter" => specs::pn_counter::evaluate_wire(raw).map_err(|err| err.to_string()),
        "lww-register" => specs::lww_register::evaluate_wire(raw).map_err(|err| err.to_string()),
        "two-phase-set" => specs::two_phase_set::evaluate_wire(raw).map_err(|err| err.to_string()),
        "or-set" => specs::or_set::evaluate_wire(raw).map_err(|err| err.to_string()),
        "mv-register" => specs::mv_register::evaluate_wire(raw).map_err(|err| err.to_string()),
        "lru-cache" => specs::lru_cache::evaluate_wire(raw).map_err(|err| err.to_string()),
        "lfu-cache" => specs::lfu_cache::evaluate_wire(raw).map_err(|err| err.to_string()),
        "smooth-wrr" => specs::smooth_wrr::evaluate_wire(raw).map_err(|err| err.to_string()),
        "edf-scheduler" => specs::edf_scheduler::evaluate_wire(raw).map_err(|err| err.to_string()),
        "consistent-hash" => {
            specs::consistent_hash::evaluate_wire(raw).map_err(|err| err.to_string())
        }
        "ring-buffer" => specs::ring_buffer::evaluate_wire(raw).map_err(|err| err.to_string()),
        "luhn-checksum" => specs::luhn_checksum::evaluate_wire(raw).map_err(|err| err.to_string()),
        "http-byte-range" => {
            specs::http_byte_range::evaluate_wire(raw).map_err(|err| err.to_string())
        }
        "rbac-policy" => specs::rbac_policy::evaluate_wire(raw).map_err(|err| err.to_string()),
        "totp-window" => specs::totp_window::evaluate_wire(raw).map_err(|err| err.to_string()),
        "double-entry-ledger" => {
            specs::double_entry_ledger::evaluate_wire(raw).map_err(|err| err.to_string())
        }
        "interval-merge" => {
            specs::interval_merge::evaluate_wire(raw).map_err(|err| err.to_string())
        }
        other => panic!("unknown spec slug in fixture: {other}"),
    }
}

#[test]
fn shared_wire_rejection_and_edge_fixture_matches_oracle() {
    let fixture_path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/shared_wire_rejections.json");
    let raw_fixture = std::fs::read_to_string(&fixture_path)
        .unwrap_or_else(|err| panic!("failed to read {}: {err}", fixture_path.display()));
    let fixture: SharedWireFixture = serde_json::from_str(&raw_fixture)
        .unwrap_or_else(|err| panic!("invalid fixture JSON: {err}"));

    assert!(fixture.rejections.len() >= 40);
    assert!(fixture.acceptances.len() >= 2);

    for case in &fixture.rejections {
        let rust_res = evaluate_slug_wire(&case.spec, &case.raw);
        assert!(
            rust_res.is_err(),
            "[{}] Rust accepted shared rejection '{}' ({})",
            case.spec,
            case.reason,
            case.raw
        );
        let oracle_val = query_envelope_json(&case.spec, &case.raw);
        assert!(
            oracle_val.get("error").is_some(),
            "[{}] Lean oracle accepted shared rejection '{}' ({}): {oracle_val}",
            case.spec,
            case.reason,
            case.raw
        );
    }

    for case in &fixture.acceptances {
        let rust_val = evaluate_slug_wire(&case.spec, &case.raw).unwrap_or_else(|err| {
            panic!(
                "[{}] Rust rejected shared acceptance '{}': {err}",
                case.spec, case.reason
            )
        });
        report_comparison(&case.spec, &case.raw, &rust_val.to_string());
        let oracle_val = query_envelope_json(&case.spec, &case.raw);
        assert!(
            oracle_val.get("error").is_none(),
            "[{}] Lean rejected shared acceptance '{}': {oracle_val}",
            case.spec,
            case.reason
        );
        assert_eq!(
            oracle_val, rust_val,
            "[{}] shared acceptance mismatch '{}'; counterexample input: {}",
            case.spec, case.reason, case.raw
        );
    }
}

#[test]
fn rejects_invalid_multiplexer_envelopes() {
    let bad_envelopes = [
        r#"{"spec":"nonexistent-spec","input":{}}"#,
        r#"{"spec":"leaky-bucket","input":{},"extra":1}"#,
        r#"{"spec":123,"input":{}}"#,
        r#"{"spec":"leaky-bucket"}"#,
    ];
    for line in bad_envelopes {
        let reply = query_raw_oracle(line);
        let parsed: Value = serde_json::from_str(&reply)
            .unwrap_or_else(|err| panic!("invalid JSON reply ({err}) for {line}: {reply}"));
        assert!(
            parsed.get("error").is_some(),
            "expected error for malformed envelope '{line}', got {parsed}"
        );
    }
}

macro_rules! corpus_spec_suite {
    ($mod_name:ident, $boundary_test:ident, $prop_test:ident) => {
        #[test]
        fn $boundary_test() {
            let boundaries = corpus_support::$mod_name::boundary_inputs();
            let invalids = corpus_support::$mod_name::invalid_inputs();
            assert_boundaries_and_rejections(
                specs::$mod_name::SPEC_SLUG,
                specs::$mod_name::evaluate_wire,
                &boundaries,
                &invalids,
            );
        }

        proptest! {
            #![proptest_config(ProptestConfig {
                cases: 1000,
                failure_persistence: Some(Box::new(FileFailurePersistence::WithSource(
                    "proptest-regressions"
                ))),
                .. ProptestConfig::default()
            })]

            #[test]
            fn $prop_test(entropy in prop::collection::vec(any::<u64>(), 24..=64)) {
                let raw = corpus_support::$mod_name::gen_input_json(&entropy);
                assert_generated_case(
                    specs::$mod_name::SPEC_SLUG,
                    specs::$mod_name::evaluate_wire,
                    &raw,
                )?;
            }
        }
    };
}

corpus_spec_suite!(
    leaky_bucket,
    spec_02_leaky_bucket_boundaries,
    prop_02_leaky_bucket_1000
);
corpus_spec_suite!(gcra, spec_03_gcra_boundaries, prop_03_gcra_1000);
corpus_spec_suite!(
    sliding_window,
    spec_04_sliding_window_boundaries,
    prop_04_sliding_window_1000
);
corpus_spec_suite!(
    circuit_breaker,
    spec_05_circuit_breaker_boundaries,
    prop_05_circuit_breaker_1000
);
corpus_spec_suite!(
    aimd_backoff,
    spec_06_aimd_backoff_boundaries,
    prop_06_aimd_backoff_1000
);
corpus_spec_suite!(
    ipv4_cidr,
    spec_07_ipv4_cidr_boundaries,
    prop_07_ipv4_cidr_1000
);
corpus_spec_suite!(semver, spec_08_semver_boundaries, prop_08_semver_1000);
corpus_spec_suite!(leb128, spec_09_leb128_boundaries, prop_09_leb128_1000);
corpus_spec_suite!(
    utf8_validator,
    spec_10_utf8_validator_boundaries,
    prop_10_utf8_validator_1000
);
corpus_spec_suite!(
    json_pointer,
    spec_11_json_pointer_boundaries,
    prop_11_json_pointer_1000
);
corpus_spec_suite!(
    json_merge_patch,
    spec_12_json_merge_patch_boundaries,
    prop_12_json_merge_patch_1000
);
corpus_spec_suite!(
    lamport_clock,
    spec_13_lamport_clock_boundaries,
    prop_13_lamport_clock_1000
);
corpus_spec_suite!(
    vector_clock,
    spec_14_vector_clock_boundaries,
    prop_14_vector_clock_1000
);
corpus_spec_suite!(
    raft_vote,
    spec_15_raft_vote_boundaries,
    prop_15_raft_vote_1000
);
corpus_spec_suite!(
    two_phase_commit,
    spec_16_two_phase_commit_boundaries,
    prop_16_two_phase_commit_1000
);
corpus_spec_suite!(
    lease_lock,
    spec_17_lease_lock_boundaries,
    prop_17_lease_lock_1000
);
corpus_spec_suite!(
    snowflake_id,
    spec_18_snowflake_id_boundaries,
    prop_18_snowflake_id_1000
);
corpus_spec_suite!(
    g_counter,
    spec_19_g_counter_boundaries,
    prop_19_g_counter_1000
);
corpus_spec_suite!(
    pn_counter,
    spec_20_pn_counter_boundaries,
    prop_20_pn_counter_1000
);
corpus_spec_suite!(
    lww_register,
    spec_21_lww_register_boundaries,
    prop_21_lww_register_1000
);
corpus_spec_suite!(
    two_phase_set,
    spec_22_two_phase_set_boundaries,
    prop_22_two_phase_set_1000
);
corpus_spec_suite!(or_set, spec_23_or_set_boundaries, prop_23_or_set_1000);
corpus_spec_suite!(
    mv_register,
    spec_24_mv_register_boundaries,
    prop_24_mv_register_1000
);
corpus_spec_suite!(
    lru_cache,
    spec_25_lru_cache_boundaries,
    prop_25_lru_cache_1000
);
corpus_spec_suite!(
    lfu_cache,
    spec_26_lfu_cache_boundaries,
    prop_26_lfu_cache_1000
);
corpus_spec_suite!(
    smooth_wrr,
    spec_27_smooth_wrr_boundaries,
    prop_27_smooth_wrr_1000
);
corpus_spec_suite!(
    edf_scheduler,
    spec_28_edf_scheduler_boundaries,
    prop_28_edf_scheduler_1000
);
corpus_spec_suite!(
    consistent_hash,
    spec_29_consistent_hash_boundaries,
    prop_29_consistent_hash_1000
);
corpus_spec_suite!(
    ring_buffer,
    spec_30_ring_buffer_boundaries,
    prop_30_ring_buffer_1000
);
corpus_spec_suite!(
    luhn_checksum,
    spec_31_luhn_checksum_boundaries,
    prop_31_luhn_checksum_1000
);
corpus_spec_suite!(
    http_byte_range,
    spec_32_http_byte_range_boundaries,
    prop_32_http_byte_range_1000
);
corpus_spec_suite!(
    rbac_policy,
    spec_33_rbac_policy_boundaries,
    prop_33_rbac_policy_1000
);
corpus_spec_suite!(
    totp_window,
    spec_34_totp_window_boundaries,
    prop_34_totp_window_1000
);
corpus_spec_suite!(
    double_entry_ledger,
    spec_35_double_entry_ledger_boundaries,
    prop_35_double_entry_ledger_1000
);
corpus_spec_suite!(
    interval_merge,
    spec_36_interval_merge_boundaries,
    prop_36_interval_merge_1000
);
