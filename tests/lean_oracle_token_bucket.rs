use bluffproof_specs::{
    Config, MAX_SAFE_INT, OracleRequest, OracleResponse, Request, evaluate, evaluate_wire,
};
use proptest::prelude::*;
use proptest::test_runner::FileFailurePersistence;

mod oracle_support;

use oracle_support::{query_raw_oracle, report_comparison};

fn query_oracle(request: &OracleRequest) -> (String, OracleResponse) {
    let request_json = serde_json::to_string(request)
        .expect("OracleRequest serialization to NDJSON should never fail");
    // The envelope names the route, so `bluffproof verify` can credit the reply to TokenBucket.
    let trimmed = query_raw_oracle(&format!(
        r#"{{"spec":"token-bucket","input":{request_json}}}"#
    ));

    let response: OracleResponse = serde_json::from_str(&trimmed).unwrap_or_else(|err| {
        if let Ok(value) = serde_json::from_str::<serde_json::Value>(&trimmed)
            && let Some(error_field) = value.get("error")
        {
            panic!(
                "Lean oracle returned error ({error_field}); raw line: {trimmed}; input: {request_json}"
            );
        }
        panic!(
            "Lean oracle returned invalid or mismatched JSON ({err}); raw line: {trimmed}; input: {request_json}"
        );
    });

    (request_json, response)
}

fn assert_matches_oracle(request: &OracleRequest) {
    let (request_json, oracle_resp) = query_oracle(request);
    let rust_resp = evaluate(request).expect("generated request satisfies MAX_SAFE_INT");
    let rust_json = serde_json::to_string(&rust_resp).expect("OracleResponse serializes");
    report_comparison("token-bucket", &request_json, &rust_json);
    assert_eq!(
        oracle_resp, rust_resp,
        "counterexample input: {request_json}"
    );
}

#[derive(Debug, Clone, Copy)]
enum TimeStep {
    Same,
    ForwardSmall(u64),
    SkewBackSmall(u64),
    Exact(u64),
}

fn arb_safe_u64() -> impl Strategy<Value = u64> {
    prop_oneof![
        2 => Just(0),
        2 => Just(1),
        2 => Just(MAX_SAFE_INT),
        1 => (MAX_SAFE_INT - 100)..=MAX_SAFE_INT,
        3 => 0_u64..=100,
        3 => 0_u64..=MAX_SAFE_INT,
    ]
}

fn arb_initial_tokens(capacity: u64) -> BoxedStrategy<u64> {
    if capacity < MAX_SAFE_INT {
        let above_cap_small = (capacity + 1)..=capacity.saturating_add(64).min(MAX_SAFE_INT);
        let above_cap_any = (capacity + 1)..=MAX_SAFE_INT;
        prop_oneof![
            2 => Just(0),
            2 => Just(1),
            2 => Just(capacity),
            3 => above_cap_small,
            2 => above_cap_any,
            3 => 0_u64..=capacity,
        ]
        .boxed()
    } else {
        arb_safe_u64().boxed()
    }
}

fn arb_config() -> impl Strategy<Value = Config> {
    arb_safe_u64().prop_flat_map(|capacity| {
        (
            Just(capacity),
            arb_initial_tokens(capacity),
            arb_safe_u64(),
            arb_safe_u64(),
        )
            .prop_map(
                |(capacity, initial_tokens, refill_per_ms, initial_time_ms)| Config {
                    capacity,
                    initial_tokens,
                    refill_per_ms,
                    initial_time_ms,
                },
            )
    })
}

fn arb_request_id() -> impl Strategy<Value = u64> {
    prop_oneof![
        6 => 0_u64..6,
        1 => Just(MAX_SAFE_INT),
        2 => 0_u64..=MAX_SAFE_INT,
    ]
}

fn arb_cost(capacity: u64) -> impl Strategy<Value = u64> {
    let near_cap_hi = capacity.saturating_add(10).min(MAX_SAFE_INT);
    prop_oneof![
        2 => Just(0),
        2 => Just(1),
        1 => Just(capacity),
        1 => Just(MAX_SAFE_INT),
        2 => 0_u64..=100,
        4 => 0_u64..=near_cap_hi,
        2 => 0_u64..=MAX_SAFE_INT,
    ]
}

fn arb_time_step() -> impl Strategy<Value = TimeStep> {
    prop_oneof![
        2 => Just(TimeStep::Same),
        4 => (1_u64..=100).prop_map(TimeStep::ForwardSmall),
        3 => (1_u64..=100).prop_map(TimeStep::SkewBackSmall),
        3 => arb_safe_u64().prop_map(TimeStep::Exact),
    ]
}

fn arb_requests(config: Config) -> impl Strategy<Value = Vec<Request>> {
    let step_spec = (arb_request_id(), arb_cost(config.capacity), arb_time_step());
    let non_empty = prop::collection::vec(step_spec, 1..=24).prop_map(move |specs| {
        let mut highest_ms = config.initial_time_ms;
        specs
            .into_iter()
            .map(|(request_id, cost, time_step)| {
                let timestamp_ms = match time_step {
                    TimeStep::Same => highest_ms,
                    TimeStep::ForwardSmall(delta) => {
                        let next = highest_ms.saturating_add(delta).min(MAX_SAFE_INT);
                        highest_ms = next;
                        next
                    }
                    TimeStep::SkewBackSmall(delta) => highest_ms.saturating_sub(delta),
                    TimeStep::Exact(ts) => {
                        highest_ms = highest_ms.max(ts);
                        ts
                    }
                };
                Request {
                    request_id,
                    timestamp_ms,
                    cost,
                }
            })
            .collect()
    });

    prop_oneof![
        1 => Just(Vec::new()),
        9 => non_empty,
    ]
}

fn arb_oracle_request() -> impl Strategy<Value = OracleRequest> {
    arb_config().prop_flat_map(|config| {
        (Just(config), arb_requests(config))
            .prop_map(|(config, requests)| OracleRequest { config, requests })
    })
}

#[test]
fn empty_requests_match_lean_oracle() {
    let normal = OracleRequest {
        config: Config {
            capacity: 10,
            initial_tokens: 4,
            refill_per_ms: 2,
            initial_time_ms: 100,
        },
        requests: Vec::new(),
    };
    let clamped_max = OracleRequest {
        config: Config {
            capacity: 5,
            initial_tokens: MAX_SAFE_INT,
            refill_per_ms: 0,
            initial_time_ms: MAX_SAFE_INT,
        },
        requests: Vec::new(),
    };

    assert_matches_oracle(&normal);
    assert_matches_oracle(&clamped_max);
}

#[test]
fn zero_capacity_and_clock_skew_match_lean_oracle() {
    let zero_cap = OracleRequest {
        config: Config {
            capacity: 0,
            initial_tokens: 10,
            refill_per_ms: MAX_SAFE_INT,
            initial_time_ms: 10,
        },
        requests: vec![
            Request {
                request_id: 1,
                timestamp_ms: 20,
                cost: 0,
            },
            Request {
                request_id: 1,
                timestamp_ms: 30,
                cost: 0,
            },
            Request {
                request_id: 2,
                timestamp_ms: 30,
                cost: 1,
            },
        ],
    };
    let skew_and_overfill = OracleRequest {
        config: Config {
            capacity: 5,
            initial_tokens: 99,
            refill_per_ms: 3,
            initial_time_ms: 50,
        },
        requests: vec![
            Request {
                request_id: 7,
                timestamp_ms: 20,
                cost: 5,
            },
            Request {
                request_id: 7,
                timestamp_ms: 100,
                cost: 1,
            },
        ],
    };

    assert_matches_oracle(&zero_cap);
    assert_matches_oracle(&skew_and_overfill);
}

#[test]
fn replay_retry_and_asymmetric_denied_skew_match_lean_oracle() {
    let scenario_one = OracleRequest {
        config: Config {
            capacity: 10,
            initial_tokens: 4,
            refill_per_ms: 2,
            initial_time_ms: 100,
        },
        requests: vec![
            Request {
                request_id: 1,
                timestamp_ms: 102,
                cost: 6,
            },
            Request {
                request_id: 2,
                timestamp_ms: 102,
                cost: 5,
            },
            Request {
                request_id: 1,
                timestamp_ms: 105,
                cost: 1,
            },
            Request {
                request_id: 2,
                timestamp_ms: 104,
                cost: 5,
            },
            Request {
                request_id: 3,
                timestamp_ms: 0,
                cost: 1,
            },
        ],
    };
    let denied_then_skew = OracleRequest {
        config: Config {
            capacity: 100,
            initial_tokens: 4,
            refill_per_ms: 2,
            initial_time_ms: 100,
        },
        requests: vec![
            Request {
                request_id: 1,
                timestamp_ms: 103,
                cost: 50,
            },
            Request {
                request_id: 2,
                timestamp_ms: 101,
                cost: 7,
            },
            Request {
                request_id: 3,
                timestamp_ms: 103,
                cost: 99,
            },
        ],
    };
    let max_safe_refill = OracleRequest {
        config: Config {
            capacity: MAX_SAFE_INT,
            initial_tokens: 1,
            refill_per_ms: MAX_SAFE_INT,
            initial_time_ms: 0,
        },
        requests: vec![
            Request {
                request_id: 0,
                timestamp_ms: MAX_SAFE_INT,
                cost: MAX_SAFE_INT,
            },
            Request {
                request_id: 0,
                timestamp_ms: 0,
                cost: 0,
            },
        ],
    };

    assert_matches_oracle(&scenario_one);
    assert_matches_oracle(&denied_then_skew);
    assert_matches_oracle(&max_safe_refill);
}

#[test]
fn wire_contract_rejects_out_of_range_unknown_fields_and_non_canonical_numbers() {
    let invalid_inputs = [
        r#"{"config":{"capacity":9007199254740992,"initialTokens":0,"refillPerMs":0,"initialTimeMs":0},"requests":[]}"#,
        r#"{"config":{"capacity":10,"initialTokens":0,"refillPerMs":0,"initialTimeMs":9007199254740992},"requests":[]}"#,
        r#"{"config":{"capacity":10,"initialTokens":0,"refillPerMs":0,"initialTimeMs":0},"requests":[{"requestId":1,"timestampMs":0,"cost":9007199254740992}]}"#,
        r#"{"config":{"capacity":9007199254740990.5,"initialTokens":0,"refillPerMs":0,"initialTimeMs":0},"requests":[]}"#,
        r#"{"config":{"capacity":10,"initialTokens":0,"refillPerMs":1.0,"initialTimeMs":0},"requests":[]}"#,
        r#"{"config":{"capacity":10,"initialTokens":0,"refillPerMs":1e1,"initialTimeMs":0},"requests":[]}"#,
        r#"{"config":{"capacity":10,"initialTokens":0,"refillPerMs":-0,"initialTimeMs":0},"requests":[]}"#,
        r#"{"config":{"capacity":10,"initialTokens":0,"refillPerMs":0,"initialTimeMs":0},"requests":[{"requestId":1,"timestampMs":0,"cost":-1}]}"#,
        r#"{"config":{"capacity":10,"initialTokens":0,"refillPerMs":0,"initialTimeMs":0},"requests":[{"requestId":1,"timestampMs":0,"cost":"3"}]}"#,
        r#"{"extra":1,"config":{"capacity":10,"initialTokens":0,"refillPerMs":0,"initialTimeMs":0},"requests":[]}"#,
        r#"{"config":{"capacity":10,"initialTokens":0,"refillPerMs":0,"initialTimeMs":0,"extra":1},"requests":[]}"#,
        r#"{"config":{"capacity":10,"initialTokens":0,"refillPerMs":0,"initialTimeMs":0},"requests":[{"requestId":1,"timestampMs":0,"cost":0,"extra":1}]}"#,
    ];

    for payload in invalid_inputs {
        evaluate_wire(payload).expect_err("Rust evaluate_wire must reject out-of-contract payload");
        let oracle_raw = query_raw_oracle(payload);
        let parsed: serde_json::Value =
            serde_json::from_str(&oracle_raw).expect("oracle error response must be valid JSON");
        assert!(
            parsed.get("error").is_some(),
            "oracle should return error for invalid input {payload}, got {oracle_raw}"
        );
    }

    let blank_raw = query_raw_oracle("   ");
    let blank_parsed: serde_json::Value =
        serde_json::from_str(&blank_raw).expect("blank line error response must be valid JSON");
    assert!(
        blank_parsed.get("error").is_some(),
        "oracle should reply with JSON error on blank line, got {blank_raw}"
    );
}

proptest! {
    #![proptest_config(ProptestConfig {
        cases: 1000,
        failure_persistence: Some(Box::new(FileFailurePersistence::WithSource("proptest-regressions"))),
        ..ProptestConfig::default()
    })]

    #[test]
    fn proptest_matches_lean_oracle(request in arb_oracle_request()) {
        assert_matches_oracle(&request);
    }
}
