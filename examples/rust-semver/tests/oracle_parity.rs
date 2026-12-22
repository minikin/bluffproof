use std::env;
use std::fs::OpenOptions;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::PathBuf;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::{Mutex, OnceLock};

use proptest::prelude::*;
use rust_semver_example::{
    CaretQuery, CaretVerdict, EvalError, MAX_SAFE_INT, SemverTriple, VersionOrder, evaluate_caret,
    evaluate_wire_json,
};
use serde_json::{Value, json};

struct OracleProcess {
    child: Child,
    stdin: BufWriter<ChildStdin>,
    stdout: BufReader<ChildStdout>,
}

impl OracleProcess {
    fn spawn() -> Result<Self, String> {
        let bin = resolve_oracle_bin();
        let mut child = Command::new(&bin)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|err| format!("failed to spawn oracle at {}: {err}", bin.display()))?;

        let stdin = child
            .stdin
            .take()
            .ok_or_else(|| "oracle child missing piped stdin".to_owned())?;
        let stdout = child
            .stdout
            .take()
            .ok_or_else(|| "oracle child missing piped stdout".to_owned())?;

        Ok(Self {
            child,
            stdin: BufWriter::new(stdin),
            stdout: BufReader::new(stdout),
        })
    }

    fn query_line(&mut self, request_line: &str) -> Result<Value, String> {
        self.stdin
            .write_all(request_line.as_bytes())
            .and_then(|()| self.stdin.write_all(b"\n"))
            .and_then(|()| self.stdin.flush())
            .map_err(|err| format!("failed writing to oracle stdin: {err}"))?;

        let mut response_line = String::new();
        let bytes = self
            .stdout
            .read_line(&mut response_line)
            .map_err(|err| format!("failed reading from oracle stdout: {err}"))?;
        if bytes == 0 {
            return Err("oracle closed stdout unexpectedly".to_owned());
        }

        serde_json::from_str::<Value>(response_line.trim_end())
            .map_err(|err| format!("invalid JSON from oracle ({response_line:?}): {err}"))
    }
}

impl Drop for OracleProcess {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

struct OracleClient {
    inner: Mutex<Option<OracleProcess>>,
}

impl OracleClient {
    fn global() -> &'static Self {
        static CLIENT: OnceLock<OracleClient> = OnceLock::new();
        CLIENT.get_or_init(|| Self {
            inner: Mutex::new(None),
        })
    }

    fn query_raw(&self, request_line: &str) -> Result<Value, String> {
        let mut guard = self.inner.lock().expect("oracle mutex poisoned");
        if guard.is_none() {
            *guard = Some(OracleProcess::spawn()?);
        }
        let result = match guard.as_mut() {
            Some(proc) => proc.query_line(request_line),
            None => Err("oracle process not initialized".to_owned()),
        };
        if result.is_err() {
            *guard = None;
        }
        result
    }

    fn query_caret(&self, query: &CaretQuery) -> Result<Value, String> {
        let envelope = json!({
            "spec": "semver-caret",
            "input": query,
        });
        let request_line = serde_json::to_string(&envelope)
            .map_err(|err| format!("failed serializing request: {err}"))?;
        self.query_raw(&request_line)
    }
}

fn resolve_oracle_bin() -> PathBuf {
    match env::var_os("BLUFFPROOF_ORACLE_BIN") {
        Some(path) if !path.is_empty() => PathBuf::from(path),
        _ => PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("formal/.lake/build/bin/bluffproof-oracle"),
    }
}

fn component_strategy() -> impl Strategy<Value = u64> {
    prop_oneof![
        4 => Just(0u64),
        2 => 1u64..=10,
        1 => 11u64..=1000,
        1 => Just(MAX_SAFE_INT - 1),
        1 => Just(MAX_SAFE_INT),
        1 => 0u64..=MAX_SAFE_INT,
    ]
}

fn triple_strategy() -> impl Strategy<Value = SemverTriple> {
    (
        component_strategy(),
        component_strategy(),
        component_strategy(),
    )
        .prop_map(|(major, minor, patch)| SemverTriple::new(major, minor, patch))
}

fn query_strategy() -> impl Strategy<Value = CaretQuery> {
    let independent =
        (triple_strategy(), triple_strategy()).prop_map(|(requirement, candidate)| CaretQuery {
            requirement,
            candidate,
        });

    let nearby = triple_strategy().prop_flat_map(|req| {
        (
            Just(req),
            prop_oneof![
                Just(req),
                (0u64..=2, 0u64..=2, 0u64..=2).prop_map(move |(dm, dn, dp)| SemverTriple::new(
                    req.major.saturating_add(dm).min(MAX_SAFE_INT),
                    req.minor.saturating_add(dn).min(MAX_SAFE_INT),
                    req.patch.saturating_add(dp).min(MAX_SAFE_INT),
                )),
                (0u64..=2, 0u64..=2, 0u64..=2).prop_map(move |(dm, dn, dp)| SemverTriple::new(
                    req.major.saturating_sub(dm),
                    req.minor.saturating_sub(dn),
                    req.patch.saturating_sub(dp),
                )),
                (component_strategy(), component_strategy()).prop_map(move |(minor, patch)| {
                    SemverTriple::new(req.major, if req.minor == 0 { 0 } else { minor }, patch)
                }),
            ],
        )
            .prop_map(|(requirement, candidate)| CaretQuery {
                requirement,
                candidate,
            })
    });

    prop_oneof![
        1 => independent,
        1 => nearby,
    ]
}

/// Records what the crate returned. `bluffproof verify` compares every row with the oracle itself.
/// The row is written before the assertion, so a mismatch is on record whatever the exit status.
fn report_comparison(query: &CaretQuery, actual: &Value) {
    let Some(path) = env::var_os("BLUFFPROOF_PARITY_REPORT") else {
        return;
    };
    let row = json!({"spec": "semver-caret", "input": query, "actual": actual});
    // One write per row, so rows from parallel tests cannot interleave.
    OpenOptions::new()
        .create(true)
        .append(true)
        .open(&path)
        .and_then(|mut report| report.write_all(format!("{row}\n").as_bytes()))
        .unwrap_or_else(|err| panic!("failed to append to BLUFFPROOF_PARITY_REPORT: {err}"));
}

fn assert_parity(query: &CaretQuery) {
    let rust_verdict = evaluate_caret(query)
        .unwrap_or_else(|err| panic!("Rust evaluation failed for {query:?}: {err}"));
    let rust_json = serde_json::to_value(rust_verdict)
        .unwrap_or_else(|err| panic!("failed serializing Rust verdict: {err}"));
    report_comparison(query, &rust_json);

    let oracle_json = OracleClient::global()
        .query_caret(query)
        .unwrap_or_else(|err| panic!("oracle call failed for {query:?}: {err}"));

    assert_eq!(oracle_json, rust_json, "counterexample input: {query:?}");

    let oracle_verdict: CaretVerdict = serde_json::from_value(oracle_json.clone())
        .unwrap_or_else(|err| panic!("failed decoding oracle verdict {oracle_json}: {err}"));
    assert_eq!(oracle_verdict, rust_verdict);
}

#[test]
fn deterministic_caret_cases_match_oracle() {
    let cases = [
        (
            CaretQuery {
                requirement: SemverTriple::new(1, 2, 3),
                candidate: SemverTriple::new(1, 9, 0),
            },
            CaretVerdict {
                compatible: true,
                ordering: VersionOrder::Lt,
            },
        ),
        (
            CaretQuery {
                requirement: SemverTriple::new(0, 2, 3),
                candidate: SemverTriple::new(0, 3, 0),
            },
            CaretVerdict {
                compatible: false,
                ordering: VersionOrder::Lt,
            },
        ),
        (
            CaretQuery {
                requirement: SemverTriple::new(0, 0, 3),
                candidate: SemverTriple::new(0, 0, 4),
            },
            CaretVerdict {
                compatible: false,
                ordering: VersionOrder::Lt,
            },
        ),
        (
            CaretQuery {
                requirement: SemverTriple::new(0, 0, 0),
                candidate: SemverTriple::new(0, 0, 0),
            },
            CaretVerdict {
                compatible: true,
                ordering: VersionOrder::Eq,
            },
        ),
        (
            CaretQuery {
                requirement: SemverTriple::new(0, 0, 0),
                candidate: SemverTriple::new(0, 0, 1),
            },
            CaretVerdict {
                compatible: false,
                ordering: VersionOrder::Lt,
            },
        ),
        (
            CaretQuery {
                requirement: SemverTriple::new(2, 0, 0),
                candidate: SemverTriple::new(1, 9, 9),
            },
            CaretVerdict {
                compatible: false,
                ordering: VersionOrder::Gt,
            },
        ),
        (
            CaretQuery {
                requirement: SemverTriple::new(MAX_SAFE_INT, MAX_SAFE_INT, MAX_SAFE_INT),
                candidate: SemverTriple::new(MAX_SAFE_INT, MAX_SAFE_INT, MAX_SAFE_INT),
            },
            CaretVerdict {
                compatible: true,
                ordering: VersionOrder::Eq,
            },
        ),
    ];

    for (query, expected) in cases {
        assert_parity(&query);
        let verdict = evaluate_caret(&query).expect("valid safe-int query must succeed");
        assert_eq!(expected, verdict, "counterexample input: {query:?}");
        let raw_query = serde_json::to_string(&query).expect("serialize query");
        let wire_out = evaluate_wire_json(&raw_query).expect("wire json evaluation must succeed");
        let round_tripped: CaretVerdict =
            serde_json::from_str(&wire_out).expect("deserialize wire output");
        assert_eq!(expected, round_tripped, "counterexample input: {query:?}");
    }
}

#[test]
fn rejects_above_max_safe_int() {
    let over = MAX_SAFE_INT + 1;
    let queries = [
        CaretQuery {
            requirement: SemverTriple::new(over, 0, 0),
            candidate: SemverTriple::new(0, 0, 0),
        },
        CaretQuery {
            requirement: SemverTriple::new(0, over, 0),
            candidate: SemverTriple::new(0, 0, 0),
        },
        CaretQuery {
            requirement: SemverTriple::new(0, 0, over),
            candidate: SemverTriple::new(0, 0, 0),
        },
        CaretQuery {
            requirement: SemverTriple::new(0, 0, 0),
            candidate: SemverTriple::new(over, 0, 0),
        },
        CaretQuery {
            requirement: SemverTriple::new(0, 0, 0),
            candidate: SemverTriple::new(0, over, 0),
        },
        CaretQuery {
            requirement: SemverTriple::new(0, 0, 0),
            candidate: SemverTriple::new(0, 0, over),
        },
    ];

    for query in queries {
        let rust_err = evaluate_caret(&query).expect_err("Rust must reject MAX_SAFE_INT + 1");
        assert!(
            matches!(rust_err, EvalError::FieldOutOfRange { value, .. } if value == over),
            "unexpected error variant: {rust_err}"
        );

        let oracle_json = OracleClient::global()
            .query_caret(&query)
            .expect("oracle must return JSON error line");
        assert!(
            oracle_json
                .get("error")
                .and_then(Value::as_str)
                .is_some_and(|msg| !msg.is_empty()),
            "expected oracle error object for {query:?}, got {oracle_json}"
        );
    }
}

#[test]
fn oracle_rejects_malformed_wire_payloads() {
    let malformed = [
        r#"{"spec":"semver-caret","input":{"requirement":{"major":1,"minor":2,"patch":3,"extra":0},"candidate":{"major":1,"minor":2,"patch":3}}}"#,
        r#"{"spec":"semver-caret","input":{"requirement":{"major":1,"minor":2},"candidate":{"major":1,"minor":2,"patch":3}}}"#,
        r#"{"spec":"semver-caret","input":{"requirement":{"major":-1,"minor":0,"patch":0},"candidate":{"major":0,"minor":0,"patch":0}}}"#,
        r#"{"spec":"semver-caret","input":{"requirement":{"major":1.5,"minor":0,"patch":0},"candidate":{"major":1,"minor":0,"patch":0}}}"#,
        r#"{"spec":"semver-caret","input":{"requirement":{"major":1e1,"minor":0,"patch":0},"candidate":{"major":10,"minor":0,"patch":0}}}"#,
        r#"{"spec":"semver-caret","input":{"requirement":{"major":-0,"minor":0,"patch":0},"candidate":{"major":0,"minor":0,"patch":0}}}"#,
    ];

    for line in malformed {
        let oracle_json = OracleClient::global()
            .query_raw(line)
            .expect("oracle must return JSON error line");
        assert!(
            oracle_json
                .get("error")
                .and_then(Value::as_str)
                .is_some_and(|msg| !msg.is_empty()),
            "expected error for malformed line {line}, got {oracle_json}"
        );
    }

    let extra_field_payload = r#"{"requirement":{"major":1,"minor":2,"patch":3,"extra":0},"candidate":{"major":1,"minor":2,"patch":3}}"#;
    let err = evaluate_wire_json(extra_field_payload)
        .expect_err("Rust wire parser must reject unknown fields");
    assert!(matches!(err, EvalError::InvalidJson(_)));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(1000))]

    #[test]
    fn rust_matches_lean_oracle_over_1000_cases(query in query_strategy()) {
        assert_parity(&query);
    }
}
