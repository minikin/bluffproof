//! The bytes `bluffproof compile` writes for features that predate a change to the compiler.
//!
//! `fixtures/compile-snapshot/digests.txt` holds one digest per generated file. A change that is
//! meant to alter generated files updates it with
//! `UPDATE_COMPILE_SNAPSHOT=1 cargo test -p bluffproof --test compile_snapshot`.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn workspace() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn write(path: &Path, bytes: &[u8]) {
    fs::create_dir_all(path.parent().expect("parent")).expect("create parent");
    fs::write(path, bytes).expect("write fixture");
}

/// 64-bit FNV-1a, which tells two versions of a generated file apart.
fn digest(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |hash, byte| {
        (hash ^ u64::from(*byte)).wrapping_mul(0x0100_0000_01b3)
    })
}

/// `lean-toolchain` is left out, because a Lean upgrade changes it and nothing the compiler decides.
fn files(root: &Path, dir: &Path, found: &mut BTreeMap<String, Vec<u8>>) {
    for entry in fs::read_dir(dir).expect("read project") {
        let path = entry.expect("entry").path();
        if path.is_dir() {
            files(root, &path, found);
        } else if !path.ends_with("formal/lean-toolchain") {
            let name = path.strip_prefix(root).expect("project file");
            found.insert(
                name.display().to_string(),
                fs::read(&path).expect("read generated file"),
            );
        }
    }
}

/// Every feature this test compiles: `(name, path in the project, source)`.
fn features() -> Vec<(String, &'static str, Vec<u8>)> {
    let read =
        |path: PathBuf| fs::read(&path).unwrap_or_else(|err| panic!("{}: {err}", path.display()));
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/compile-snapshot");
    let examples = workspace().join("examples");
    let mut found = Vec::new();
    for (name, target, source) in [
        (
            "bdd-access",
            "specs/01-access.feature.md",
            examples.join("bdd-access/specs/01-access.feature.md"),
        ),
        (
            "bdd-rate-limit",
            "specs/01-rate-limit.feature.md",
            examples.join("bdd-rate-limit/specs/01-rate-limit.feature.md"),
        ),
        (
            "openspec-shipping",
            "openspec/specs/shipping/quote/spec.md",
            examples.join("openspec-shipping/openspec/specs/shipping/quote/spec.md"),
        ),
        (
            "every-type",
            "specs/every-type.feature",
            fixtures.join("every-type.feature"),
        ),
        (
            "nested",
            "specs/nested.feature.md",
            fixtures.join("nested.feature.md"),
        ),
        (
            "finite",
            "specs/finite.feature",
            fixtures.join("finite.feature"),
        ),
    ] {
        found.push((name.to_owned(), target, read(source)));
    }
    found
}

fn compiled(name: &str, target: &str, source: &[u8], library: bool) -> BTreeMap<String, Vec<u8>> {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    write(&root.join(target), source);
    let (cargo, npm, python) = if library {
        (
            "[dev-dependencies]\nproptest = \"1\"\n",
            "{\"devDependencies\":{\"fast-check\":\"*\",\"vitest\":\"*\"}}",
            "[project]\ndependencies = [\"hypothesis\"]\n",
        )
    } else {
        ("", "{}", "")
    };
    write(&root.join("Cargo.toml"), cargo.as_bytes());
    write(&root.join("package.json"), npm.as_bytes());
    write(&root.join("pyproject.toml"), python.as_bytes());
    let module = b"module example.com/snapshot\n\ngo 1.21\n";
    write(&root.join("go.mod"), module);
    if target.starts_with("openspec/") {
        write(
            &root.join(".bluffproof.toml"),
            b"[openspec]\ncapabilities = [\"shipping/quote\"]\n",
        );
    }
    let output = Command::new(env!("CARGO_BIN_EXE_bluffproof"))
        .current_dir(root)
        .args(["compile", "--no-agents"])
        .output()
        .expect("run compile");
    assert!(output.status.success(), "{name}: {output:?}");
    let mut found = BTreeMap::new();
    for dir in ["formal", "tests"] {
        files(root, &root.join(dir), &mut found);
    }
    found
}

#[test]
fn existing_features_compile_to_the_same_bytes() {
    let snapshot =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/compile-snapshot/digests.txt");
    let mut actual = String::new();
    for (name, target, source) in features() {
        for library in [false, true] {
            let kind = if library { "libraries" } else { "plain" };
            for (path, bytes) in compiled(&name, target, &source, library) {
                writeln!(actual, "{:016x} {name} {kind} {path}", digest(&bytes))
                    .expect("write to a string");
            }
        }
    }
    if std::env::var_os("UPDATE_COMPILE_SNAPSHOT").is_some() {
        fs::write(&snapshot, &actual).expect("update the snapshot");
        return;
    }
    let expected = fs::read_to_string(&snapshot).expect("read the snapshot");
    let changed: Vec<_> = actual
        .lines()
        .filter(|line| !expected.lines().any(|old| old == *line))
        .collect();
    assert!(
        changed.is_empty() && expected.lines().count() == actual.lines().count(),
        "generated files changed. If that is intended, run this test with UPDATE_COMPILE_SNAPSHOT=1:\n{}",
        changed.join("\n")
    );
}
