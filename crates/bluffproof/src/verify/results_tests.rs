use std::cell::Cell;
use std::fs;
use std::os::unix::fs::PermissionsExt as _;
use std::path::{Path, PathBuf};

use super::super::cached::ProofCache;
use super::super::native::Programs;
use super::*;
use crate::proof_cache::CacheOptions;

/// Compiled modules, a toolchain and a cache made of small text files. `Specs.A` imports
/// `Specs.Base`, `Specs.B` imports nothing, and `Main` imports both.
struct Fixture {
    dir: tempfile::TempDir,
    packages: Vec<LakePackage>,
    modules: Vec<AuditedModule>,
}

fn module(name: &str, imports: &[&str]) -> AuditedModule {
    AuditedModule {
        name: name.into(),
        proves: true,
        declarations: 1,
        imports: imports.iter().map(|&name| name.to_owned()).collect(),
    }
}

const ALL: [&str; 4] = ["Main", "Specs.A", "Specs.B", "Specs.Base"];

impl Fixture {
    fn new() -> Self {
        let dir = tempfile::tempdir().expect("fixture");
        let package = |name: &str| LakePackage {
            dir: dir.path().join(name),
            lib_dir: dir.path().join(name).join("lib"),
            ir_dir: dir.path().join(name).join("ir"),
            config: toml::Table::new(),
        };
        let fixture = Self {
            packages: vec![package("formal"), package("shared")],
            modules: vec![
                module("Specs.Base", &[]),
                module("Specs.A", &["Specs.Base"]),
                module("Specs.B", &[]),
                module("Main", &["Specs.A", "Specs.B"]),
            ],
            dir,
        };
        for path in [
            "formal/lib/Specs/A.olean",
            "formal/lib/Specs/B.olean",
            "formal/lib/Main.olean",
            "shared/lib/Specs/Base.olean",
            "lean/bin/leanchecker",
            "lean/lib/lean/Init.olean",
            "lean/include/lean.h",
        ] {
            fixture.write(path, path);
        }
        fixture
    }

    fn at(&self, path: &str) -> PathBuf {
        self.dir.path().join(path)
    }

    fn write(&self, path: &str, text: &str) {
        let path = self.at(path);
        fs::create_dir_all(path.parent().expect("parent")).expect("create");
        fs::write(path, text).expect("write");
    }

    fn tools(&self) -> LeanTools {
        let programs = Programs::new(&CacheOptions::default(), true, Path::new("/"));
        LeanTools::of(self.at("lean"), &self.packages[0].lib_dir, programs)
    }

    fn store(&self) -> Store {
        Store::at(&self.at("cache/results"))
    }

    /// Runs `with` on the results for the files as they are now.
    fn results<T>(&self, with: impl FnOnce(&KernelResults<'_>) -> T) -> T {
        let store = self.store();
        let build = Build::read(&self.packages, None).expect("build");
        let found = KernelResults::find(&store, &build, &self.modules, &self.tools());
        with(&found.expect("results"))
    }

    fn passed(&self) -> Vec<String> {
        self.results(|results| {
            results
                .passed()
                .iter()
                .map(|&name| name.to_owned())
                .collect()
        })
    }

    fn check_all(&self) {
        self.results(|results| results.keep(&ALL)).expect("keep");
        assert_eq!(self.passed(), ALL);
    }
}

#[test]
fn a_module_is_checked_again_when_it_or_something_it_imports_changed() {
    let fixture = Fixture::new();
    assert_eq!(fixture.passed(), Vec::<String>::new());
    fixture.check_all();
    // The last part of each line is what still counts.
    for (path, text, kept) in [
        (
            "formal/lib/Specs/B.olean",
            "b",
            &["Specs.A", "Specs.Base"][..],
        ),
        ("formal/lib/Specs/A.olean", "a", &["Specs.B", "Specs.Base"]),
        ("shared/lib/Specs/Base.olean", "base", &["Specs.B"]),
        (
            "formal/lib/Main.olean",
            "m",
            &["Specs.A", "Specs.B", "Specs.Base"],
        ),
        // Parts of a module that Lean writes to files of their own.
        (
            "formal/lib/Specs/A.olean.private",
            "p",
            &["Specs.B", "Specs.Base"],
        ),
        ("formal/lib/Specs/A.ir", "i", &["Specs.B", "Specs.Base"]),
        // A module below another one changes how it is checked.
        (
            "formal/lib/Specs/B/Extra.olean",
            "e",
            &["Main", "Specs.A", "Specs.Base"],
        ),
    ] {
        let before = fs::read(fixture.at(path)).ok();
        fixture.write(path, text);
        assert_eq!(fixture.passed(), kept, "{path}");
        match before {
            Some(before) => fs::write(fixture.at(path), before).expect("restore"),
            None => fs::remove_file(fixture.at(path)).expect("remove"),
        }
        let _ = fs::remove_dir(fixture.at("formal/lib/Specs/B"));
        assert_eq!(fixture.passed(), ALL, "{path} is as it was");
    }
    // A file that no module of these imports.
    fixture.write("formal/lib/Specs/Other.olean", "other");
    assert_eq!(fixture.passed(), ALL);
}

#[test]
fn another_toolchain_or_import_or_an_unclear_file_checks_modules_again() {
    let mut fixture = Fixture::new();
    fixture.check_all();
    let modules = fixture.modules.clone();
    fixture.modules[2].imports.push("Specs.Base".into());
    // `Main` depends on the same files as before.
    assert_eq!(fixture.passed(), ["Main", "Specs.A", "Specs.Base"]);

    // An import nobody knows, as when a program names less than Lean read.
    fixture.modules = modules.clone();
    fixture.modules[0].imports.push("Specs.Unknown".into());
    assert_eq!(fixture.passed(), ["Specs.B"]);
    fixture.modules = modules;
    assert_eq!(fixture.passed(), ALL);

    // One module in two packages.
    fixture.write("shared/lib/Specs/B.olean", "formal/lib/Specs/B.olean");
    assert_eq!(fixture.passed(), ["Specs.A", "Specs.Base"]);
    fs::remove_file(fixture.at("shared/lib/Specs/B.olean")).expect("remove");
    // The same file in another package.
    let (from, to) = ("formal/lib/Specs/B.olean", "shared/lib/Specs/B.olean");
    fs::rename(fixture.at(from), fixture.at(to)).expect("move");
    assert_eq!(fixture.passed(), ["Specs.A", "Specs.Base"]);
    fs::rename(fixture.at(to), fixture.at(from)).expect("move back");
    assert_eq!(fixture.passed(), ALL);

    for path in [
        "lean/bin/leanchecker",
        "lean/lib/lean/Init.olean",
        "lean/include/lean.h",
    ] {
        // The same content again counts as another toolchain, because it may have differed.
        fixture.write(path, path);
        assert_eq!(fixture.passed(), Vec::<String>::new(), "{path}");
        fixture.check_all();
    }
}

/// A name that is a path can stand for the files of another module or for one of Lean's own.
#[test]
fn a_module_whose_name_is_a_path_is_always_checked() {
    let mut fixture = Fixture::new();
    fixture.check_all();
    let named = [
        "«Specs/B»",
        "Specs.«../Specs/B»",
        "Init.«../Specs/B»",
        "Specs.«./B»",
        "«/Specs/B»",
        "Specs.«»",
    ];
    for name in named {
        // The file is there, so that only the name decides.
        let mut modules = fixture.modules.clone();
        modules.push(module(name, &[]));
        std::mem::swap(&mut fixture.modules, &mut modules);
        fixture
            .results(|results| results.keep(&[name]))
            .expect("keep");
        assert_eq!(fixture.passed(), ALL, "{name}");
        // Nor does one that imports it count.
        fixture.modules[2].imports.push(name.into());
        assert!(
            !fixture.passed().contains(&fixture.modules[2].name),
            "{name}"
        );
        fixture.modules = modules;
    }
    // Quotes alone make no path.
    fixture.modules.push(module("Specs.«B»", &[]));
    let quoted = fixture.results(|results| results.names.contains_key("Specs.«B»"));
    assert!(quoted);
}

#[test]
fn results_of_files_that_changed_meanwhile_are_not_kept() {
    let fixture = Fixture::new();
    let kept = fixture.results(|results| {
        fixture.write("formal/lib/Specs/A.olean", "swapped");
        results.keep(&ALL)
    });
    assert!(
        kept.expect_err("changed")
            .contains("changed during the run")
    );
    fixture.write("formal/lib/Specs/A.olean", "formal/lib/Specs/A.olean");
    assert_eq!(fixture.passed(), Vec::<String>::new());

    // Only what was checked is recorded.
    fixture
        .results(|results| results.keep(&["Specs.B"]))
        .expect("keep");
    assert_eq!(fixture.passed(), ["Specs.B"]);
    // A damaged record does not count.
    let record = fs::read_dir(fixture.at("cache/results")).expect("cache");
    let record = record.flatten().next().expect("record").path();
    fs::write(record, "").expect("damage");
    assert_eq!(fixture.passed(), Vec::<String>::new());
}

#[test]
fn constants_are_read_again_when_a_module_the_question_or_lean_changed() {
    let fixture = Fixture::new();
    let runs = Cell::new(0);
    let ask = |modules: &[&str]| {
        let modules: Vec<String> = modules.iter().map(|&name| name.to_owned()).collect();
        let run = || {
            runs.set(runs.get() + 1);
            Ok(format!("answer {}", runs.get()))
        };
        constants(
            &fixture.store(),
            &fixture.packages,
            &fixture.tools(),
            &modules,
            run,
        )
        .expect("answer")
    };
    assert_eq!(ask(&["Specs.A"]), "answer 1");
    assert_eq!(ask(&["Specs.A"]), "answer 1");
    assert_eq!(ask(&["Specs.B"]), "answer 2");
    assert_eq!(ask(&["Specs.A", "Specs.B"]), "answer 3");
    fixture.write("shared/lib/Specs/Base.olean", "base");
    assert_eq!(ask(&["Specs.A"]), "answer 4");
    fixture.write("lean/include/lean.h", "h");
    assert_eq!(ask(&["Specs.A"]), "answer 5");
    // An error is not an answer.
    fixture.write("lean/include/lean.h", "again");
    let modules = ["Specs.A".to_owned()];
    let (store, tools) = (fixture.store(), fixture.tools());
    let failed = || Err("no".to_owned());
    constants(&store, &fixture.packages, &tools, &modules, failed).expect_err("failed");
    // The files changed while the program read them.
    let swapped = || {
        fixture.write("formal/lib/Specs/A.olean", "swapped");
        Ok("wrong".into())
    };
    let answer = constants(&store, &fixture.packages, &tools, &modules, swapped);
    assert_eq!(answer.expect("answer"), "wrong");
    fixture.write("formal/lib/Specs/A.olean", "formal/lib/Specs/A.olean");
    assert_eq!(ask(&["Specs.A"]), "answer 6");
}

/// A run must not pass when the checks may have read other files than Lake built.
#[test]
fn a_build_that_changes_while_the_kernel_checks_it_fails() {
    for (change, passes) in [
        ("true", true),
        ("echo changed > \"$1/Specs/A.olean\"", false),
        ("echo added > \"$1/Specs/A.olean.private\"", false),
        ("rm -f \"$1/Specs/B.olean\"", false),
    ] {
        for cached in [true, false] {
            let fixture = Fixture::new();
            let lib = fixture.packages[0].lib_dir.display().to_string();
            let script = format!("#!/bin/sh\nset -- '{lib}'\n{change}\n");
            fixture.write("lean/bin/leanchecker", &script);
            let program = fixture.at("lean/bin/leanchecker");
            let mode = fs::Permissions::from_mode(0o700);
            fs::set_permissions(program, mode).expect("make it a program");
            let store = cached.then(|| Store::at(&fixture.at("cache/proofs")));
            let mut cache = ProofCache::after_build(store, &fixture.packages);
            let checked = cache
                .check_kernel(&fixture.modules, false, &fixture.tools())
                .and_then(|()| cache.build_unchanged());
            assert_eq!(checked.is_ok(), passes, "{change} {cached}: {checked:?}");
            if let Err(reason) = checked {
                assert!(reason.contains("changed during the run"), "{reason}");
                assert!(!fixture.at("cache/results").exists(), "{change}");
            } else {
                assert_eq!(fixture.at("cache/results").exists(), cached);
            }
        }
    }
}

fn sample_strength(module_name: &str) -> SpecStrength {
    use crate::strength::{FaultReport, FaultStatus, SuiteStrength};

    SpecStrength {
        module_name: module_name.into(),
        status: StrengthStatus::Scored,
        reason: None,
        suites: vec![SuiteStrength {
            suite: "Rust".into(),
            noticed: 2,
            missed: 0,
            noticed_every_run: Some(2),
        }],
        decided_every_run: Some(2),
        candidates: 3,
        undecided: 1,
        left_out: 0,
        harmless: 0,
        not_run: 0,
        untried: 0,
        min_percent: None,
        untested_parts: Vec::new(),
        not_covered: Vec::new(),
        faults: vec![FaultReport {
            status: FaultStatus::Undecided,
            missed_by: Vec::new(),
            reason: Some(Undecided::NoInput),
            change: "`a` became `b`".into(),
            definition: format!("{module_name}.evaluate"),
            file: Some("formal/src/Specs/A.lean".into()),
            line: Some(2),
            catching: None,
        }],
        rules: Some(crate::strength::rules::RuleCheck {
            reason: None,
            inputs: 5,
            contradicted: 2,
            accepted: 0,
            unclear: 0,
            untried: 1,
            out_of_time: 0,
            gaps: Vec::new(),
            unread: Vec::new(),
        }),
    }
}

#[test]
fn strength_is_kept_per_spec_and_invalidated_when_any_dependency_changes() {
    let fixture = Fixture::new();
    fixture.write("formal/bin/bluffproof-oracle", "oracle-v1");
    fixture.write("formal/src/Specs/A.lean", "-- line 1\ndef evaluate := 1\n");
    let oracle = fixture.at("formal/bin/bluffproof-oracle");
    let sources_dir = fixture.at("formal/src");
    let open = || {
        StrengthResults::open(
            fixture.store(),
            &fixture.packages,
            &oracle,
            (fixture.dir.path(), Some(&sources_dir)),
            &fixture.tools(),
        )
        .expect("open strength cache")
    };

    let expected = sample_strength("Specs.A");
    let cache = open();
    assert_eq!(cache.get("job-1"), None);
    cache.keep(
        fixture.dir.path(),
        Some(&sources_dir),
        &[("job-1".into(), &expected)],
    );
    assert_eq!(open().get("job-1"), Some(expected.clone()));
    assert_eq!(open().get("job-2"), None, "another job key misses");

    for (path, changed) in [
        (
            "formal/src/Specs/A.lean",
            "-- added comment\n-- line 1\ndef evaluate := 1\n",
        ),
        ("formal/lib/Specs/A.olean", "recompiled-a"),
        ("shared/lib/Specs/Base.olean", "recompiled-base"),
        ("formal/bin/bluffproof-oracle", "oracle-v2"),
        ("lean/include/lean.h", "toolchain-v2"),
    ] {
        let original = fs::read(fixture.at(path)).expect("read original");
        fixture.write(path, changed);
        assert_eq!(open().get("job-1"), None, "{path} must invalidate strength");
        fs::write(fixture.at(path), original).expect("restore");
    }

    // Transient / incomplete runs must never poison the cache.
    let unavailable = SpecStrength::unavailable("Specs.A".into(), "killed");
    assert!(!is_cacheable_strength(&unavailable));

    let mut crashed = expected.clone();
    crashed.faults[0].reason = Some(Undecided::Crashed);
    crashed.not_run = 1;
    assert!(!is_cacheable_strength(&crashed));

    let mut given_up = expected.clone();
    given_up.not_run = 1;
    assert!(!is_cacheable_strength(&given_up));

    let mut timed_out_rules = expected.clone();
    timed_out_rules.rules.as_mut().expect("rules").out_of_time = 1;
    assert!(!is_cacheable_strength(&timed_out_rules));

    let mut unclear_rules = expected.clone();
    unclear_rules.rules.as_mut().expect("rules").unclear = 2;
    assert!(is_cacheable_strength(&unclear_rules));

    // Mid-run changes to either the compiled modules or the Lean sources prevent storing.
    let before_source_race = open();
    fixture.write("formal/src/Specs/A.lean", "-- mutated mid-run\n");
    before_source_race.keep(
        fixture.dir.path(),
        Some(&sources_dir),
        &[("raced-job".into(), &expected)],
    );
    assert_eq!(open().get("raced-job"), None);
}
