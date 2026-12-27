use std::os::unix::fs::{PermissionsExt as _, symlink};

use serde_json::json;

use super::super::lean_tools::LeanTools;
use super::*;

/// The toolchain of this workspace, or `None` without Lean, which CI does not accept.
fn toolchain() -> Option<PathBuf> {
    let workspace = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let local = workspace.join(".elan");
    let mut lean = Command::new("lean");
    if local.join("bin/lean").is_file() {
        lean = Command::new(local.join("bin/lean"));
        lean.env("ELAN_HOME", &local);
    }
    lean.arg("--print-prefix")
        .current_dir(workspace.join("formal"));
    let output = lean.output().ok().filter(|output| output.status.success());
    let Some(output) = output else {
        let ci = env::var_os("CI").is_some_and(|ci| !ci.is_empty() && ci != "false" && ci != "0");
        assert!(
            !ci,
            "Lean is unavailable, and CI requires the Lean toolchain"
        );
        eprintln!("skipping: Lean is unavailable");
        return None;
    };
    Some(PathBuf::from(
        String::from_utf8_lossy(&output.stdout).trim(),
    ))
}

const HELLO: Program = Program {
    name: "hello",
    text: "def main (args : List String) : IO UInt32 := do\n  IO.println s!\"hello {args}\"\n  return 3\n",
    repeated: false,
};

fn programs(store: Option<Store>) -> Programs {
    Programs::with(Compiled::All, store)
}

fn hello(program: &Path) -> String {
    let output = Command::new(program).arg("you").output().expect("run");
    assert_eq!(output.status.code(), Some(3), "{output:?}");
    String::from_utf8(output.stdout).expect("text")
}

fn only_file(dir: &Path) -> PathBuf {
    let mut files = fs::read_dir(dir).expect("cache").flatten();
    let file = files.next().expect("a program").path();
    assert!(files.next().is_none(), "{file:?} is not the only one");
    file
}

#[test]
fn a_program_is_compiled_once_and_a_changed_file_is_never_run() {
    let Some(sysroot) = toolchain() else {
        return;
    };
    let cache = tempfile::tempdir().expect("cache");
    let dir = cache.path().join("programs");
    let run = || programs(Some(Store::at(&dir)));

    let first = run();
    let path = first.path(&sysroot, &HELLO).expect("compiled");
    assert_eq!(hello(&path), "hello [you]\n");
    assert!(
        !path.starts_with(cache.path()),
        "it runs from a private directory"
    );
    let mode = fs::metadata(path.parent().expect("parent")).expect("directory");
    assert_eq!(mode.permissions().mode() & 0o077, 0);
    let kept = only_file(&dir);
    let content = fs::read(&kept).expect("kept");

    // Shows which file a run used: this one prints something else, and its hash is right.
    let name = kept.file_stem().expect("name").to_str().expect("text");
    let script = b"#!/bin/sh\necho kept\nexit 3\n";
    Store::at(&dir).keep_program(name, script).expect("keep");
    drop(first);
    assert!(!path.exists(), "the private directory is gone with its run");
    let again = run();
    assert_eq!(
        hello(&again.path(&sysroot, &HELLO).expect("kept")),
        "kept\n"
    );

    let compiled_again = |what: &str| {
        let run = run();
        let path = run.path(&sysroot, &HELLO).expect("compiled");
        assert_eq!(hello(&path), "hello [you]\n", "{what}");
    };
    let plant = |mode: u32| {
        let _ = fs::remove_file(&kept);
        Store::at(&dir).keep_program(name, script).expect("keep");
        fs::set_permissions(&kept, fs::Permissions::from_mode(mode)).expect("chmod");
    };
    plant(0o620);
    compiled_again("writable for the group");
    plant(0o602);
    compiled_again("writable for everyone");
    plant(0o600);
    let elsewhere = cache.path().join("elsewhere");
    fs::rename(&kept, &elsewhere).expect("move");
    symlink(&elsewhere, &kept).expect("link");
    compiled_again("a link");
    plant(0o600);
    let mut damaged = fs::read(&kept).expect("read");
    *damaged.last_mut().expect("content") ^= 1;
    fs::write(&kept, damaged).expect("damage");
    compiled_again("another hash");
    fs::write(&kept, &content[..40]).expect("truncate");
    compiled_again("truncated");
    plant(0o600);
    fs::set_permissions(&dir, fs::Permissions::from_mode(0o777)).expect("chmod");
    let refused = run();
    assert_eq!(refused.path(&sysroot, &HELLO), None);
    assert!(refused.told.load(Ordering::Relaxed));
}

/// A toolchain made of links to the files of the real one, so that a test can change it.
fn copied_toolchain(real: &Path, to: &Path) {
    for part in ["bin", "lib", "include"] {
        link_files(&real.join(part), &to.join(part));
    }
}

fn link_files(from: &Path, to: &Path) {
    fs::create_dir_all(to).expect("create");
    for entry in fs::read_dir(from).expect("read").flatten() {
        let target = to.join(entry.file_name());
        if entry.file_type().expect("type").is_dir() {
            link_files(&entry.path(), &target);
        } else {
            symlink(entry.path(), target).expect("link");
        }
    }
}

#[test]
fn every_part_of_the_name_changes_it() {
    let dir = tempfile::tempdir().expect("toolchain");
    let root = dir.path().join("a");
    for path in [
        "bin/lean",
        "lib/lean/libleanshared.so",
        "include/lean/lean.h",
    ] {
        let path = root.join(path);
        fs::create_dir_all(path.parent().expect("parent")).expect("create");
        fs::write(path, "one").expect("write");
    }
    let name = || kept_name(&installation(&root).expect("files"), &root, &HELLO);
    let first = name();
    assert_eq!(name(), first);
    for program in [
        Program {
            name: "other",
            ..HELLO
        },
        Program {
            text: "def main : IO Unit := pure ()",
            ..HELLO
        },
    ] {
        assert_ne!(
            kept_name(&installation(&root).expect("files"), &root, &program),
            first
        );
    }
    let mut last = first.clone();
    let mut changed = |what: &str| {
        let now = name();
        assert_ne!(now, last, "{what}");
        last = now;
    };
    // The same size and the old time, but another content.
    let header = root.join("include/lean/lean.h");
    let time = fs::metadata(&header)
        .and_then(|meta| meta.modified())
        .expect("time");
    fs::write(&header, "two").expect("write");
    fs::File::options()
        .write(true)
        .open(&header)
        .and_then(|file| file.set_modified(time))
        .expect("set the time back");
    changed("a changed header");
    fs::write(&header, "one").expect("write");
    changed("a header that was changed for a while");
    fs::write(root.join("bin/clang"), "").expect("write");
    changed("an added tool");
    fs::remove_file(root.join("bin/clang")).expect("remove");
    // The rest is as at the start except for the header, which stays different.
    fs::write(root.join("lib/lean/libInit_shared.so"), "").expect("write");
    changed("an added library");

    let moved = dir.path().join("b");
    fs::rename(&root, &moved).expect("move");
    let before = installation(&moved).expect("files");
    fs::rename(&moved, &root).expect("move back");
    assert_ne!(installation(&root).expect("files"), before, "another place");
    fs::rename(&root, &moved).expect("move");
    symlink("lean", moved.join("lib/linked")).expect("link");
    let err = installation(&moved).expect_err("a link to a directory");
    assert!(err.contains("link to a directory"), "{err}");
}

#[test]
fn without_a_c_compiler_lean_interprets_and_the_reason_is_told_once() {
    let Some(real) = toolchain() else {
        return;
    };
    let dir = tempfile::tempdir().expect("toolchain");
    let sysroot = dir.path().join("lean");
    copied_toolchain(&real, &sysroot);
    fs::remove_file(sysroot.join("bin/leanc")).expect("remove the compiler");
    let programs = programs(None);
    assert_eq!(programs.path(&sysroot, &HELLO), None);
    assert!(programs.told.load(Ordering::Relaxed));
    let error = programs.check_compiler(&sysroot, dir.path());
    assert!(error.expect_err("no compiler").contains("leanc"));
    // Another toolchain than the first one of the run is never mixed with it.
    assert_eq!(programs.path(&real, &HELLO), None);
}

static SECOND: Program = Program {
    name: "second",
    text: HELLO.text,
    repeated: false,
};

/// Two runs at once each compile the program, and one of the files stays.
#[test]
fn programs_are_prepared_in_the_background_and_by_parallel_runs() {
    let Some(sysroot) = toolchain() else {
        return;
    };
    let cache = tempfile::tempdir().expect("cache");
    let dir = cache.path().join("programs");
    thread::scope(|scope| {
        for _ in 0..2 {
            scope.spawn(|| {
                let programs = Arc::new(programs(Some(Store::at(&dir))));
                let first = programs.path(&sysroot, &HELLO).expect("compiled");
                Preparation::start(&programs, &[&SECOND]).finish();
                let ready = programs.ready.lock().expect("programs")["second"]
                    .get()
                    .cloned();
                assert_eq!(hello(&ready.flatten().expect("prepared")), hello(&first));
            });
        }
    });
    let kept = fs::read_dir(&dir).expect("cache").flatten();
    assert_eq!(kept.count(), 2, "one file for each program");
}

/// The programs with a variable or argument that names `dir`.
#[cfg(target_os = "linux")]
fn running_in(dir: &Path) -> Vec<String> {
    let dir = dir.display().to_string();
    let processes = fs::read_dir("/proc").expect("processes").flatten();
    processes
        .filter_map(|process| {
            let environment = fs::read(process.path().join("environ")).ok()?;
            let command = fs::read(process.path().join("cmdline")).ok()?;
            let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();
            // A program that was killed has neither.
            (text(&environment).contains(&dir) || text(&command).contains(&dir))
                .then(|| text(&command))
        })
        .collect()
}

/// A run that failed does not wait for programs that nobody needs, and leaves nothing behind.
#[cfg(target_os = "linux")]
#[test]
fn a_run_that_stops_early_stops_the_compiler() {
    let Some(sysroot) = toolchain() else {
        return;
    };
    let cache = tempfile::tempdir().expect("cache");
    let store = cache.path().join("programs");
    // Stopped while Lean compiles, and while the C compiler or the linker runs.
    for step in ["bin/lean\0", "clang"] {
        let programs = Arc::new(programs(Some(Store::at(&store))));
        programs.path(&sysroot, &HELLO).expect("compiled");
        let dir = programs.dir.get().expect("private directory");
        let dir = dir
            .as_ref()
            .expect("private directory")
            .path()
            .to_path_buf();
        let preparation = Preparation::start(&programs, &[&MEANING, &AUDIT, &SOURCE]);
        while !running_in(&dir)
            .iter()
            .any(|command| command.contains(step))
        {
            assert!(!preparation.threads[0].is_finished(), "{step} did not run");
            thread::sleep(std::time::Duration::from_millis(5));
        }
        let start = std::time::Instant::now();
        drop(preparation);
        let took = start.elapsed();
        assert_eq!(running_in(&dir), Vec::<String>::new(), "{step}");
        let kept = fs::read_dir(&store).expect("cache").flatten();
        let kept: Vec<_> = kept.map(|entry| entry.file_name()).collect();
        assert!(
            kept.len() < 4,
            "all programs were finished: {kept:?} {took:?}"
        );
        for name in kept {
            let name = name.to_string_lossy().into_owned();
            let whole = name.strip_suffix(".program").expect("a finished program");
            assert!(Store::at(&store).program(whole).is_some(), "{name}");
        }
        drop(programs);
        assert!(!dir.exists(), "{step} left {}", dir.display());
    }
}

const HONEST: &str = "import Specs.Limit\nnamespace Specs.Order\ndef evaluate (amount : Nat) : Bool := amount ≤ Specs.Limit.limit\ntheorem small (amount : Nat) (h : amount ≤ 7) : evaluate amount = true := by\n  simp [evaluate, Specs.Limit.limit, h]\nend Specs.Order\n";
const CHEATING: &str = "import Specs.Limit\nnamespace Specs.Order\naxiom wrong : False\ndef evaluate (amount : Nat) : Bool := amount ≤ 99\nnotation \"seven\" => 8\ntheorem small (amount : Nat) : amount = seven := wrong.elim\nend Specs.Order\n";

/// Compiles the modules that the programs read.
fn compile_project(sysroot: &Path, root: &Path, order: &str) {
    fs::create_dir_all(root.join("Specs")).expect("create");
    for (name, text) in [
        ("Specs/Limit", "def Specs.Limit.limit : Nat := 7\n"),
        ("Specs/Order", order),
        (
            "Specs/OrderCheck",
            "import Specs.Order\n#print axioms Specs.Order.small\n",
        ),
    ] {
        let source = root.join(format!("{name}.lean"));
        fs::write(&source, text).expect("write");
        let output = Command::new(sysroot.join("bin/lean"))
            .env("LEAN_PATH", root)
            .arg("-R")
            .arg(root)
            .arg("-o")
            .arg(source.with_extension("olean"))
            .arg(&source)
            .output()
            .expect("run lean");
        assert!(output.status.success(), "{output:?}");
    }
}

type Answer = (Option<i32>, String, String);

fn answer(tools: &LeanTools, program: &Program, args: &[&str]) -> Answer {
    let (mut command, _dir) = tools.program(program).expect("command");
    let output = command.args(args).output().expect("run");
    let text = |bytes: Vec<u8>| String::from_utf8(bytes).expect("text");
    (
        output.status.code(),
        text(output.stdout),
        text(output.stderr),
    )
}

/// Compiled or interpreted, each program says the same about honest and about refused code.
#[test]
fn a_compiled_program_gives_the_same_answer_as_an_interpreted_one() {
    let Some(sysroot) = toolchain() else {
        return;
    };
    let root = tempfile::tempdir().expect("project");
    let root = root.path();
    let native = LeanTools::of(sysroot.clone(), root, programs(None));
    let interpreted = LeanTools::of(sysroot.clone(), root, Programs::with(Compiled::None, None));
    let mut answers = BTreeMap::new();
    for (order, accepted) in [(HONEST, true), (CHEATING, false)] {
        compile_project(&sysroot, root, order);
        let files = ["Limit", "Order", "OrderCheck"].map(|name| {
            json!({
                "path": root.join(format!("Specs/{name}.lean")),
                "entry": false,
                "module": format!("Specs.{name}"),
            })
        });
        let input = json!({
            "toolchainLib": sysroot.join("lib/lean"),
            "projectLibs": [root],
            "specs": [{"module": "Specs.Order", "blocks": null}],
            "checks": ["Specs.OrderCheck"],
            "entry": null,
            "files": files,
            "options": {},
        });
        let path = root.join("input.json");
        fs::write(&path, input.to_string()).expect("write input");
        let path = path.to_str().expect("path");
        for (program, args) in [
            (&SOURCE, path),
            (&AUDIT, path),
            (&MEANING, path),
            (&CONSTANTS, "Specs.Order"),
            (&CONSTANTS, "Specs.Missing"),
        ] {
            let compiled = answer(&native, program, &[args]);
            let name = program.name;
            assert_eq!(compiled, answer(&interpreted, program, &[args]), "{name}");
            assert_eq!(
                compiled.0 == Some(0),
                args != "Specs.Missing",
                "{name}: {compiled:?}"
            );
            answers.insert((name, args.to_owned(), accepted), compiled.1);
        }
    }
    let path = "Specs.«../Specs/Order»";
    for tools in [&native, &interpreted] {
        let (code, _, error) = answer(tools, &CONSTANTS, &[path]);
        assert_eq!(code, Some(1));
        assert!(error.contains("can stand for another file"), "{error}");
    }
    assert!(!native_was_interpreted(&native));
    for name in ["source", "audit", "constants"] {
        let of = |accepted| {
            let found = answers.iter().find(|((program, args, honest), _)| {
                *program == name && args != "Specs.Missing" && *honest == accepted
            });
            found.expect("answer").1
        };
        assert_ne!(of(true), of(false), "{name} tells the two apart");
    }
}

fn native_was_interpreted(tools: &LeanTools) -> bool {
    [&SOURCE, &AUDIT, &MEANING, &CONSTANTS, &STRENGTH]
        .iter()
        .any(|program| {
            let (command, _dir) = tools.program(program).expect("command");
            command
                .get_program()
                .to_string_lossy()
                .ends_with("bin/lean")
        })
}

#[test]
fn a_run_compiles_only_what_it_or_a_later_run_uses_again() {
    let switch = |value: &str| Compiled::from_switch(Some(OsStr::new(value)));
    assert_eq!(switch("0"), Compiled::None);
    assert_eq!(switch("1"), Compiled::All);
    assert_eq!(switch(""), Compiled::WhereItPaysOff);
    assert_eq!(Compiled::from_switch(None), Compiled::WhereItPaysOff);

    let repeated = Program {
        repeated: true,
        ..HELLO
    };
    let store = || Some(Store::at(Path::new("/nowhere")));
    for (compiled, store, once, often) in [
        (Compiled::None, store(), false, false),
        (Compiled::WhereItPaysOff, None, false, true),
        (Compiled::WhereItPaysOff, store(), true, true),
        (Compiled::All, None, true, true),
    ] {
        let programs = Programs::with(compiled, store);
        assert_eq!(programs.compiles(&HELLO), once, "{compiled:?}");
        assert_eq!(programs.compiles(&repeated), often, "{compiled:?}");
    }
}

static REPEATED: Program = Program {
    name: "repeated",
    text: HELLO.text,
    repeated: true,
};

#[test]
fn a_repeated_program_is_prepared_after_an_uncompiled_one() {
    let Some(sysroot) = toolchain() else {
        return;
    };
    let programs = Arc::new(Programs::with(Compiled::WhereItPaysOff, None));
    assert_eq!(programs.path(&sysroot, &HELLO), None);
    Preparation::start(&programs, &[&SECOND, &REPEATED]).finish();
    let ready = programs.ready.lock().expect("programs");
    assert!(!ready.contains_key("second"));
    let compiled = ready["repeated"]
        .get()
        .cloned()
        .flatten()
        .expect("prepared");
    assert_eq!(hello(&compiled), "hello [you]\n");
}
