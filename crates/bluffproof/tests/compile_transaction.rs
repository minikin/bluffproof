//! Regression tests for the `bluffproof compile` write transaction (issues #17 and #20): each case keeps
//! the file and its metadata, or exits nonzero before the first write.

use std::fs;
use std::path::Path;
use std::process::{Command, Output};

fn cli(root: &Path) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_bluffproof"));
    command
        .current_dir(root)
        .env_remove("BLUFFPROOF_ORACLE_BIN")
        .env_remove("LEAN_ORACLE_BIN");
    command
}

fn run(root: &Path, args: &[&str]) -> Output {
    cli(root).args(args).output().expect("run Bluffproof")
}

fn succeeded(output: &Output) {
    assert!(
        output.status.success(),
        "status: {}, stdout: {}, stderr: {}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

fn error(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

fn text(root: &Path, path: &str) -> String {
    fs::read_to_string(root.join(path)).expect("read test project file")
}

fn init(root: &Path, lang: &str) {
    succeeded(&run(
        root,
        &["init", "01-example", "--bdd", "--lang", lang, "--no-agents"],
    ));
}

fn renumber(root: &Path) {
    fs::write(
        root.join("specs/02-example.feature.md"),
        text(root, "specs/01-example.feature.md").replace("@slug(01-example)", "@slug(02-example)"),
    )
    .expect("02 feature");
    fs::remove_file(root.join("specs/01-example.feature.md")).expect("rm 01");
}

#[test]
fn a_utf16_typescript_harness_is_refused_before_renumbering() {
    let dir = tempfile::tempdir().expect("utf16 dir");
    let root = dir.path();
    init(root, "ts");
    let old = root.join("tests/01_example.oracle.test.ts");
    let mut wide = vec![0xFF, 0xFE];
    wide.extend(
        text(root, "tests/01_example.oracle.test.ts")
            .encode_utf16()
            .flat_map(u16::to_le_bytes),
    );
    fs::write(&old, &wide).expect("utf16 harness");
    renumber(root);

    let refused = run(root, &["compile", "--no-agents"]);
    assert_eq!(refused.status.code(), Some(10), "{refused:?}");
    assert!(error(&refused).contains("UTF-16LE"), "{}", error(&refused));
    assert_eq!(fs::read(&old).expect("old harness"), wide);
    assert!(!root.join("tests/02_example.oracle.test.ts").exists());
}

#[test]
fn a_utf16_hand_written_typescript_test_does_not_block_compile() {
    let dir = tempfile::tempdir().expect("hand-written dir");
    let root = dir.path();
    init(root, "ts");
    let hand = root.join("tests/hand_written.oracle.test.ts");
    let mut wide = vec![0xFF, 0xFE];
    wide.extend(
        "import { test } from \"vitest\";\ntest(\"x\", () => {});\n"
            .encode_utf16()
            .flat_map(u16::to_le_bytes),
    );
    fs::write(&hand, &wide).expect("utf16 test");
    renumber(root);

    succeeded(&run(root, &["compile", "--no-agents"]));
    assert_eq!(fs::read(&hand).expect("hand-written test"), wide);
    assert!(root.join("tests/02_example.oracle.test.ts").exists());
    assert!(!root.join("tests/01_example.oracle.test.ts").exists());
}

#[cfg(unix)]
#[test]
fn a_retired_harness_above_the_file_size_limit_fails_before_the_first_write() {
    let dir = tempfile::tempdir().expect("fsize dir");
    let root = dir.path();
    init(root, "rust");
    let old = root.join("tests/01_example_oracle.rs");
    // The padding sits in the generated region, so the renumbered harness is small and only the
    // retired source is larger than the limit. `ulimit -f 128` is 64 KiB or 128 KiB depending
    // on the shell's block size, both between the two sizes.
    let end_marker = "// END GENERATED PARITY HARNESS";
    let padded = text(root, "tests/01_example_oracle.rs").replacen(
        end_marker,
        &format!("// {}\n{end_marker}", "x".repeat(200_000)),
        1,
    );
    fs::write(&old, &padded).expect("pad harness");
    renumber(root);

    let limited = Command::new("/bin/sh")
        .current_dir(root)
        .args([
            "-c",
            "trap '' XFSZ; ulimit -f 128 && exec \"$1\" compile --no-agents",
            "_",
            env!("CARGO_BIN_EXE_bluffproof"),
        ])
        // The limit would cut off the profile of a coverage build.
        .env("LLVM_PROFILE_FILE", "/dev/null")
        .output()
        .expect("run limited compile");
    assert_eq!(limited.status.code(), Some(1), "{limited:?}");
    assert!(
        error(&limited).contains("file size limit"),
        "{}",
        error(&limited)
    );
    assert_eq!(text(root, "tests/01_example_oracle.rs"), padded);
    assert!(!root.join("tests/02_example_oracle.rs").exists());
}

#[cfg(target_os = "macos")]
mod macos_xattrs {
    use super::{init, renumber, run, succeeded, text};
    use std::fs;
    use std::path::Path;
    use std::process::Command;

    const NAME: &str = "user.bluffproof.owner";

    fn xattr(args: &[&str], path: &Path) -> std::process::Output {
        Command::new("/usr/bin/xattr")
            .args(args)
            .arg(path)
            .output()
            .expect("run xattr")
    }

    fn tag(path: &Path) {
        let out = xattr(&["-w", NAME, "parity"], path);
        assert!(out.status.success(), "{out:?}");
    }

    fn read_tag(path: &Path) -> String {
        let out = xattr(&["-p", NAME], path);
        assert!(out.status.success(), "{out:?}");
        String::from_utf8_lossy(&out.stdout).trim().to_owned()
    }

    #[test]
    fn regenerating_a_harness_keeps_its_extended_attributes() {
        let dir = tempfile::tempdir().expect("xattr dir");
        let root = dir.path();
        init(root, "rust");
        let harness = root.join("tests/01_example_oracle.rs");
        tag(&harness);
        fs::write(
            root.join("specs/01-example.feature.md"),
            text(root, "specs/01-example.feature.md").replace(" is 3", " is 7"),
        )
        .expect("edit feature");
        let before = fs::read(&harness).expect("before");
        succeeded(&run(root, &["compile", "--no-agents"]));
        assert_ne!(fs::read(&harness).expect("after"), before);
        assert_eq!(read_tag(&harness), "parity");
    }

    #[test]
    fn renumbering_a_harness_keeps_its_extended_attributes() {
        let dir = tempfile::tempdir().expect("xattr renumber dir");
        let root = dir.path();
        init(root, "rust");
        tag(&root.join("tests/01_example_oracle.rs"));
        renumber(root);
        succeeded(&run(root, &["compile", "--no-agents"]));
        assert_eq!(read_tag(&root.join("tests/02_example_oracle.rs")), "parity");
    }
}

#[cfg(target_os = "linux")]
mod linux_xattrs {
    use super::{error, init, renumber, run, succeeded, text};
    use rustix::fs::XattrFlags;
    use std::fs;
    use std::path::Path;

    const NAME: &str = "user.bluffproof.owner";

    fn tag(path: &Path) -> bool {
        match rustix::fs::setxattr(path, NAME, b"parity", XattrFlags::empty()) {
            Ok(()) => true,
            Err(err) => {
                eprintln!("skipping xattr regression: setting {NAME} failed: {err}");
                false
            }
        }
    }

    fn read_tag(path: &Path) -> Vec<u8> {
        let mut value = [0; 64];
        let len = rustix::fs::getxattr(path, NAME, &mut value[..]).expect("read xattr");
        value[..len].to_vec()
    }

    #[test]
    fn regenerating_a_harness_keeps_its_extended_attributes() {
        let dir = tempfile::tempdir().expect("xattr dir");
        let root = dir.path();
        init(root, "rust");
        let harness = root.join("tests/01_example_oracle.rs");
        if !tag(&harness) {
            return;
        }
        fs::write(
            root.join("specs/01-example.feature.md"),
            text(root, "specs/01-example.feature.md").replace(" is 3", " is 7"),
        )
        .expect("edit feature");
        let before = fs::read(&harness).expect("before");
        succeeded(&run(root, &["compile", "--no-agents"]));
        assert_ne!(fs::read(&harness).expect("after"), before);
        assert_eq!(read_tag(&harness), b"parity");
    }

    #[test]
    fn renumbering_a_harness_keeps_its_extended_attributes() {
        let dir = tempfile::tempdir().expect("xattr renumber dir");
        let root = dir.path();
        init(root, "rust");
        if !tag(&root.join("tests/01_example_oracle.rs")) {
            return;
        }
        renumber(root);
        succeeded(&run(root, &["compile", "--no-agents"]));
        assert_eq!(
            read_tag(&root.join("tests/02_example_oracle.rs")),
            b"parity"
        );
    }

    #[test]
    fn regenerating_a_harness_with_a_posix_acl_is_refused() {
        let dir = tempfile::tempdir().expect("acl dir");
        let root = dir.path();
        init(root, "rust");
        let harness = root.join("tests/01_example_oracle.rs");
        let acl = std::process::Command::new("setfacl")
            .args(["-m", "u:nobody:r"])
            .arg(&harness)
            .status()
            .is_ok_and(|status| status.success());
        if !acl {
            eprintln!("skipping ACL regression: setfacl is unavailable or unsupported here");
            return;
        }
        fs::write(
            root.join("specs/01-example.feature.md"),
            text(root, "specs/01-example.feature.md").replace(" is 3", " is 7"),
        )
        .expect("edit feature");
        let before = fs::read(&harness).expect("before");
        let refused = run(root, &["compile", "--no-agents"]);
        assert_eq!(refused.status.code(), Some(1), "{refused:?}");
        assert!(
            error(&refused).contains("access control list"),
            "{}",
            error(&refused)
        );
        assert_eq!(fs::read(&harness).expect("after"), before);
    }
}
