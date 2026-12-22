//! What CI and `bluffproof toolchain` download and run must be pinned: actions by commit SHA,
//! elan by release and SHA-256.

#![cfg(unix)]

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const ELAN_INSTALL: &str = include_str!("../src/elan-install.sh");

fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn executable(path: &Path, source: &str) {
    fs::write(path, source).expect("write script");
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).expect("chmod script");
}

/// A `curl` that writes `$FAKE_DOWNLOAD` to the `-o` destination and never uses the network.
fn fake_curl(bin: &Path) {
    fs::create_dir_all(bin).expect("create bin");
    executable(
        &bin.join("curl"),
        "#!/bin/sh\nwhile [ $# -gt 0 ]; do [ \"$1\" = -o ] && out=$2; shift; done\ncp \"$FAKE_DOWNLOAD\" \"$out\"\n",
    );
}

fn path_with(bin: &Path) -> std::ffi::OsString {
    let existing = std::env::var_os("PATH").unwrap_or_default();
    std::env::join_paths(std::iter::once(bin.to_owned()).chain(std::env::split_paths(&existing)))
        .expect("PATH")
}

/// An archive holding an `elan-init` that records its arguments in `ran`.
fn fake_elan_archive(dir: &Path) -> PathBuf {
    executable(
        &dir.join("elan-init"),
        "#!/bin/sh\necho \"$@\" > \"$RAN\"\n",
    );
    let archive = dir.join("elan.tar.gz");
    let status = Command::new("tar")
        .args(["czf"])
        .arg(&archive)
        .arg("-C")
        .arg(dir)
        .arg("elan-init")
        .status()
        .expect("tar");
    assert!(status.success());
    archive
}

fn sha256(file: &Path) -> String {
    let output = Command::new("sh")
        .args(["-c", "sha256sum < \"$1\" || shasum -a 256 < \"$1\"", "sh"])
        .arg(file)
        .output()
        .expect("sha256");
    String::from_utf8_lossy(&output.stdout)[..64].to_owned()
}

fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

#[test]
fn toolchain_does_not_run_an_elan_download_with_the_wrong_checksum() {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    fs::create_dir_all(root.join("formal")).expect("formal");
    fs::write(
        root.join("formal/lean-toolchain"),
        "leanprover/lean4:v4.36.0\n",
    )
    .expect("pin");
    let ran = root.join("ran");
    // The download is a shell script, so running it unchecked, as a script or an archive
    // member, would leave a trace.
    let download = root.join("download");
    executable(&download, "#!/bin/sh\ntouch \"$RAN\"\n");
    fake_curl(&root.join("bin"));

    let output = Command::new(env!("CARGO_BIN_EXE_bluffproof"))
        .args(["toolchain", "--local"])
        .current_dir(root)
        .env("PATH", path_with(&root.join("bin")))
        .env("HOME", root.join("home"))
        .env("FAKE_DOWNLOAD", &download)
        .env("RAN", &ran)
        .env_remove("ELAN_HOME")
        .env_remove("BLUFFPROOF_ELAN_HOME")
        .output()
        .expect("bluffproof");

    assert!(!output.status.success(), "{}", stderr(&output));
    assert!(
        stderr(&output).contains("checksum mismatch"),
        "{}",
        stderr(&output)
    );
    assert!(!ran.exists(), "the unverified download ran");
}

#[test]
fn elan_install_script_runs_only_the_archive_that_matches() {
    let temp = tempfile::tempdir().expect("temp");
    let root = temp.path();
    let archive = fake_elan_archive(root);
    fake_curl(&root.join("bin"));
    let hash = sha256(&archive);
    let pinned: String = ELAN_INSTALL
        .lines()
        .map(|line| match line.split_once("expected=") {
            Some((indent, _)) if indent.trim().is_empty() => {
                format!("{indent}expected={hash} ;;\n")
            }
            _ => format!("{line}\n"),
        })
        .collect();
    assert_ne!(pinned, ELAN_INSTALL);
    let script = root.join("install.sh");
    fs::write(&script, pinned).expect("script");
    let ran = root.join("ran");

    let output = Command::new("sh")
        .arg(&script)
        .arg("leanprover/lean4:v4.36.0")
        .env("PATH", path_with(&root.join("bin")))
        .env("FAKE_DOWNLOAD", &archive)
        .env("RAN", &ran)
        .output()
        .expect("sh");

    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(
        fs::read_to_string(ran).expect("elan-init ran").trim(),
        "-y --no-modify-path --default-toolchain leanprover/lean4:v4.36.0"
    );
}

#[test]
fn elan_is_pinned_to_a_release_with_a_checksum_per_target() {
    assert!(ELAN_INSTALL.contains("\nELAN_VERSION=v"));
    let hashes: Vec<&str> = ELAN_INSTALL
        .lines()
        .filter_map(|line| line.trim().strip_prefix("expected="))
        .map(|rest| rest.trim_end_matches(" ;;"))
        .collect();
    assert_eq!(hashes.len(), 4);
    for hash in hashes {
        assert_eq!(hash.len(), 64, "{hash}");
        assert!(hash.bytes().all(|b| b.is_ascii_hexdigit()), "{hash}");
    }
    let action = fs::read_to_string(repository().join("action.yml")).expect("action.yml");
    assert!(action.contains("crates/bluffproof/src/elan-install.sh"));
    assert!(!action.contains("elan-init.sh"));
}

#[test]
fn every_third_party_action_is_pinned_to_a_commit() {
    let root = repository();
    let mut files = vec![root.join("action.yml")];
    for entry in fs::read_dir(root.join(".github/workflows")).expect("workflows") {
        files.push(entry.expect("workflow").path());
    }
    let mut unpinned = Vec::new();
    for file in files {
        let source = fs::read_to_string(&file).expect("read workflow");
        for line in source.lines() {
            let line = line.trim().trim_start_matches("- ");
            let Some(action) = line.strip_prefix("uses:").map(str::trim) else {
                continue;
            };
            if action.starts_with("./") {
                continue;
            }
            let pinned = action.split_once('@').is_some_and(|(_, rest)| {
                let (sha, comment) = rest.split_once(' ').unwrap_or((rest, ""));
                sha.len() == 40
                    && sha.bytes().all(|b| b.is_ascii_hexdigit())
                    && comment.trim().starts_with("# ")
            });
            if !pinned {
                unpinned.push(format!("{}: {action}", file.display()));
            }
        }
    }
    assert!(unpinned.is_empty(), "{unpinned:#?}");
}
