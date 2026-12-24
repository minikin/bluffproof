//! Checks what Lake built before against Lake's own record of it, so that Lake builds a file again
//! that something else wrote.
//!
//! Lake writes a `.trace` beside each output with the hash of its content, but compares only the
//! hashes of the inputs. Somebody who also changes the trace is not noticed here. Only a build in a
//! new directory, `verify --fresh`, rules that out.

use std::ffi::OsStr;
use std::io::{ErrorKind, Read};
use std::path::{Path, PathBuf};

use serde_json::Value;

use super::lake_outputs::files_under;
use super::target_modules;
use crate::lake_policy::LakePackage;
use crate::project_fs::{ProjectRoot, open_regular};

/// The oracle answers for the model in every comparison, and Lake would link it again only when an
/// input changed. So it is always linked again. Returns how many other files were discarded.
pub(super) fn discard_unrecorded(
    formal_dir: &Path,
    packages: &[LakePackage],
    oracle: Option<&Path>,
) -> Result<usize, String> {
    if let Some(oracle) = oracle {
        let project = ProjectRoot::new(formal_dir);
        for path in [
            oracle.to_path_buf(),
            beside(oracle, ".trace"),
            beside(oracle, ".hash"),
        ] {
            remove(&project, &path)?;
        }
    }
    let mut discarded = 0;
    for package in packages {
        discarded += discard_modules(package)? + discard_objects(package)?;
        discard_orphans(package)?;
    }
    Ok(discarded)
}

/// Fails when Lake would write a module of `packages` through a link, so to a place that is not the
/// one its path names.
pub(super) fn refuse_links(packages: &[LakePackage]) -> Result<(), String> {
    for package in packages {
        let project = ProjectRoot::new(&package.dir);
        for dir in [&package.lib_dir, &package.ir_dir] {
            (project.existing_parent(&dir.join("module")))
                .map_err(|err| format!("cannot build in {}: {err}", dir.display()))?;
            if let Some(link) =
                (files_under(dir, |_| true)?.iter()).find(|path| path.is_symlink() && path.is_dir())
            {
                return Err(format!(
                    "cannot build in {}: it is a symbolic link. Replace it with a real directory.",
                    link.display()
                ));
            }
        }
    }
    Ok(())
}

/// Discards the modules that Lake would not build again, because their source is gone or no target
/// holds them any more. Lean still finds them, so a proof could use what an older source said.
fn discard_orphans(package: &LakePackage) -> Result<(), String> {
    let targets = target_modules(&package.dir, &package.config)?;
    let has_source = |module: &[String]| {
        targets.iter().any(|(dir, modules)| {
            let mut source = dir.join(module.iter().collect::<PathBuf>());
            source.as_mut_os_string().push(".lean");
            modules.holds(module) && source.is_file()
        })
    };
    for path in files_under(&package.lib_dir, |_| true)? {
        if path.extension() != Some(OsStr::new("olean")) {
            continue;
        }
        let base = path.with_extension("");
        let module = base.strip_prefix(&package.lib_dir).unwrap_or(&base);
        let module: Option<Vec<String>> = module
            .iter()
            .map(|part| part.to_str().map(str::to_owned))
            .collect();
        if !module.is_some_and(|module| has_source(&module)) {
            discard(package, &[beside(&base, ".trace"), path])?;
        }
    }
    Ok(())
}

fn discard_modules(package: &LakePackage) -> Result<usize, String> {
    let mut discarded = 0;
    for path in files_under(&package.lib_dir, |_| true)? {
        let is = |wanted: &str| path.extension().is_some_and(|found| found == wanted);
        if is("trace") {
            discarded += check_module(package, &path)?;
        } else if (is("olean") || is("ilean")) && !path.with_extension("trace").is_file() {
            discarded += discard(package, &[path])?;
        }
    }
    Ok(discarded)
}

fn discard_objects(package: &LakePackage) -> Result<usize, String> {
    let mut discarded = 0;
    for path in files_under(&package.ir_dir, |_| true)? {
        let name = path.to_string_lossy();
        let object = [".o", ".o.export", ".o.noexport"]
            .iter()
            .any(|end| name.ends_with(end));
        if object && !matches_trace(&path)? {
            discarded += discard(package, &[beside(&path, ".trace"), path.clone()])?;
        }
    }
    Ok(discarded)
}

/// Fails unless the oracle is the file that Lake says it linked.
pub(super) fn check_linked(oracle: &Path) -> Result<(), String> {
    if !oracle.is_file() || matches_trace(oracle)? {
        return Ok(());
    }
    Err(format!(
        "{} is not the program that Lake linked. Something else wrote it during the build.",
        oracle.display()
    ))
}

/// Discards the outputs of a module when one differs from the trace.
fn check_module(package: &LakePackage, trace: &Path) -> Result<usize, String> {
    let base = trace.with_extension("");
    let c_code = trace
        .strip_prefix(&package.lib_dir)
        .map(|relative| package.ir_dir.join(relative).with_extension("c"))
        .unwrap_or_default();
    let place = |extension: &str| {
        if extension == "c" {
            c_code.clone()
        } else {
            beside(&base, &format!(".{extension}"))
        }
    };
    let Some(record) = read(trace)?.and_then(|text| serde_json::from_slice::<Value>(&text).ok())
    else {
        // Without a module beside it, the file may be data of the project, and Lake builds anyway.
        if !place("olean").is_file() && !place("ilean").is_file() {
            return Ok(0);
        }
        return discard(
            package,
            &[place("olean"), place("ilean"), c_code, trace.to_path_buf()],
        );
    };
    let mut recorded = Vec::new();
    outputs(&record["outputs"], &mut recorded);
    let mut complete = true;
    let mut changed = false;
    for (hash, extension) in &recorded {
        let path = place(extension);
        match read(&path)? {
            Some(content) => {
                changed |= lake_hash(&content) != *hash || !matches_sidecar(&path, hash)?;
            }
            // Lake removes the outputs of a module that fails to build, and leaves the trace.
            None => complete = false,
        }
    }
    if complete && !changed {
        return Ok(0);
    }
    let mut paths: Vec<_> = recorded.iter().map(|(_, kind)| place(kind)).collect();
    paths.push(trace.to_path_buf());
    discard(package, &paths)?;
    Ok(usize::from(changed))
}

/// Whether the one output that the trace beside `path` names is the content of `path`.
fn matches_trace(path: &Path) -> Result<bool, String> {
    let Some(text) = read(&beside(path, ".trace"))? else {
        return Ok(false);
    };
    let Ok(record) = serde_json::from_slice::<Value>(&text) else {
        return Ok(false);
    };
    let Some(output) = record["outputs"].as_str() else {
        // An older Lake records no output, so there is nothing to compare with.
        return Ok(true);
    };
    let hash = output.split('.').next().unwrap_or_default();
    let content = read(path)?.unwrap_or_default();
    Ok(lake_hash(&content) == hash && matches_sidecar(path, hash)?)
}

/// Lake reads the `.hash` file in place of the content.
fn matches_sidecar(path: &Path, hash: &str) -> Result<bool, String> {
    let sidecar = read(&beside(path, ".hash"))?;
    Ok(sidecar.is_none_or(|text| String::from_utf8_lossy(&text).trim() == hash))
}

/// Every `<hash>.<extension>` in the outputs of a trace.
fn outputs(value: &Value, found: &mut Vec<(String, String)>) {
    match value {
        Value::String(text) => {
            if let Some((hash, extension)) = text.split_once('.') {
                found.push((hash.to_owned(), extension.to_owned()));
            }
        }
        Value::Array(values) => values.iter().for_each(|value| outputs(value, found)),
        Value::Object(values) => values.values().for_each(|value| outputs(value, found)),
        _ => {}
    }
}

fn beside(path: &Path, suffix: &str) -> PathBuf {
    let mut path = path.to_path_buf();
    path.as_mut_os_string().push(suffix);
    path
}

fn read(path: &Path) -> Result<Option<Vec<u8>>, String> {
    let content = open_regular(path).and_then(|mut file| {
        let mut content = Vec::new();
        file.read_to_end(&mut content).map(|_| content)
    });
    match content {
        Ok(content) => Ok(Some(content)),
        Err(err) if err.kind() == ErrorKind::NotFound => Ok(None),
        Err(err) => Err(format!("cannot read {}: {err}", path.display())),
    }
}

/// Removes nothing through a symbolic link, so nothing outside the package.
fn remove(package: &ProjectRoot, path: &Path) -> Result<bool, String> {
    match package.remove_file(path) {
        Ok(()) => Ok(true),
        Err(err) if err.kind() == ErrorKind::NotFound => Ok(false),
        Err(err) => Err(format!("cannot remove {}: {err}", path.display())),
    }
}

/// Removes the files and their `.hash` files, and returns 1 when there was one.
fn discard(package: &LakePackage, paths: &[PathBuf]) -> Result<usize, String> {
    let package = ProjectRoot::new(&package.dir);
    let mut any = false;
    for path in paths {
        any |= remove(&package, path)?;
        remove(&package, &beside(path, ".hash"))?;
    }
    Ok(usize::from(any))
}

/// `Lake.computeBinFileHash`: `mixHash 1723` of Lean's 64-bit `MurmurHash2` of the bytes.
fn lake_hash(content: &[u8]) -> String {
    const MULTIPLIER: u64 = 0xc6a4_a793_5bd1_e995;
    let mix = |word: u64| {
        let word = word.wrapping_mul(MULTIPLIER);
        word ^ (word >> 47)
    };
    let mut hash = 0xb ^ (content.len() as u64).wrapping_mul(MULTIPLIER);
    let (words, rest) = content.as_chunks::<8>();
    for word in words {
        hash ^= mix(u64::from_le_bytes(*word)).wrapping_mul(MULTIPLIER);
        hash = hash.wrapping_mul(MULTIPLIER);
    }
    if !rest.is_empty() {
        let mut word = [0; 8];
        word[..rest.len()].copy_from_slice(rest);
        hash = (hash ^ u64::from_le_bytes(word)).wrapping_mul(MULTIPLIER);
    }
    hash = mix(hash ^ (hash >> 47));
    let mixed = (0x6bb ^ mix(hash) ^ MULTIPLIER).wrapping_mul(MULTIPLIER);
    format!("{mixed:016x}")
}

#[cfg(test)]
mod tests {
    use std::fs;

    use super::*;

    #[test]
    fn hashes_are_those_of_lake() {
        // `Lake.Hash.ofByteArray` in Lean 4.36.
        for (content, hash) in [
            ("", "21c42906adea99f5"),
            ("a", "6ccb214a796350f7"),
            ("12345678", "d1e6cd4806191919"),
            ("The quick brown fox", "80b2e93714fdb024"),
        ] {
            assert_eq!(lake_hash(content.as_bytes()), hash, "{content:?}");
        }
    }

    fn write(path: &Path, text: &str) {
        fs::create_dir_all(path.parent().expect("parent")).expect("create parent");
        fs::write(path, text).expect("write fixture");
    }

    #[test]
    fn a_file_that_differs_from_its_trace_is_built_again() {
        let root = tempfile::tempdir().expect("project");
        let package = LakePackage {
            dir: root.path().to_path_buf(),
            lib_dir: root.path().join("lib"),
            ir_dir: root.path().join("ir"),
            config: toml::toml! {
                [[lean_lib]]
                name = "A"
            },
        };
        write(&root.path().join("A/B.lean"), "");
        let packages = [package];
        let oracle = root.path().join("bin/oracle");
        let build = || {
            let (olean, c) = (lake_hash(b"olean"), lake_hash(b"code"));
            write(&root.path().join("lib/A/B.olean"), "olean");
            write(&root.path().join("lib/A/B.olean.hash"), &olean);
            write(&root.path().join("ir/A/B.c"), "code");
            write(
                &root.path().join("lib/A/B.trace"),
                &format!(r#"{{"outputs":{{"o":["{olean}.olean"],"m":false,"c":"{c}.c"}}}}"#),
            );
            write(&root.path().join("ir/A/B.c.o.export"), "object");
            write(
                &root.path().join("ir/A/B.c.o.export.trace"),
                &format!(r#"{{"outputs":"{}.o"}}"#, lake_hash(b"object")),
            );
            write(&oracle, "oracle");
        };
        let exists = |path: &str| root.path().join(path).exists();

        build();
        let discarded =
            discard_unrecorded(root.path(), &packages, Some(&oracle)).expect("readable output");
        assert_eq!(discarded, 0);
        assert!(!oracle.exists() && exists("lib/A/B.olean") && exists("ir/A/B.c.o.export"));

        for (path, text, removed) in [
            ("lib/A/B.olean", "other", "lib/A/B.trace"),
            ("lib/A/B.olean.hash", "0123456789abcdef", "lib/A/B.trace"),
            ("ir/A/B.c", "other", "lib/A/B.trace"),
            ("lib/A/B.trace", "{", "lib/A/B.olean"),
            ("ir/A/B.c.o.export", "other", "ir/A/B.c.o.export.trace"),
            ("ir/A/C.c.o.export", "extra", "ir/A/C.c.o.export"),
            ("lib/A/C.olean", "extra", "lib/A/C.olean"),
        ] {
            build();
            write(&root.path().join(path), text);
            let discarded =
                discard_unrecorded(root.path(), &packages, None).expect("readable output");
            assert_eq!(discarded, 1, "{path}");
            assert!(!exists(removed) && !exists(path), "{path}");
        }
    }

    /// Lake reads sources through a link, so the module stays.
    #[cfg(unix)]
    #[test]
    fn only_a_module_without_a_source_in_a_target_is_an_orphan() {
        let root = tempfile::tempdir().expect("project");
        let sources = tempfile::tempdir().expect("another directory");
        write(&sources.path().join("B.lean"), "");
        std::os::unix::fs::symlink(sources.path(), root.path().join("A")).expect("link");
        write(&root.path().join("Tool.lean"), "");
        write(&root.path().join("Tool/Part.lean"), "");
        let package = LakePackage {
            dir: root.path().to_path_buf(),
            lib_dir: root.path().join("lib"),
            ir_dir: root.path().join("ir"),
            config: toml::toml! {
                [[lean_lib]]
                name = "A"
                [[lean_exe]]
                name = "tool"
                root = "Tool"
            },
        };
        for (module, stays) in [
            ("A/B", true),
            ("A/Gone", false),
            ("Tool", true),
            ("Tool/Part", false),
        ] {
            let olean = root.path().join(format!("lib/{module}.olean"));
            write(&olean, "");
            discard_orphans(&package).expect("readable output");
            assert_eq!(olean.exists(), stays, "{module}");
        }
    }

    #[cfg(unix)]
    #[test]
    fn a_link_anywhere_in_the_output_is_refused() {
        for place in ["build", "build/ir", "build/lib/Specs"] {
            let root = tempfile::tempdir().expect("project");
            let elsewhere = tempfile::tempdir().expect("another directory");
            let packages = [LakePackage {
                dir: root.path().to_path_buf(),
                lib_dir: root.path().join("build/lib"),
                ir_dir: root.path().join("build/ir"),
                config: toml::Table::new(),
            }];
            assert_eq!(refuse_links(&packages), Ok(()));
            let link = root.path().join(place);
            fs::create_dir_all(link.parent().expect("parent")).expect("directories");
            std::os::unix::fs::symlink(elsewhere.path(), &link).expect("link");
            let error = refuse_links(&packages).expect_err(place);
            assert!(error.contains("symbolic link"), "{error}");
        }
    }

    #[cfg(unix)]
    #[test]
    fn nothing_is_removed_through_a_link() {
        let root = tempfile::tempdir().expect("project");
        let elsewhere = tempfile::tempdir().expect("another directory");
        for name in ["oracle", "A.olean"] {
            write(&elsewhere.path().join(name), "kept");
        }
        let linked = root.path().join("linked");
        std::os::unix::fs::symlink(elsewhere.path(), &linked).expect("link");
        let package = LakePackage {
            dir: root.path().to_path_buf(),
            lib_dir: linked.clone(),
            ir_dir: root.path().join("ir"),
            config: toml::Table::new(),
        };
        let oracle = linked.join("oracle");
        let error = discard_unrecorded(root.path(), &[], Some(&oracle)).expect_err("a link");
        assert!(error.contains("cannot remove"), "{error}");
        assert!(discard_unrecorded(root.path(), &[package], None).is_err());
        assert!(oracle.exists() && elsewhere.path().join("A.olean").exists());
    }

    #[test]
    fn the_oracle_must_be_the_linked_file() {
        let root = tempfile::tempdir().expect("project");
        let oracle = root.path().join("oracle");
        write(&oracle, "linked");
        let trace = format!(r#"{{"outputs":"{}"}}"#, lake_hash(b"linked"));
        write(&root.path().join("oracle.trace"), &trace);
        assert_eq!(check_linked(&oracle), Ok(()));
        write(&oracle, "replaced");
        assert!(check_linked(&oracle).is_err());
    }
}
