//! The one way Bluffproof reads its own records and writes into a project.
//!
//! A checked-out repository can hold a symbolic link where Bluffproof expects a directory, such
//! as `.claude` leading to the home directory. [`ProjectRoot`] opens every directory between the
//! root and a file one at a time without following a link, and works relative to the directory it
//! opened, so a link put there between a check and a write is refused too. Links above the root
//! are the user's own and are followed.

use std::ffi::OsStr;
use std::fmt::Display;
use std::fs::File;
use std::io::{self, ErrorKind, Read as _, Write as _};
use std::os::fd::OwnedFd;
use std::os::unix::fs::MetadataExt as _;
use std::path::{Component, Path, PathBuf};
use std::time::Duration;

use rustix::fs::{AtFlags, Dir, FileType, Mode, OFlags};
use rustix::io::Errno;

/// No file Bluffproof writes or edits comes near this size. A larger one is not read, so a
/// planted file cannot exhaust the memory of a hook.
const MAX_TEXT: u64 = 64 * 1024 * 1024;

const OPEN_DIR: OFlags = OFlags::RDONLY
    .union(OFlags::DIRECTORY)
    .union(OFlags::NOFOLLOW)
    .union(OFlags::CLOEXEC);
/// `NONBLOCK` keeps a named pipe from holding the open forever. Regular files ignore it.
const OPEN_FILE: OFlags = OFlags::NOFOLLOW
    .union(OFlags::NONBLOCK)
    .union(OFlags::CLOEXEC);

/// What stands at a path, without following a link there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Entry {
    Missing,
    File {
        dev: u64,
        ino: u64,
        mode: u32,
    },
    Dir,
    Link,
    /// A socket, pipe or device.
    Special,
}

#[derive(Clone, Debug)]
pub(crate) struct ProjectRoot {
    top: PathBuf,
}

impl ProjectRoot {
    pub(crate) fn new(top: &Path) -> Self {
        Self {
            top: top.to_path_buf(),
        }
    }

    /// The names from the root to `path`, which may be absolute or relative to the root.
    fn names<'p>(&self, path: &'p Path) -> io::Result<Vec<&'p OsStr>> {
        let relative = path.strip_prefix(&self.top).unwrap_or(path);
        let names: Option<Vec<_>> = relative
            .components()
            .map(|part| match part {
                Component::Normal(name) => Some(name),
                _ => None,
            })
            .collect();
        names.filter(|names| !names.is_empty()).ok_or_else(|| {
            io::Error::new(
                ErrorKind::InvalidInput,
                format!("{} is not inside {}", path.display(), self.top.display()),
            )
        })
    }

    /// Opens the directory `names` leads to.
    fn open_dir(&self, names: &[&OsStr]) -> io::Result<OwnedFd> {
        // The root itself is what the user named, so a link there is followed.
        let mut dir = rustix::fs::open(
            &self.top,
            OPEN_DIR.difference(OFlags::NOFOLLOW),
            Mode::empty(),
        )?;
        let mut shown = PathBuf::new();
        for name in names {
            shown.push(name);
            dir = match rustix::fs::openat(&dir, *name, OPEN_DIR, Mode::empty()) {
                Ok(next) => next,
                Err(Errno::LOOP | Errno::NOTDIR | Errno::MLINK) => {
                    return Err(not_a_directory(&shown, entry_at(&dir, name)?));
                }
                Err(err) => return Err(err.into()),
            };
        }
        Ok(dir)
    }

    /// The directory that holds `path`, and the last name of `path`.
    fn parent<'p>(&self, path: &'p Path) -> io::Result<(OwnedFd, &'p OsStr)> {
        let names = self.names(path)?;
        let (name, dirs) = names.split_last().expect("names are never empty");
        Ok((self.open_dir(dirs)?, name))
    }

    /// `Missing` also when a directory above `path` does not exist.
    pub(crate) fn entry(&self, path: &Path) -> io::Result<Entry> {
        match self.parent(path) {
            Ok((dir, name)) => entry_at(&dir, name),
            Err(err) if err.kind() == ErrorKind::NotFound => Ok(Entry::Missing),
            Err(err) => Err(err),
        }
    }

    /// The deepest directory above `path` that exists. A link or a file in the way is an error.
    pub(crate) fn existing_parent(&self, path: &Path) -> io::Result<PathBuf> {
        let names = self.names(path)?;
        let mut deepest = self.top.clone();
        for end in 1..names.len() {
            match self.open_dir(&names[..end]) {
                Ok(_) => deepest.push(names[end - 1]),
                Err(err) if err.kind() == ErrorKind::NotFound => break,
                Err(err) => return Err(err),
            }
        }
        Ok(deepest)
    }

    /// Creates the directories above `path` and returns the new ones, outermost first.
    pub(crate) fn create_parents(&self, path: &Path) -> io::Result<Vec<PathBuf>> {
        let names = self.names(path)?;
        let mut created = Vec::new();
        for end in 1..names.len() {
            let (name, above) = names[..end].split_last().expect("end is at least 1");
            let dir = self.open_dir(above)?;
            match rustix::fs::mkdirat(&dir, *name, Mode::from_raw_mode(0o777)) {
                Ok(()) => created.push(self.top.join(names[..end].iter().collect::<PathBuf>())),
                Err(Errno::EXIST) => {}
                Err(err) => return Err(err.into()),
            }
        }
        // The last one may be a link that was there before.
        self.open_dir(&names[..names.len() - 1])?;
        Ok(created)
    }

    fn open_file(&self, path: &Path, flags: OFlags, mode: Mode) -> io::Result<File> {
        let (dir, name) = self.parent(path)?;
        let file = match rustix::fs::openat(&dir, name, flags | OPEN_FILE, mode) {
            Ok(file) => File::from(file),
            Err(Errno::LOOP | Errno::MLINK) => return Err(not_a_regular_file(path)),
            Err(err) => return Err(err.into()),
        };
        if file.metadata()?.is_file() {
            Ok(file)
        } else {
            Err(not_a_regular_file(path))
        }
    }

    pub(crate) fn open(&self, path: &Path) -> io::Result<File> {
        self.open_file(path, OFlags::RDONLY, Mode::empty())
    }

    pub(crate) fn open_to_write(&self, path: &Path) -> io::Result<File> {
        self.open_file(path, OFlags::WRONLY, Mode::empty())
    }

    pub(crate) fn create_new(&self, path: &Path) -> io::Result<File> {
        let flags = OFlags::WRONLY | OFlags::CREATE | OFlags::EXCL;
        self.open_file(path, flags, Mode::from_raw_mode(0o666))
    }

    /// Adds `contents` at the end of the file, which is created with its directories if needed.
    pub(crate) fn append(&self, path: &Path, contents: &[u8]) -> io::Result<()> {
        self.create_parents(path)?;
        let flags = OFlags::WRONLY | OFlags::CREATE | OFlags::APPEND;
        self.open_file(path, flags, Mode::from_raw_mode(0o666))?
            .write_all(contents)
    }

    /// Writes a file that does not exist yet, and reports whether it did so.
    pub(crate) fn write_new(&self, path: &Path, contents: &str) -> Result<bool, String> {
        self.create_parents(path)
            .map_err(|err| format!("failed creating the directory of {}: {err}", path.display()))?;
        match self.create_new(path) {
            Ok(mut file) => file
                .write_all(contents.as_bytes())
                .map(|()| true)
                .map_err(|err| format!("failed writing {}: {err}", path.display())),
            Err(err) if err.kind() == ErrorKind::AlreadyExists => Ok(false),
            Err(err) => Err(format!("failed creating {}: {err}", path.display())),
        }
    }

    /// The content of a regular file, or `None` when there is none.
    pub(crate) fn read(&self, path: &Path) -> io::Result<Option<Vec<u8>>> {
        match self.open(path) {
            Ok(file) => read_capped(file, MAX_TEXT).map(Some),
            Err(err) if err.kind() == ErrorKind::NotFound => Ok(None),
            Err(err) => Err(err),
        }
    }

    pub(crate) fn rename(&self, from: &Path, to: &Path) -> io::Result<()> {
        let ((from_dir, from), (to_dir, to)) = (self.parent(from)?, self.parent(to)?);
        Ok(rustix::fs::renameat(&from_dir, from, &to_dir, to)?)
    }

    /// Renames in one call that fails when `to` exists, so it never replaces a file another
    /// process put there.
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    pub(crate) fn rename_no_replace(
        &self,
        from: &Path,
        to: &Path,
    ) -> io::Result<Result<(), Errno>> {
        let ((from_dir, from), (to_dir, to)) = (self.parent(from)?, self.parent(to)?);
        let flags = rustix::fs::RenameFlags::NOREPLACE;
        Ok(rustix::fs::renameat_with(
            &from_dir, from, &to_dir, to, flags,
        ))
    }

    pub(crate) fn hard_link(&self, from: &Path, to: &Path) -> io::Result<()> {
        let ((from_dir, from), (to_dir, to)) = (self.parent(from)?, self.parent(to)?);
        Ok(rustix::fs::linkat(
            &from_dir,
            from,
            &to_dir,
            to,
            AtFlags::empty(),
        )?)
    }

    pub(crate) fn remove_file(&self, path: &Path) -> io::Result<()> {
        let (dir, name) = self.parent(path)?;
        Ok(rustix::fs::unlinkat(&dir, name, AtFlags::empty())?)
    }

    pub(crate) fn create_dir(&self, path: &Path) -> io::Result<()> {
        let (dir, name) = self.parent(path)?;
        Ok(rustix::fs::mkdirat(&dir, name, Mode::from_raw_mode(0o777))?)
    }

    pub(crate) fn remove_dir(&self, path: &Path) -> io::Result<()> {
        let (dir, name) = self.parent(path)?;
        Ok(rustix::fs::unlinkat(&dir, name, AtFlags::REMOVEDIR)?)
    }

    /// The names in a directory that `keep` accepts. A directory that is missing or behind a
    /// link has none.
    pub(crate) fn list(&self, dir: &Path, keep: impl Fn(&str) -> bool) -> Vec<String> {
        let opened = self.names(dir).and_then(|names| self.open_dir(&names));
        let Ok(entries) = opened.and_then(|dir| Ok(Dir::read_from(dir)?)) else {
            return Vec::new();
        };
        entries
            .flatten()
            .filter_map(|entry| entry.file_name().to_str().ok().map(str::to_owned))
            .filter(|name| keep(name))
            .collect()
    }

    /// Deletes the regular files in `dir` that `ours` accepts by name and nobody has written for
    /// `age`. The directory stays open meanwhile, so nothing outside it can be deleted.
    pub(crate) fn remove_older(&self, dir: &Path, age: Duration, ours: impl Fn(&str) -> bool) {
        let names = self.list(dir, ours);
        let Ok(opened) = self.names(dir).and_then(|names| self.open_dir(&names)) else {
            return;
        };
        for name in names {
            let flags = OFlags::RDONLY | OPEN_FILE;
            let old = rustix::fs::openat(&opened, &name, flags, Mode::empty())
                .map(File::from)
                .and_then(|file| file.metadata().map_err(|_| Errno::IO))
                .is_ok_and(|meta| meta.is_file() && is_older(&meta, age));
            if old {
                let _ = rustix::fs::unlinkat(&opened, &name, AtFlags::empty());
            }
        }
    }
}

fn is_older(meta: &std::fs::Metadata, age: Duration) -> bool {
    meta.modified()
        .is_ok_and(|time| time.elapsed().is_ok_and(|elapsed| elapsed > age))
}

fn entry_at(dir: &OwnedFd, name: &OsStr) -> io::Result<Entry> {
    let stat = match rustix::fs::statat(dir, name, AtFlags::SYMLINK_NOFOLLOW) {
        Ok(stat) => stat,
        Err(Errno::NOENT) => return Ok(Entry::Missing),
        Err(err) => return Err(err.into()),
    };
    Ok(match FileType::from_raw_mode(stat.st_mode) {
        FileType::RegularFile => {
            // The same numbers `MetadataExt` gives. `st_dev` is signed on macOS.
            #[allow(clippy::cast_sign_loss, clippy::unnecessary_cast)]
            let dev = stat.st_dev as u64;
            Entry::File {
                dev,
                ino: stat.st_ino,
                mode: mode_bits(stat.st_mode),
            }
        }
        FileType::Directory => Entry::Dir,
        FileType::Symlink => Entry::Link,
        _ => Entry::Special,
    })
}

/// Whether `entry` is the file `held` has open.
pub(crate) fn is_same_file(entry: Entry, held: &std::fs::Metadata) -> bool {
    matches!(entry, Entry::File { dev, ino, .. } if dev == held.dev() && ino == held.ino())
}

#[allow(
    clippy::useless_conversion,
    reason = "the type of a mode has 16 bits on macOS and 32 on Linux"
)]
fn mode_bits(mode: rustix::fs::RawMode) -> u32 {
    Mode::from_raw_mode(mode).bits().into()
}

fn not_a_directory(shown: &Path, found: Entry) -> io::Error {
    if found != Entry::Link {
        return io::Error::other(format!("{} is not a directory", shown.display()));
    }
    let agent_files = [".claude", ".codex", ".agents"]
        .iter()
        .any(|dir| shown.starts_with(dir));
    let instead = if agent_files {
        ", or run `bluffproof compile --no-agents` to leave the agent files alone"
    } else {
        ""
    };
    io::Error::other(format!(
        "{} is a symbolic link, and Bluffproof does not write through one because it can lead outside the project. Replace it with a real directory{instead}",
        shown.display()
    ))
}

fn not_a_regular_file(path: &Path) -> io::Error {
    io::Error::other(format!("{} is not a regular file", path.display()))
}

fn read_capped(file: File, limit: u64) -> io::Result<Vec<u8>> {
    let mut content = Vec::new();
    file.take(limit + 1).read_to_end(&mut content)?;
    if content.len() as u64 > limit {
        return Err(io::Error::other(format!(
            "it is larger than the {limit} bytes Bluffproof reads"
        )));
    }
    Ok(content)
}

/// Reads a regular file, following links. A device or a pipe behind a link is refused before it
/// can block or fill the memory.
pub(crate) fn read_regular(path: &Path) -> io::Result<Vec<u8>> {
    read_capped(open_regular(path)?, MAX_TEXT)
}

/// Opens a regular file, through links. A pipe or device is refused without waiting for it.
pub(crate) fn open_regular(path: &Path) -> io::Result<File> {
    let flags = OPEN_FILE.difference(OFlags::NOFOLLOW) | OFlags::RDONLY;
    let file = File::from(rustix::fs::open(path, flags, Mode::empty())?);
    if file.metadata()?.is_file() {
        Ok(file)
    } else {
        Err(io::Error::other("it is not a regular file"))
    }
}

/// Reads a small regular file whose last name may not be a link. The error never quotes the
/// content, so a link cannot be used to show a file from elsewhere.
pub(crate) fn read_settings(path: &Path, limit: u64) -> io::Result<String> {
    let file = match rustix::fs::open(path, OPEN_FILE | OFlags::RDONLY, Mode::empty()) {
        Ok(file) => File::from(file),
        Err(Errno::LOOP | Errno::MLINK) => {
            return Err(io::Error::other(
                "it is a symbolic link. Replace it with a regular file",
            ));
        }
        Err(err) => return Err(err.into()),
    };
    if !file.metadata()?.is_file() {
        return Err(io::Error::other("it is not a regular file"));
    }
    String::from_utf8(read_capped(file, limit)?).map_err(|_| io::Error::other("it is not UTF-8"))
}

/// Explains a failure at `path`, in the words the other messages of a write use.
pub(crate) fn writing(path: &Path) -> impl Fn(io::Error) -> String + '_ {
    move |err| describe("writing", path, &err)
}

pub(crate) fn describe(what: &str, path: &Path, err: &dyn Display) -> String {
    format!("{what} {}: {err}", path.display())
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::os::unix::fs::symlink;

    use super::*;

    /// A project with a link `out` to a directory elsewhere that holds `file`.
    fn linked() -> (tempfile::TempDir, tempfile::TempDir, ProjectRoot) {
        let (project, outside) = (tempfile::tempdir(), tempfile::tempdir());
        let (project, outside) = (project.expect("project"), outside.expect("outside"));
        fs::write(outside.path().join("file"), "kept").expect("file");
        symlink(outside.path(), project.path().join("out")).expect("link");
        fs::write(project.path().join("own"), "own").expect("file");
        let root = ProjectRoot::new(project.path());
        (project, outside, root)
    }

    #[test]
    fn nothing_reaches_through_a_linked_directory() {
        let (_project, outside, root) = linked();
        let (file, new) = (Path::new("out/file"), Path::new("out/new"));
        let own = Path::new("own");
        let refused = [
            ("entry", root.entry(file).map(drop)),
            ("read", root.read(file).map(drop)),
            ("open", root.open(file).map(drop)),
            ("open_to_write", root.open_to_write(file).map(drop)),
            ("create_new", root.create_new(new).map(drop)),
            ("append", root.append(file, b"x")),
            ("existing_parent", root.existing_parent(new).map(drop)),
            ("create_parents", root.create_parents(new).map(drop)),
            ("create_dir", root.create_dir(new)),
            ("remove_dir", root.remove_dir(new)),
            ("remove_file", root.remove_file(file)),
            ("rename from", root.rename(file, own)),
            ("rename to", root.rename(own, new)),
            ("hard_link", root.hard_link(own, new)),
        ];
        for (name, result) in refused {
            let err = result.expect_err(name).to_string();
            assert!(err.contains("out is a symbolic link"), "{name}: {err}");
        }
        let err = root.write_new(new, "x").expect_err("write_new");
        assert!(err.contains("out is a symbolic link"), "{err}");
        assert_eq!(root.list(Path::new("out"), |_| true).len(), 0);
        root.remove_older(Path::new("out"), Duration::ZERO, |_| true);

        let kept: Vec<_> = fs::read_dir(outside.path())
            .expect("list")
            .map(|entry| entry.expect("entry").file_name())
            .collect();
        assert_eq!(kept, ["file"]);
        assert_eq!(
            fs::read(outside.path().join("file")).expect("file"),
            b"kept"
        );
    }

    #[test]
    fn only_a_link_to_agent_files_can_be_left_out_of_a_compile() {
        for (path, expected) in [
            (".claude/skills", true),
            (".agents", true),
            ("tests", false),
        ] {
            let err = not_a_directory(Path::new(path), Entry::Link).to_string();
            assert_eq!(err.contains("--no-agents"), expected, "{err}");
        }
        let err = not_a_directory(Path::new("tests"), Entry::Special).to_string();
        assert_eq!(err, "tests is not a directory");
    }

    #[test]
    fn paths_that_leave_the_root_are_refused() {
        let (project, _outside, root) = linked();
        for path in ["../x", "/etc/passwd", "", "a/../../x"] {
            let err = root.entry(Path::new(path)).expect_err(path);
            assert_eq!(err.kind(), ErrorKind::InvalidInput, "{path}");
        }
        let absolute = project.path().join("own");
        assert!(matches!(root.entry(&absolute), Ok(Entry::File { .. })));
    }

    #[test]
    fn entries_are_what_stands_at_the_path() {
        let (project, _outside, root) = linked();
        fs::create_dir(project.path().join("dir")).expect("dir");
        let pipe = project.path().join("pipe");
        let made = std::process::Command::new("mkfifo").arg(&pipe).status();
        assert!(made.expect("mkfifo").success());
        let entry = |path: &str| root.entry(Path::new(path)).expect(path);
        assert_eq!(entry("dir"), Entry::Dir);
        assert_eq!(entry("out"), Entry::Link);
        assert_eq!(entry("pipe"), Entry::Special);
        assert_eq!(entry("none/below"), Entry::Missing);
        // Neither waits for a writer.
        for err in [
            root.read(Path::new("pipe")).map(drop),
            read_regular(&pipe).map(drop),
        ] {
            let err = err.expect_err("a pipe").to_string();
            assert!(err.contains("not a regular file"), "{err}");
        }
    }

    #[test]
    fn missing_directories_are_created_and_named() {
        let (project, _outside, root) = linked();
        let file = Path::new("a/b/file");
        assert_eq!(root.existing_parent(file).expect("parent"), project.path());
        let created = root.create_parents(file).expect("create");
        assert_eq!(created, ["a", "a/b"].map(|dir| project.path().join(dir)));
        assert_eq!(root.create_parents(file).expect("again").len(), 0);
        assert_eq!(root.write_new(file, "one"), Ok(true));
        assert_eq!(root.write_new(file, "two"), Ok(false));
        root.append(file, b"+").expect("append");
        assert_eq!(
            root.read(file).expect("read").as_deref(),
            Some(&b"one+"[..])
        );
        let err = root.create_parents(Path::new("own/x")).expect_err("file");
        assert!(err.to_string().contains("own is not a directory"), "{err}");
    }

    #[test]
    fn only_old_files_with_our_names_are_removed() {
        let (project, _outside, root) = linked();
        let day = Duration::from_secs(24 * 60 * 60);
        for (name, days) in [("old", 3), ("new", 0), ("other", 3)] {
            let file = File::create(project.path().join(name)).expect("create");
            let time = std::time::SystemTime::now() - day * days;
            file.set_modified(time).expect("age");
        }
        let nested = ProjectRoot::new(project.path().parent().expect("parent"));
        let dir = Path::new(project.path().file_name().expect("name"));
        nested.remove_older(dir, day, |name| name != "other");
        let left = nested.list(dir, |name| ["old", "new", "other", "own"].contains(&name));
        assert_eq!(left.len(), 3, "{left:?}");
        assert_eq!(root.entry(Path::new("old")).expect("old"), Entry::Missing);
    }

    #[test]
    fn a_file_over_the_limit_is_not_read() {
        let (project, _outside, _) = linked();
        let own = project.path().join("own");
        assert_eq!(read_settings(&own, 3).expect("fits"), "own");
        let err = read_settings(&own, 2).expect_err("too large").to_string();
        assert!(err.contains("larger than"), "{err}");
        fs::write(&own, [0xff]).expect("write");
        let err = read_settings(&own, 3).expect_err("not text").to_string();
        assert!(err.contains("UTF-8"), "{err}");
    }
}
