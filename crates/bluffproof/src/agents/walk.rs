//! Lists the files whose content decides whether a verification still counts.
//!
//! The session hooks do this on a repository nobody has reviewed yet, so the walk is bounded: it
//! visits each directory once however many links lead there, and looks only at a limited number of
//! files outside the project. What a link says is always an input. What it leads to is one too,
//! unless that is outside the project and too large to read, such as a data set or `/usr`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;
use std::io::ErrorKind;
use std::os::unix::fs::MetadataExt as _;
use std::path::{Path, PathBuf};

/// What one link that leaves the project may bring in.
const OUTSIDE: Limit = Limit {
    entries: 5_000,
    bytes: 128 * 1024 * 1024,
};
/// The files and directories all links that leave the project may cost together.
const ALL_OUTSIDE: usize = 50_000;

#[derive(Clone, Copy)]
struct Limit {
    entries: usize,
    bytes: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Input {
    File,
    /// A link, which is followed when it leads to a file.
    Link,
    /// A link to something outside the project that is too large to read.
    Unread,
}

pub(super) type Inputs = BTreeMap<PathBuf, Input>;

/// Which entries below a base to look at, by their path relative to it.
pub(super) type Include<'a> = &'a dyn Fn(&Path) -> bool;

struct Walk<'a> {
    base: &'a Path,
    /// Resolved directories a link may lead into without leaving the project.
    inside: [PathBuf; 2],
    include: Include<'a>,
    max_entries: usize,
    entries: usize,
    visited: BTreeSet<(u64, u64)>,
    links: VecDeque<PathBuf>,
    outside_left: usize,
    found: Inputs,
}

/// What a walk of one directory found, before it counts.
#[derive(Default)]
struct Found {
    dirs: BTreeSet<(u64, u64)>,
    files: Vec<PathBuf>,
    links: Vec<PathBuf>,
}

impl Found {
    /// Keeps a file or link, and returns a directory for the walk to read. Sockets, pipes and
    /// devices are no inputs.
    fn sort_in(&mut self, path: PathBuf, kind: fs::FileType) -> Option<PathBuf> {
        if kind.is_dir() {
            return Some(path);
        }
        if kind.is_symlink() {
            self.links.push(path);
        } else if kind.is_file() {
            self.files.push(path);
        }
        None
    }
}

/// The inputs at or below `base`, which is `root` or a path its configuration names. Fails when
/// there are more than `max_entries`.
pub(super) fn walk(
    root: &Path,
    base: &Path,
    include: Include<'_>,
    max_entries: usize,
) -> Result<Inputs, String> {
    let resolve = |path: &Path| fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    let mut walk = Walk {
        base,
        inside: [resolve(root), resolve(base)],
        include,
        max_entries,
        entries: 0,
        visited: BTreeSet::new(),
        links: VecDeque::new(),
        outside_left: ALL_OUTSIDE,
        found: Inputs::new(),
    };
    let metadata = match fs::symlink_metadata(base) {
        Ok(metadata) => metadata,
        Err(err) if err.kind() == ErrorKind::NotFound => return Ok(walk.found),
        Err(err) => return Err(format!("reading {}: {err}", base.display())),
    };
    if metadata.is_symlink() {
        walk.links.push_back(base.to_path_buf());
    } else if metadata.is_file() {
        walk.found.insert(base.to_path_buf(), Input::File);
    } else if metadata.is_dir() {
        walk.follow(base)?;
    }
    // Real directories come first, so a file is known by its own path when it has one.
    while let Some(link) = walk.links.pop_front() {
        let input = walk.link(&link)?;
        walk.found.insert(link, input);
    }
    Ok(walk.found)
}

impl Limit {
    /// Counts `entry`, and reports whether it still fits.
    fn take(&mut self, entry: &fs::DirEntry) -> std::io::Result<bool> {
        let Some(entries) = self.entries.checked_sub(1) else {
            return Ok(false);
        };
        self.entries = entries;
        if self.bytes == u64::MAX || !entry.file_type()?.is_file() {
            return Ok(true);
        }
        let bytes = self.bytes.checked_sub(entry.metadata()?.len());
        self.bytes = bytes.unwrap_or_default();
        Ok(bytes.is_some())
    }
}

impl Walk<'_> {
    /// Adds what a directory of the project holds.
    fn follow(&mut self, dir: &Path) -> Result<(), String> {
        let left = Limit {
            entries: self.max_entries.saturating_sub(self.entries),
            bytes: u64::MAX,
        };
        match self.collect(dir, left)? {
            Some(found) => {
                self.add(found);
                Ok(())
            }
            None => Err(format!(
                "there are more than {} files and directories to check, the last ones in {}",
                self.max_entries,
                dir.display()
            )),
        }
    }

    fn add(&mut self, found: Found) {
        self.entries += found.dirs.len() + found.files.len() + found.links.len();
        self.visited.extend(found.dirs);
        self.links.extend(found.links);
        let files = found.files.into_iter().map(|path| (path, Input::File));
        self.found.extend(files);
    }

    fn link(&mut self, link: &Path) -> Result<Input, String> {
        let target = match fs::canonicalize(link) {
            Ok(target) => target,
            // A link that leads nowhere is known by what it says.
            Err(err) if err.kind() != ErrorKind::PermissionDenied => return Ok(Input::Link),
            Err(err) => return Err(format!("resolving {}: {err}", link.display())),
        };
        let metadata =
            fs::metadata(&target).map_err(|err| format!("reading {}: {err}", target.display()))?;
        let outside = !self.inside.iter().any(|dir| target.starts_with(dir));
        if metadata.is_file() {
            let large = outside && metadata.len() > OUTSIDE.bytes;
            return Ok(if large { Input::Unread } else { Input::Link });
        }
        if !metadata.is_dir() || self.visited.contains(&identity(&metadata)) {
            return Ok(Input::Link);
        }
        if !outside {
            self.follow(link)?;
            return Ok(Input::Link);
        }
        self.leave(link)
    }

    /// Adds a directory outside the project, unless it is too large.
    fn leave(&mut self, link: &Path) -> Result<Input, String> {
        let limit = Limit {
            entries: OUTSIDE.entries.min(self.outside_left),
            bytes: OUTSIDE.bytes,
        };
        let Some(found) = self.collect(link, limit)? else {
            self.outside_left -= limit.entries;
            return Ok(Input::Unread);
        };
        self.outside_left -= found.dirs.len() + found.files.len() + found.links.len();
        self.add(found);
        Ok(Input::Link)
    }

    /// Everything below `dir` without following a link, or `None` when it is over the limit.
    fn collect(&self, dir: &Path, limit: Limit) -> Result<Option<Found>, String> {
        let mut found = Found::default();
        let mut left = limit;
        let mut dirs = vec![dir.to_path_buf()];
        while let Some(dir) = dirs.pop() {
            let failed = |err| format!("reading {}: {err}", dir.display());
            let id = identity(&fs::metadata(&dir).map_err(failed)?);
            if self.visited.contains(&id) || !found.dirs.insert(id) {
                continue;
            }
            for entry in fs::read_dir(&dir).map_err(failed)? {
                let entry = entry.map_err(failed)?;
                let path = entry.path();
                if !(self.include)(path.strip_prefix(self.base).unwrap_or(&path)) {
                    continue;
                }
                if !left.take(&entry).map_err(failed)? {
                    return Ok(None);
                }
                let kind = entry.file_type().map_err(failed)?;
                dirs.extend(found.sort_in(path, kind));
            }
        }
        // The order decides which of two links to one directory is followed.
        found.links.sort();
        Ok(Some(found))
    }
}

fn identity(metadata: &fs::Metadata) -> (u64, u64) {
    (metadata.dev(), metadata.ino())
}

#[cfg(test)]
mod tests {
    use std::os::unix::fs::symlink;

    use super::*;

    fn write(path: &Path) {
        fs::create_dir_all(path.parent().expect("parent")).expect("create parent");
        fs::write(path, "x").expect("write");
    }

    fn inputs(root: &Path, max: usize) -> Result<Vec<(String, Input)>, String> {
        let found = walk(root, root, &|path| !path.ends_with("target"), max)?;
        let relative = |path: PathBuf| path.strip_prefix(root).unwrap().display().to_string();
        Ok(found
            .into_iter()
            .map(|(path, input)| (relative(path), input))
            .collect())
    }

    fn is(path: &str, input: Input) -> (String, Input) {
        (path.to_owned(), input)
    }

    #[test]
    fn a_file_is_listed_at_its_own_path_and_a_directory_once() {
        let project = tempfile::tempdir().expect("project");
        let root = &project.path().canonicalize().expect("root");
        write(&root.join("z/file"));
        write(&root.join("target/built"));
        for (link, to) in [("a", "z"), ("b", "target"), ("c", "target"), ("z/up", "..")] {
            symlink(to, root.join(link)).expect("link");
        }
        symlink("nowhere", root.join("d")).expect("link");
        symlink("z/file", root.join("e")).expect("link");
        assert_eq!(
            inputs(root, 100).expect("walk"),
            [
                is("a", Input::Link),
                is("b", Input::Link),
                // An ignored directory counts under the first link that leads to it.
                is("b/built", Input::File),
                is("c", Input::Link),
                is("d", Input::Link),
                is("e", Input::Link),
                is("z/file", Input::File),
                is("z/up", Input::Link),
            ]
        );
    }

    #[test]
    fn small_places_outside_the_project_are_read_and_large_ones_are_not() {
        let outside = tempfile::tempdir().expect("outside");
        let project = tempfile::tempdir().expect("project");
        let root = &project.path().canonicalize().expect("root");
        write(&outside.path().join("small/file"));
        for index in 0..=OUTSIDE.entries {
            write(&outside.path().join(format!("many/{index}")));
        }
        write(&outside.path().join("big/file"));
        let big = outside.path().join("big/file");
        let file = fs::OpenOptions::new().write(true).open(&big).expect("open");
        file.set_len(OUTSIDE.bytes + 1).expect("grow");
        for name in ["big", "many", "small"] {
            symlink(outside.path().join(name), root.join(name)).expect("link");
        }
        symlink(&big, root.join("big-file")).expect("link");
        assert_eq!(
            inputs(root, 100).expect("walk"),
            [
                is("big", Input::Unread),
                is("big-file", Input::Unread),
                is("many", Input::Unread),
                is("small", Input::Link),
                is("small/file", Input::File),
            ]
        );
    }

    #[test]
    fn a_walk_stops_at_the_limit() {
        let project = tempfile::tempdir().expect("project");
        let root = &project.path().canonicalize().expect("root");
        for index in 0..10 {
            write(&root.join(format!("{index}")));
        }
        assert_eq!(inputs(root, 10).expect("walk").len(), 10);
        let err = inputs(root, 9).expect_err("too many");
        assert!(err.contains("more than 9 files"), "{err}");
    }

    #[test]
    fn a_base_may_be_a_file_a_link_or_missing() {
        let project = tempfile::tempdir().expect("project");
        let other = tempfile::tempdir().expect("other");
        let other = &other.path().canonicalize().expect("other");
        let from = |base: &Path| {
            walk(project.path(), base, &|_| true, 10).map(|found| found.into_iter().collect())
        };
        assert_eq!(from(&other.join("gone")), Ok(Vec::new()));
        write(&other.join("dir/file"));
        let file = other.join("dir/file");
        assert_eq!(from(&file), Ok(vec![(file.clone(), Input::File)]));
        let link = other.join("link");
        symlink("dir", &link).expect("link");
        let below = link.join("file");
        assert_eq!(
            from(&link),
            Ok(vec![(link, Input::Link), (below, Input::File)])
        );
    }
}
