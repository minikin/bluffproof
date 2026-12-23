//! Finds the project files that a parity adapter reaches through its imports. An import that
//! leads nowhere in the project, such as one of an installed package, is left out.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::io::Read as _;
use std::path::{Component, Path, PathBuf};
use std::rc::Rc;

use super::tokens::{Token, tokens};
use crate::project_fs::{Entry, ProjectRoot};
use crate::verify::InitLanguage;

/// Generated code and data can be large. The files closest to the adapter count most.
const MAX_FILES: usize = 64;
const MAX_BYTES: u64 = 512 * 1024;
/// Names of files to look at for one adapter, whether they exist or not.
const MAX_LOOKUPS: usize = 5_000;

/// The project, with the files that were read before.
pub(super) struct Sources {
    project: ProjectRoot,
    read: BTreeMap<PathBuf, Option<Rc<Vec<Token>>>>,
}

/// The tokens of each file that an adapter reaches, the closest first, and how many files were
/// there and could not be read.
#[derive(Default)]
pub(super) struct Reached {
    pub(super) files: Vec<Rc<Vec<Token>>>,
    pub(super) skipped: usize,
}

/// `path` without `.` and `..`, or `None` when it leaves the project.
fn inside(path: &Path) -> Option<PathBuf> {
    let mut found = PathBuf::new();
    for part in path.components() {
        match part {
            Component::Normal(name) => found.push(name),
            Component::CurDir => {}
            Component::ParentDir if found.pop() => {}
            _ => return None,
        }
    }
    (found.file_name().is_some()).then_some(found)
}

impl Sources {
    pub(super) fn new(root: &Path) -> Self {
        Self {
            project: ProjectRoot::new(root),
            read: BTreeMap::new(),
        }
    }

    /// The text of a regular file. Links are never followed.
    pub(super) fn text(&self, path: &Path) -> Option<String> {
        let mut text = String::new();
        let file = self.project.open(path).ok()?;
        file.take(MAX_BYTES + 1).read_to_string(&mut text).ok()?;
        (text.len() as u64 <= MAX_BYTES).then_some(text)
    }

    fn tokens(&mut self, path: &Path, language: InitLanguage) -> Option<Rc<Vec<Token>>> {
        if let Some(known) = self.read.get(path) {
            return known.clone();
        }
        let found = self.text(path).map(|text| Rc::new(tokens(&text, language)));
        self.read.insert(path.to_path_buf(), found.clone());
        found
    }

    /// Follows the imports of `adapter`, the source text of the test at `test`.
    pub(super) fn reach(&mut self, test: &Path, adapter: &str, language: InitLanguage) -> Reached {
        let adapter = Rc::new(tokens(adapter, language));
        let crates = if language == InitLanguage::Rust {
            self.crates()
        } else {
            BTreeMap::new()
        };
        let start = Place {
            path: test.to_path_buf(),
            module: None,
        };
        let mut search = Search {
            sources: self,
            language,
            crates,
            looked: BTreeSet::new(),
            seen: BTreeSet::from([start.path.clone()]),
            queue: VecDeque::new(),
            reached: Reached::default(),
        };
        search.follow(&start, &adapter);
        search.reached.files.push(adapter);
        while let Some(place) = search.queue.pop_front() {
            if search.reached.files.len() > MAX_FILES {
                break;
            }
            match search.sources.tokens(&place.path, language) {
                Some(found) => {
                    search.follow(&place, &found);
                    search.reached.files.push(found);
                }
                None => search.reached.skipped += 1,
            }
        }
        search.reached
    }

    /// The root file of the project's own library crate, and of each path dependency in the
    /// project, by the name that code uses.
    fn crates(&self) -> BTreeMap<String, PathBuf> {
        let manifest = |dir: &Path| -> Option<toml::Table> {
            self.text(&inside(&dir.join("Cargo.toml"))?)?.parse().ok()
        };
        let Some(own) = manifest(Path::new("")) else {
            return BTreeMap::new();
        };
        let mut found: BTreeMap<_, _> = library(Path::new(""), &own).into_iter().collect();
        for table in ["dependencies", "dev-dependencies"] {
            let dependencies = own.get(table).and_then(toml::Value::as_table);
            for (name, value) in dependencies.into_iter().flatten() {
                let dir = value.get("path").and_then(toml::Value::as_str);
                let Some(dir) = dir.map(Path::new) else {
                    continue;
                };
                let root = manifest(dir).and_then(|manifest| library(dir, &manifest));
                found.extend(root.map(|(_, path)| (name.replace('-', "_"), path)));
            }
        }
        found
    }
}

/// The name of the library that `manifest` in `dir` describes, and its root file.
fn library(dir: &Path, manifest: &toml::Table) -> Option<(String, PathBuf)> {
    let text = |table: &str, key: &str| {
        let value = manifest.get(table)?.get(key)?.as_str()?;
        Some(value.to_owned())
    };
    let name = text("lib", "name").or_else(|| text("package", "name"))?;
    let path = text("lib", "path").unwrap_or_else(|| "src/lib.rs".into());
    Some((name.replace('-', "_"), inside(&dir.join(path))?))
}

/// A file, and for Rust its crate root with the module path that leads to it.
struct Place {
    path: PathBuf,
    module: Option<(PathBuf, Vec<String>)>,
}

struct Search<'a> {
    sources: &'a mut Sources,
    language: InitLanguage,
    crates: BTreeMap<String, PathBuf>,
    looked: BTreeSet<PathBuf>,
    seen: BTreeSet<PathBuf>,
    queue: VecDeque<Place>,
    reached: Reached,
}

impl Search<'_> {
    /// Queues the first of `candidates` that exists, and returns whether one does.
    fn visit(
        &mut self,
        candidates: impl IntoIterator<Item = PathBuf>,
        module: Option<&(PathBuf, Vec<String>)>,
    ) -> bool {
        for path in candidates {
            if self.seen.contains(&path) {
                return true;
            }
            if self.looked.len() >= MAX_LOOKUPS || !self.looked.insert(path.clone()) {
                continue;
            }
            match self.sources.project.entry(&path) {
                Ok(Entry::File { .. }) => {
                    self.seen.insert(path.clone());
                    self.queue.push_back(Place {
                        path,
                        module: module.cloned(),
                    });
                    return true;
                }
                Ok(Entry::Link | Entry::Special) | Err(_) => self.reached.skipped += 1,
                Ok(Entry::Missing | Entry::Dir) => {}
            }
        }
        false
    }

    fn follow(&mut self, from: &Place, tokens: &[Token]) {
        let dir = from.path.parent().unwrap_or(Path::new("")).to_path_buf();
        match self.language {
            InitLanguage::Rust => self.follow_rust(from, tokens),
            InitLanguage::TypeScript => {
                for text in script_imports(tokens) {
                    self.visit(script_files(&dir.join(text)), None);
                }
            }
            InitLanguage::Python => {
                for (dots, names) in python_imports(tokens) {
                    self.visit_python(&dir, dots, &names);
                }
            }
        }
    }

    fn visit_python(&mut self, dir: &Path, dots: usize, names: &[&str]) {
        let bases = if dots == 0 {
            vec![PathBuf::from("src"), PathBuf::new(), dir.to_path_buf()]
        } else {
            let above = dir.ancestors().nth(dots - 1);
            above.map(Path::to_path_buf).into_iter().collect()
        };
        let relative: PathBuf = names.iter().collect();
        let candidates = bases.into_iter().flat_map(|base| {
            let module = base.join(&relative);
            let file = (!names.is_empty()).then(|| module.with_extension("py"));
            file.into_iter().chain([module.join("__init__.py")])
        });
        self.visit(candidates, None);
    }

    fn follow_rust(&mut self, from: &Place, tokens: &[Token]) {
        let children: BTreeSet<&str> = tokens
            .windows(2)
            .filter(|pair| pair[0].is_word("mod"))
            .filter_map(|pair| word(&pair[1]))
            .collect();
        let paths: BTreeSet<Vec<&str>> = rust_paths(tokens).into_iter().collect();
        for path in paths {
            if let Some((root, module)) = self.rust_module(from, &children, &path) {
                self.visit_rust(&root, module);
            }
        }
    }

    /// The crate root and the module path that `path` names in the file `from`.
    fn rust_module(
        &self,
        from: &Place,
        children: &BTreeSet<&str>,
        path: &[&str],
    ) -> Option<(PathBuf, Vec<String>)> {
        let (&first, rest) = path.split_first()?;
        let owned = |names: &[&str]| names.iter().map(|name| (*name).to_owned()).collect();
        if let Some(root) = self.crates.get(first) {
            return Some((root.clone(), owned(rest)));
        }
        let (root, module) = from.module.as_ref()?;
        let mut module = module.clone();
        let names = match first {
            "crate" => {
                module.clear();
                rest
            }
            "self" => rest,
            "super" => {
                let ups = path.iter().take_while(|name| **name == "super").count();
                module.truncate(module.len().saturating_sub(ups));
                &path[ups..]
            }
            _ if children.contains(first) => path,
            _ => return None,
        };
        let names: Vec<String> = owned(names);
        module.extend(names);
        Some((root.clone(), module))
    }

    /// Visits the file of the longest start of `module` that has one. What follows is an item in
    /// that file, or one that it exports from another file.
    fn visit_rust(&mut self, root: &Path, mut module: Vec<String>) {
        let dir = root.parent().unwrap_or(Path::new("")).to_path_buf();
        loop {
            let path: PathBuf = dir.join(module.iter().collect::<PathBuf>());
            let candidates = if module.is_empty() {
                vec![root.to_path_buf()]
            } else {
                vec![path.with_extension("rs"), path.join("mod.rs")]
            };
            let place = (root.to_path_buf(), module.clone());
            if self.visit(candidates, Some(&place)) || module.pop().is_none() {
                return;
            }
        }
    }
}

fn word(token: &Token) -> Option<&str> {
    match token {
        Token::Word(word) => Some(word),
        _ => None,
    }
}

/// The paths that a JavaScript or TypeScript file imports from its own project.
fn script_imports(tokens: &[Token]) -> Vec<&str> {
    let after_import = |index: usize| {
        let before = |steps: usize| index.checked_sub(steps).map(|at| &tokens[at]);
        let named = |steps, words: [&str; 2]| {
            before(steps).is_some_and(|token| words.iter().any(|word| token.is_word(word)))
        };
        let called = before(1).is_some_and(|token| token.is_mark('('));
        named(1, ["from", "import"]) || called && named(2, ["import", "require"])
    };
    tokens
        .iter()
        .enumerate()
        .filter_map(|(index, token)| match token {
            Token::Text(text) if text.starts_with('.') && after_import(index) => Some(&**text),
            _ => None,
        })
        .collect()
}

/// The files an import of `path` can mean. TypeScript may name the JavaScript file that it
/// compiles to.
fn script_files(path: &Path) -> Vec<PathBuf> {
    let Some(path) = inside(path) else {
        return Vec::new();
    };
    let name = path.to_string_lossy().into_owned();
    let mut found = vec![path.clone()];
    for (compiled, sources) in [
        (".js", &[".ts", ".tsx"][..]),
        (".mjs", &[".mts"]),
        (".cjs", &[".cts"]),
    ] {
        if let Some(stem) = name.strip_suffix(compiled) {
            found.extend(sources.iter().map(|end| format!("{stem}{end}").into()));
        }
    }
    let ends = ["ts", "tsx", "mts", "cts", "js", "jsx", "mjs", "cjs"];
    found.extend(ends.iter().map(|end| format!("{name}.{end}").into()));
    found.extend(ends.iter().map(|end| path.join(format!("index.{end}"))));
    found
}

/// The dots and names of each module that a Python file imports. A name that is imported from a
/// module can be a module too.
fn python_imports(tokens: &[Token]) -> Vec<(usize, Vec<&str>)> {
    let mut found = Vec::new();
    for (index, token) in tokens.iter().enumerate() {
        let rest = &tokens[index + 1..];
        if token.is_word("from") {
            let dots = rest.iter().take_while(|token| token.is_mark('.')).count();
            let (module, length) = dotted(&rest[dots..]);
            let after = &rest[dots + length..];
            if after.first().is_some_and(|token| token.is_word("import")) {
                for name in listed(&after[1..]) {
                    found.push((dots, [&module[..], &name].concat()));
                }
                found.push((dots, module));
            }
        } else if token.is_word("import") {
            found.extend(listed(rest).into_iter().map(|module| (0, module)));
        }
    }
    found
}

/// The names in `a.b.c`, and the number of its tokens.
fn dotted(tokens: &[Token]) -> (Vec<&str>, usize) {
    let mut names = Vec::new();
    let mut at = 0;
    while let Some(name) = tokens
        .get(at)
        .and_then(word)
        .filter(|name| *name != "import")
    {
        names.push(name);
        at += 1;
        if !tokens.get(at).is_some_and(|token| token.is_mark('.')) {
            break;
        }
        at += 1;
    }
    (names, at)
}

/// The dotted names in `a.b as c, d` or `(a, b)`.
fn listed(tokens: &[Token]) -> Vec<Vec<&str>> {
    let mut at = usize::from(tokens.first().is_some_and(|token| token.is_mark('(')));
    let mut found = Vec::new();
    loop {
        let (names, length) = dotted(&tokens[at..]);
        if names.is_empty() {
            return found;
        }
        found.push(names);
        at += length;
        if tokens.get(at).is_some_and(|token| token.is_word("as")) {
            at += 2;
        }
        if !tokens.get(at).is_some_and(|token| token.is_mark(',')) {
            return found;
        }
        at += 1;
    }
}

/// Every path with `::` in a Rust file, with each branch of a `{...}` group on its own.
fn rust_paths(tokens: &[Token]) -> Vec<Vec<&str>> {
    let mut found = Vec::new();
    let mut at = 0;
    while at < tokens.len() {
        if word(&tokens[at]).is_some() && is_path_mark(tokens, at + 1) {
            at = rust_tree(tokens, at, &[], &mut found).max(at + 1);
        } else {
            at += 1;
        }
    }
    found
}

fn is_path_mark(tokens: &[Token], at: usize) -> bool {
    (tokens.get(at..at + 2)).is_some_and(|marks| marks.iter().all(|mark| mark.is_mark(':')))
}

/// Reads the path at `at` below `above`, and returns where it ends.
fn rust_tree<'t>(
    tokens: &'t [Token],
    mut at: usize,
    above: &[&'t str],
    found: &mut Vec<Vec<&'t str>>,
) -> usize {
    let mut path = above.to_vec();
    while let Some(name) = tokens.get(at).and_then(word) {
        path.push(name);
        at += 1;
        if !is_path_mark(tokens, at) {
            found.push(path);
            return at;
        }
        at += 2;
    }
    // A group nests as deeply as the source says, so a limit keeps the stack small.
    let group = tokens.get(at).is_some_and(|token| token.is_mark('{')) && path.len() < 16;
    if group && path.len() > above.len() {
        loop {
            at = rust_tree(tokens, at + 1, &path, found);
            if !tokens.get(at).is_some_and(|token| token.is_mark(',')) {
                break;
            }
        }
        at += 1;
    }
    found.push(path);
    at
}
