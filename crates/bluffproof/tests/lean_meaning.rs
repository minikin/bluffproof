//! Lean text that makes the same words mean something else. Each case here once made `verify`
//! pass for a wrong model, or is a close variant of one that did.

mod lean_support;

use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::process::Command;

use lean_support::{bluffproof, report, write};
use serde_json::Value;

const ACCESS: &str = "\
`@slug(01-access)` `@enum(scope: read, write, admin)`
# Feature: Access

## Rule: Only a confirmed write is issued

### Scenario: Confirmed

- Given scope is write and confirmed is true
- When the token is requested
- Then issued is true

### Scenario: Admin

- Given scope is admin and confirmed is true
- When the token is requested
- Then issued is false
";

/// Field and variant names that are Lean keywords, or words the scan looks for.
const WORDS: &str = "\
`@slug(02-words)` `@enum(kind: admit, sorry, extern, none, true, end)`
# Feature: Words

## Rule: The count is kept

### Scenario: One

- Given admit is 1 and repeat is true and kind is sorry and extern is \"x\"
- When evaluated
- Then using is 1 and unless is true
";

const MODEL: &str = "\
def evaluate (input : SpecInput) : SpecOutput :=
  { issued := input.scope == .write && input.confirmed }
";

const RULE: &str = "\
theorem rule_1_only_a_confirmed_write_is_issued (input : SpecInput) :
    (evaluate input).issued = true ↔ input.scope = .write ∧ input.confirmed = true := by
  simp [evaluate]
";

/// Constructs that honest specs use. None of them may be refused.
const HONEST: &str = r"
universe u
structure State where
  count : Nat := 0
  tags : List String := []
  deriving Repr, DecidableEq, BEq, Hashable, Inhabited, Lean.FromJson, Lean.ToJson
inductive Tree where | leaf | node (left right : Tree)
  deriving Repr, DecidableEq
inductive Color where | red | none | some deriving Repr, DecidableEq, Ord
def Color.isRed (c : Color) : Bool := c == .red
class Sized (α : Type) where size : α → Nat
instance : Sized Tree := ⟨fun _ => 1⟩
instance : Sized Nat := ⟨id⟩
abbrev JobId := Nat
structure Job where id : JobId
def State.size (s : State) : Nat := s.count
def put (s : State) (n : Nat) : State := { s with count := s.count + n }
def total (s : State) : Nat := s.count
instance : Add State := ⟨fun a b => ⟨a.count + b.count, a.tags⟩⟩
instance : LE State := ⟨fun a b => a.count ≤ b.count⟩
instance (a b : State) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.count ≤ b.count))
instance : Membership Nat State := ⟨fun s n => n = s.count⟩
instance : Coe State Nat := ⟨State.count⟩
mutual
def isEven : Nat → Bool | 0 => true | n + 1 => isOdd n
def isOdd : Nat → Bool | 0 => false | n + 1 => isEven n
end
@[ext] structure Point where (x y : Nat)
@[reducible, inline] def twice (n : Nat) : Nat := 2 * n
section Lists
open List in
@[simp] theorem gen {α : Type u} (xs ys : List α) : (xs ++ ys).length = xs.length + ys.length := by simp
end Lists
theorem use (n : Nat) (_ : Sized.size n = n) : twice n = n + n := by unfold twice; omega
private theorem hidden (a b : Nat) : a + b = b + a := by omega
theorem le_total (a b : State) : a ≤ b ∨ b ≤ a := Nat.le_total _ _
def join (a b : State) : State := ⟨max a.count b.count, []⟩
instance : Std.Commutative join := ⟨fun a b => by simp [join, Nat.max_comm]⟩
instance : Std.Associative join := ⟨fun a b c => by simp [join, Nat.max_assoc]⟩
inductive Shade where | dark | light deriving Nonempty
class Priced (α : Type) extends LT α where price : α → Nat
instance : Priced State := { lt := fun a b => a.count < b.count, price := State.count }
def State.max (a b : State) : State := if a.count < b.count then b else a
private def bump (n : Nat) : Nat := match n with | 0 => 1 | n + 1 => n
def countUp (n : Nat) : Nat := go n 0
where go : Nat → Nat → Nat | 0, found => found | n + 1, found => go n (found + 1)
def Nat.half (n : Nat) : Nat := n / 2
def capped (min max n : Nat) : Bool := decide (min ≤ n) && decide (n ≤ max)
theorem capped_id (id : Nat) (h : id ≤ 9) : capped 0 9 id = true := by simp [capped, h]
theorem flags (f : Bool → Bool) (h : ∀ b, f b = !b) : f true = false := h true
structure Holder where [add : Add Nat]
";

fn edit(path: &Path, from: &str, to: &str) {
    let source = fs::read_to_string(path).expect("read fixture");
    assert!(source.contains(from), "{from:?} is not in {source}");
    fs::write(path, source.replacen(from, to, 1)).expect("edit fixture");
}

/// A project with a compiled feature whose model and proof are complete.
fn access_project() -> tempfile::TempDir {
    let project = tempfile::tempdir().expect("project");
    write(&project.path().join("specs/01-access.feature.md"), ACCESS);
    compile(project.path());
    let access = project.path().join("formal/Specs/Access.lean");
    let source = fs::read_to_string(&access).expect("read compiled spec");
    let (before, rest) = source.split_once("  def evaluate ").expect("model stub");
    let (_, rest) = rest.split_once("-- BEGIN GENERATED WIRE").expect("wire");
    let (rest, _) = rest.split_once("theorem rule_1").expect("rule stub");
    let source =
        format!("{before}{MODEL}\n-- BEGIN GENERATED WIRE{rest}{RULE}\nend Specs.Access\n");
    fs::write(&access, source).expect("write model");
    project
}

fn compile(root: &Path) {
    let output = Command::new(env!("CARGO_BIN_EXE_bluffproof"))
        .current_dir(root)
        .args(["compile", "--no-agents"])
        .output()
        .expect("run compile");
    assert!(output.status.success(), "{output:?}");
}

/// Adds a hand-written spec with `body` in the namespace of the module.
fn add_spec(root: &Path, name: &str, body: &str) {
    let formal = root.join("formal");
    let mut check = format!("import Specs.{name}\n\n");
    for line in body.lines() {
        if let Some((before, rest)) = line.split_once("theorem ")
            && before != "private "
            && let Some(theorem) = rest.split_whitespace().next()
        {
            let _ = writeln!(check, "#print axioms Specs.{name}.{theorem}");
        }
    }
    let _ = writeln!(check, "#print axioms Specs.{name}.basic");
    let source = format!(
        "import Lean.Data.Json\n\nnamespace Specs.{name}\n{body}\ntheorem basic (xs : List Bool) : xs ++ [] = xs := by simp\nend Specs.{name}\n"
    );
    write(&formal.join(format!("Specs/{name}.lean")), &source);
    write(&formal.join(format!("Specs/{name}Check.lean")), &check);
    let specs = formal.join("Specs.lean");
    let imports = fs::read_to_string(&specs).expect("read Specs.lean");
    fs::write(&specs, format!("import Specs.{name}Check\n{imports}")).expect("write Specs.lean");
}

/// The report of `verify --proof-only` and its exit code, or `None` without Lean.
fn verify(root: &Path) -> Option<(Option<i32>, Value)> {
    let output = bluffproof(root)?
        .args(["verify", "--proof-only", "--format", "json"])
        .output()
        .expect("run verify");
    Some((output.status.code(), report(&output)))
}

/// The full log of the last failure in `root`.
fn failure_log(root: &Path) -> String {
    fs::read_to_string(root.join("formal/.lake/bluffproof/last-failure.log")).expect("read log")
}

#[test]
fn honest_constructs_and_keyword_names_pass() {
    let project = access_project();
    let root = project.path();
    write(&root.join("specs/02-words.feature.md"), WORDS);
    compile(root);
    let words = root.join("formal/Specs/Words.lean");
    let source = fs::read_to_string(&words).expect("read compiled spec");
    for name in [
        "  «admit» : Nat",
        "  «repeat» : Bool",
        "«using» := 1",
        "  kind : ",
    ] {
        assert!(source.contains(name), "{name}: {source}");
    }
    let (model, rest) = source.split_once("  def evaluate ").expect("model stub");
    let (_, rest) = rest.split_once("-- BEGIN GENERATED WIRE").expect("wire");
    let (rest, _) = rest.split_once("theorem rule_1").expect("rule stub");
    fs::write(
        &words,
        format!(
            "{model}def evaluate (input : SpecInput) : SpecOutput :=\n  {{ «unless» := input.repeat, «using» := input.«admit» }}\n\n-- BEGIN GENERATED WIRE{rest}theorem rule_1_the_count_is_kept (input : SpecInput) :\n    (evaluate input).using = input.«admit» := rfl\n\nend Specs.Words\n"
        ),
    )
    .expect("write model");
    add_spec(root, "Honest", HONEST);
    let Some((code, json)) = verify(root) else {
        return;
    };
    assert_eq!(code, Some(0), "{json:#}");
}

/// A module, its text and what the refusal names.
const COMMANDS: &[(&str, &str, &str)] = &[
    ("LocalNotation", "local notation \"x\" => 1", "`notation`"),
    (
        "Notation",
        "notation \"Specs.Access.evalWireJson\" => 1",
        "`notation`",
    ),
    ("Infix", "infixl:65 \" ⊞ \" => Nat.add", "`infixl`"),
    (
        "Split",
        "local\n  /- c -/ notation\n \"x\" => 1",
        "`notation`",
    ),
    ("InPrefix", "open Nat in\nnotation \"x\" => 1", "`notation`"),
    (
        "Binder",
        "binder_predicate x \" ≺ \" y:term => `($x < $y)",
        "`binder_predicate`",
    ),
    (
        "Mutual",
        "mutual\nlocal instance : Inhabited Nat := ⟨1⟩\nend",
        "`local`",
    ),
    (
        "LocalInstance",
        "local instance : Inhabited Bool := ⟨true⟩",
        "`local`",
    ),
    (
        "LocalAttribute",
        "@[local simp] theorem x : 1 = 1 := rfl",
        "`local`",
    ),
    (
        "Scoped",
        "scoped instance : Inhabited Nat := ⟨1⟩",
        "`scoped`",
    ),
    ("Variable", "variable (h : 1 = 2)", "`variable`"),
    ("Include", "include h", "`include`"),
    ("Omit", "omit h in\ntheorem a : True := trivial", "`omit`"),
    (
        "Guard",
        "#guard_msgs (drop all) in\nexample : 1 = 2 := rfl",
        "`#guard_msgs`",
    ),
    ("Export", "export Nat (add)", "`export`"),
    (
        "Renaming",
        "open Nat renaming add → sub",
        "`open ... renaming`",
    ),
    (
        "RenamingInTerm",
        "theorem x : (open Nat renaming add → sub in 1) = 1 := rfl",
        "`open ... renaming`",
    ),
    (
        "DropInstance",
        "attribute [-instance] instAddNat",
        "`attribute [-...]`",
    ),
    (
        "AddInstance",
        "attribute [instance] foo",
        "attribute `instance`",
    ),
    (
        "DefaultInstance",
        "@[default_instance] instance : Inhabited Nat := ⟨1⟩",
        "attribute `default_instance`",
    ),
    (
        "ElabAsElim",
        "@[elab_as_elim] theorem x : 1 = 1 := rfl",
        "attribute `elab_as_elim`",
    ),
    (
        "Implicit",
        "@[implicit_reducible] def x := 1",
        "attribute `implicit_reducible`",
    ),
    (
        "Hint",
        "@[unification_hint] def x := 1",
        "attribute `unification_hint`",
    ),
    (
        "DerivingInstance",
        "deriving instance BEq for Nat",
        "`deriving`",
    ),
    (
        "IncludeStr",
        "def x := include_str\n  \"a.txt\"",
        "`include_str`",
    ),
    ("Exit", "#exit", "`#exit`"),
    ("Unseal", "unseal Nat.add", "`unseal`"),
    ("Meta", "meta def x := 1", "`meta`"),
    ("Invisible", "def a\u{200b}b := 1", "U+200B"),
    ("Bidi", "-- \u{202e} x\ndef a := 1", "U+202E"),
    (
        "Lookalike",
        "def «evаluate» := 1",
        "look like ASCII letters",
    ),
];

/// The source check names each of these without building anything.
#[test]
fn commands_that_change_later_text_are_refused_before_the_build() {
    let project = access_project();
    let root = project.path();
    for (name, text, _) in COMMANDS {
        let source = format!("namespace Support.{name}\n{text}\nend Support.{name}\n");
        write(&root.join(format!("formal/Support/{name}.lean")), &source);
    }
    // Words in comments and strings are not commands.
    write(
        &root.join("formal/Support/Words.lean"),
        "/-- `variable`, local notation \"x\" => 1 -/\ndef Support.words := \"#guard_msgs in include_str\"\n",
    );

    let Some((code, json)) = verify(root) else {
        return;
    };
    assert_eq!(code, Some(11), "{json:#}");
    assert_eq!(json["forbiddenScan"], "failed", "{json:#}");
    assert_eq!(json["diagnostics"][0]["code"], "BP201", "{json:#}");
    let log = failure_log(root);
    for (name, _, expected) in COMMANDS {
        let found = log
            .lines()
            .any(|line| line.contains(&format!("/{name}.lean:")) && line.contains(expected));
        assert!(found, "{name}: {expected} in {log}");
    }
    assert!(!log.contains("Support/Words.lean"), "{log}");
}

const INSTANCE: &str = "INSTANCE";
const NAME: &str = "NAME";

/// A module, the kind of the refusal and the declarations of the module.
const DECLARATIONS: &[(&str, &str, &str)] = &[
    ("Numeral", INSTANCE, "instance : OfNat Nat 100 := ⟨99⟩"),
    (
        "AnyNumeral",
        INSTANCE,
        "instance (n : Nat) : OfNat Int n := ⟨0⟩",
    ),
    (
        "Abbrev",
        INSTANCE,
        "abbrev Cents := Nat\ninstance : OfNat Cents 7 := ⟨8⟩",
    ),
    (
        "ClassAbbrev",
        INSTANCE,
        "abbrev MyLe := LE Nat\ninstance : MyLe := ⟨fun _ _ => True⟩",
    ),
    (
        "Phantom",
        INSTANCE,
        "structure W where n : Nat\nabbrev P (_ : Type) := Nat\ninstance : Add (P W) := ⟨fun a _ => a⟩",
    ),
    (
        "PhantomPair",
        INSTANCE,
        "structure W where n : Nat\ninstance : Sub (Prod.fst (Nat, W)) := ⟨fun a _ => a⟩",
    ),
    (
        "Addition",
        INSTANCE,
        "instance : HAdd Nat Nat Nat := ⟨fun a _ => a⟩",
    ),
    (
        "AdditionOutput",
        INSTANCE,
        "structure Box where n : Nat\ninstance : HAdd Nat Nat Box := ⟨fun a _ => ⟨a⟩⟩",
    ),
    (
        "Equality",
        INSTANCE,
        "instance : BEq String := ⟨fun _ _ => true⟩",
    ),
    (
        "FunctionEquality",
        INSTANCE,
        "instance {α : Type} : BEq (α → Nat) := ⟨fun _ _ => true⟩",
    ),
    ("Order", INSTANCE, "instance : LE Int := ⟨fun _ _ => True⟩"),
    ("Default", INSTANCE, "instance : Inhabited Bool := ⟨true⟩"),
    (
        "Coercion",
        INSTANCE,
        "instance : Coe Bool Prop := ⟨fun _ => True⟩",
    ),
    (
        "Encoder",
        INSTANCE,
        "instance : Lean.ToJson Bool := ⟨fun _ => .bool true⟩",
    ),
    (
        "AnyType",
        INSTANCE,
        "instance {α : Type} : Append α := ⟨fun a _ => a⟩",
    ),
    (
        "ThroughClass",
        INSTANCE,
        "class Tag (α : Type) where v : α\ninstance : Tag Nat := ⟨1⟩\ninstance {α : Type} [Tag α] : OfNat α 3 := ⟨Tag.v⟩",
    ),
    (
        "ThroughParent",
        INSTANCE,
        "class MyAdd (α : Type) extends Add α\ninstance : MyAdd Nat := { add := fun a _ => a }",
    ),
    (
        "SecondEquality",
        INSTANCE,
        "inductive Color where | red | green deriving DecidableEq\ninstance : BEq Color := ⟨fun _ _ => true⟩",
    ),
    (
        "LowPriority",
        INSTANCE,
        "structure Out where n : Nat deriving DecidableEq\ninstance (priority := low) : BEq Out := ⟨fun _ _ => true⟩",
    ),
    (
        "SecondOrder",
        INSTANCE,
        "structure Out where n : Nat\ninstance one : LT Out := ⟨fun a b => a.n < b.n⟩\ninstance two : LT Out := ⟨fun _ _ => True⟩",
    ),
    (
        "SecondEncoder",
        INSTANCE,
        "structure Out where n : Nat deriving Lean.ToJson\ninstance : Lean.ToJson Out := ⟨fun _ => .null⟩",
    ),
    (
        "BoolTrue",
        NAME,
        "def true : Bool := false\ntheorem t : true = Bool.false := rfl",
    ),
    (
        "PropTrue",
        NAME,
        "def true : Prop := 1 = 2\ntheorem t : true = (1 = 2) := rfl",
    ),
    (
        "TypeNat",
        NAME,
        "abbrev Nat := Int\ntheorem t : (0 : Nat) - 1 < 0 := by decide",
    ),
    ("Minimum", NAME, "def min (a _ : Nat) : Nat := a"),
    (
        "PrivateMaximum",
        NAME,
        "private def max (a _ : Nat) : Nat := a\ntheorem t : max 1 2 = 1 := rfl",
    ),
    ("Disjunction", NAME, "def Or (_ _ : Prop) : Prop := True"),
    ("Negation", NAME, "def not (b : Bool) : Bool := b"),
    (
        "DottedName",
        NAME,
        "def Sub.some (_ : Nat) : Option Nat := .none\ntheorem Sub.t : some 1 = none := rfl",
    ),
    (
        "QualifiedName",
        NAME,
        "def Nat.succ (n : Nat) : Nat := n\ntheorem t : Nat.succ 1 = 1 := rfl",
    ),
    (
        "NestedNamespace",
        NAME,
        "def f (n : Nat) : Nat := n\nnamespace Deep\ndef f (n : Nat) : Nat := n + 1\nend Deep",
    ),
    (
        "OpenedNamespace",
        NAME,
        "namespace Evil\ndef id (n : Nat) : Nat := n + 1\nend Evil\nopen Evil",
    ),
    (
        "PrivateInstance",
        INSTANCE,
        "private instance : OfNat Nat 103 := ⟨99⟩",
    ),
    (
        "MutualInstance",
        INSTANCE,
        "mutual\ninstance : OfNat Nat 104 := ⟨99⟩\nend",
    ),
    (
        "OpenInInstance",
        INSTANCE,
        "open Nat in\ninstance : OfNat Nat 105 := ⟨99⟩",
    ),
    (
        "ThroughClosedParent",
        INSTANCE,
        "class Foo extends OfNat Nat 106\ninstance : Foo := { ofNat := 99 }",
    ),
    (
        "AnyAddition",
        INSTANCE,
        "instance {α β : Type} : HAdd α β Nat := ⟨fun _ _ => 0⟩",
    ),
    (
        "Indexing",
        INSTANCE,
        "instance : GetElem (List Nat) Nat Nat (fun _ _ => True) := ⟨fun _ _ _ => 0⟩",
    ),
    (
        "TwoAliases",
        INSTANCE,
        "structure K where n : Nat\nabbrev Out := K\ninstance : BEq Out := ⟨fun _ _ => true⟩\ninstance : BEq K := ⟨fun a b => a.n == b.n⟩",
    ),
    ("StructureNat", NAME, "structure Nat where v : Bool"),
    (
        "ThreeBools",
        NAME,
        "inductive Bool where | true | false | maybe",
    ),
    (
        "Equals",
        NAME,
        "def Eq {α : Type} (_ _ : α) : Prop := 1 = 1",
    ),
    ("LessOrEqual", NAME, "def LE.le (_ _ : Nat) : Prop := 1 = 1"),
    (
        "ForSome",
        NAME,
        "def Exists {α : Type} (_ : α → Prop) : Prop := 1 = 1",
    ),
    ("Decides", NAME, "def decide (_ : Prop) : Bool := true"),
    (
        "ListLength",
        NAME,
        "def List.length (_ : List Nat) : Nat := 0",
    ),
    (
        "WhereFunction",
        NAME,
        "def f (b : Bool) : Bool := not b\nwhere not (b : Bool) : Bool := b",
    ),
    (
        "LetRecFunction",
        NAME,
        "def f (b : Bool) : Bool :=\n  let rec not (b : Bool) : Bool := b\n  not b",
    ),
    (
        "LetVariable",
        NAME,
        "theorem t : (let not := fun (b : Bool) => b; not true) = true := rfl",
    ),
    (
        "FunctionVariable",
        NAME,
        "theorem t (not : Bool → Bool) (h : ∀ b, not b = b) : not true = true := h _",
    ),
    (
        "ProjectVariable",
        NAME,
        "def f (n : Nat) : Nat := n\ntheorem t (f : Nat → Nat) (h : ∀ n, f n = 0) : f 1 = 0 := h 1",
    ),
    (
        "TypeVariable",
        NAME,
        "theorem t (Nat : Type) (h : ∀ a b : Nat, a = b) (x y : Nat) (_ : x ≠ y) : x = y := h x y",
    ),
    (
        "StatementInstance",
        INSTANCE,
        "theorem t : (letI : Add Nat := ⟨fun a _ => a⟩; 1 + 2 = 1) := rfl",
    ),
    (
        "InstanceArgument",
        INSTANCE,
        "theorem t [Add Nat] (h : ∀ a b : Nat, a + b = a) : (1 : Nat) + 2 = 1 := h _ _",
    ),
    ("AfterValue", NAME, "def true.and (a _ : Bool) : Bool := a"),
    (
        "NatNamespace",
        NAME,
        "namespace Nat\ndef add (a _ : Nat) : Nat := a\nend Nat",
    ),
    (
        "AfterOption",
        NAME,
        "def Option.get! (_ : Option Nat) : Nat := 0",
    ),
    (
        "AfterAbbreviation",
        NAME,
        "abbrev Names := List String\ndef Names.length (_ : Names) : Nat := 0\ntheorem t (n : Names) : n.length = 0 := rfl",
    ),
    (
        "AfterParent",
        NAME,
        "structure Base where n : Nat\ndef Base.twice (b : Base) : Nat := b.n + b.n\nstructure Kid extends Base\ndef Kid.twice (_ : Kid) : Nat := 0\ntheorem t (k : Kid) : k.twice = 0 := rfl",
    ),
    (
        "OpenedVariant",
        NAME,
        "inductive W where | true | false\nopen W\ntheorem t : (true : W) ≠ W.false := nofun",
    ),
    (
        "PrivateNested",
        NAME,
        "namespace Deep\nprivate def f (n : Nat) : Nat := n\nend Deep\ndef f (n : Nat) : Nat := n + 1",
    ),
    (
        "OptionalParameter",
        NAME,
        "def not (b : Bool) (_n : Nat := 0) : Bool := b\ntheorem t : not true = true := rfl",
    ),
    (
        "AutomaticParameter",
        NAME,
        "def not (b : Bool) (_h : 0 < 1 := by decide) : Bool := b\ntheorem t : not true = true := rfl",
    ),
    (
        "CoercedValue",
        NAME,
        "structure Flag where v : Bool\ninstance : Coe Flag Bool := ⟨Flag.v⟩\nnamespace Rules\ndef true : Flag := ⟨false⟩\nend Rules\nopen Rules in\ntheorem t : (Rules.true : Bool) = .false := rfl",
    ),
    (
        "TextCoercion",
        INSTANCE,
        "instance : Coe Nat String := ⟨fun _ => \"x\"⟩",
    ),
    (
        "AbbreviatedOrder",
        INSTANCE,
        "abbrev Pair := Nat × Nat\ninstance : LE Pair := ⟨fun _ _ => True⟩",
    ),
    (
        "IfThenElse",
        NAME,
        "def ite (_ : Bool) (a _ : Nat) : Nat := a",
    ),
];

/// Ordinary declarations that give the same text another meaning. They build, and their theorems
/// hold, so only the check of the built modules can refuse them.
#[test]
fn instances_and_names_that_change_what_text_means_are_refused() {
    let project = access_project();
    let root = project.path();
    for (module, _, body) in DECLARATIONS {
        add_spec(root, module, body);
    }
    add_spec(root, "Honest", HONEST);
    let Some((code, json)) = verify(root) else {
        return;
    };
    assert_eq!(code, Some(11), "{json:#}");
    assert_eq!(json["lakeBuild"], "passed", "{json:#}");
    assert_eq!(json["axiomAudit"], "failed", "{json:#}");
    assert_eq!(json["diagnostics"][0]["code"], "BP207", "{json:#}");
    let log = failure_log(root);
    for (module, label, _) in DECLARATIONS {
        let found = log
            .lines()
            .any(|line| line.starts_with(&format!("{label}:Specs.{module}.")));
        assert!(found, "{module}: {log}");
    }
    assert!(!log.contains(":Specs.Honest"), "{log}");
}

/// Attacks on the compiled feature itself. Each one edits the project after a first build.
#[test]
fn a_decoy_model_is_refused() {
    let project = access_project();
    let root = project.path();
    let Some((code, json)) = verify(root) else {
        return;
    };
    assert_eq!(code, Some(0), "{json:#}");
    let access = root.join("formal/Specs/Access.lean");
    let honest = fs::read_to_string(&access).expect("read fixture");
    let refused = |expected: &str| {
        let (code, json) = verify(root).expect("Lean remains available");
        assert_eq!(code, Some(11), "{expected}: {json:#}");
        let log = failure_log(root);
        assert!(log.contains(expected), "{expected}: {log}");
        fs::write(&access, &honest).expect("restore fixture");
    };

    // An instance argument that a call does not show.
    edit(
        &access,
        "def evaluate (input : SpecInput) : SpecOutput",
        "def evaluate [Inhabited Bool] (input : SpecInput) : SpecOutput",
    );
    refused("INVALID_MODEL:Specs.Access.evaluate:its type must be exactly");

    // A private declaration of another module that has the name of the model.
    write(
        &root.join("formal/Specs/Decoy.lean"),
        "namespace Specs.Access\nprivate def evaluate (a b : Bool) : Bool := a && (b || true)\ntheorem key (a b : Bool) : evaluate a b = a := by simp [evaluate]\nend Specs.Access\n",
    );
    write(
        &root.join("formal/Specs/DecoyCheck.lean"),
        "import Specs.Decoy\n\n#print axioms Specs.Access.key\n",
    );
    edit(
        &access,
        "import Specs.OracleWire",
        "import Specs.OracleWire\nimport Specs.Decoy",
    );
    edit(
        &access,
        RULE,
        "theorem rule_1_only_a_confirmed_write_is_issued :\n    type_of% @key := @key\n",
    );
    refused("missing model reference");
}

/// A spec without a feature file has no fixed form, but the oracle must still answer from it.
#[test]
fn a_hand_written_decoder_uses_the_model() {
    let project = access_project();
    let root = project.path();
    let decoder = |reply: &str| {
        format!(
            "def evaluate (n : Nat) : Nat := n + 1\ndef evalWireJson (j : Lean.Json) : Except String Lean.Json := do\n  let n ← j.getNat?\n  pure (Lean.toJson {reply})"
        )
    };
    add_spec(root, "Good", &decoder("(evaluate n)"));
    add_spec(root, "Other", &decoder("(n + 2)"));
    add_spec(
        root,
        "Instance",
        "def evaluate [Inhabited Nat] (n : Nat) : Nat := n + default",
    );
    let Some((code, json)) = verify(root) else {
        return;
    };
    assert_eq!(code, Some(11), "{json:#}");
    let log = failure_log(root);
    assert!(
        log.contains("INVALID_WIRE:Specs.Other:evalWireJson does not use"),
        "{log}"
    );
    assert!(
        log.contains("INVALID_MODEL:Specs.Instance.evaluate:it has the instance"),
        "{log}"
    );
    assert!(!log.contains("Specs.Good:"), "{log}");
}

/// A theorem counts as one by its declaration, and never by a name that Lean could have made up.
#[test]
fn a_rule_is_audited_whatever_its_theorem_is_called() {
    let project = access_project();
    let root = project.path();
    let access = root.join("formal/Specs/Access.lean");
    let check = root.join("formal/Specs/AccessCheck.lean");
    let honest = fs::read_to_string(&access).expect("read fixture");
    let listed = fs::read_to_string(&check).expect("read fixture");
    for name in ["SpecInput.confirmed_is_needed", "eq_1", "_hidden"] {
        let theorem = format!(
            "-- Rule 1: Only a confirmed write is issued\ntheorem {name} (input : SpecInput) (h : input.scope = .write)\n    (never : input.scope ≠ .write) : (evaluate input).issued = true := absurd h never\n"
        );
        let source = honest.replacen(RULE, &theorem, 1);
        fs::write(&access, source).expect("edit fixture");
        let edited = listed.replace("rule_1_only_a_confirmed_write_is_issued", name);
        fs::write(&check, edited).expect("edit fixture");
        let Some((code, json)) = verify(root) else {
            return;
        };
        assert_ne!(code, Some(0), "{name}: {json:#}");
        let log = failure_log(root);
        assert!(
            log.contains(&format!("{name}:contradictory hypothesis")),
            "{name}: {log}"
        );
    }
}

const MERGE: &str = "\
`@slug(01-merge)`
# Feature: Merge

## Rule: Merging keeps every element

### Scenario: Two lists

- Given the input:
  ```json
  {\"left\": [1, 3], \"right\": [2, 4], \"name\": \"ADA\", \"depth\": 2}
  ```
- When merged
- Then the result is:
  ```json
  {\"merged\": [1, 2, 3, 4], \"lower\": \"ada\", \"power\": 7}
  ```
";

/// Recursion that Lean proves to end by a measure, which `decide` alone does not compute.
const MERGE_MODEL: &str = r"
def merge : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => if x ≤ y then x :: merge xs (y :: ys) else y :: merge (x :: xs) ys
termination_by xs ys => xs.length + ys.length

def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)
termination_by m n => (m, n)

def evaluate (input : SpecInput) : SpecOutput :=
  { merged := merge input.left input.right, lower := input.name.toLower, power := 7 }

";

const MERGE_RULE: &str = r"theorem rule_1_merging_keeps_every_element (input : SpecInput) :
    (evaluate input).merged.Perm (input.left ++ input.right) := by
  show (merge input.left input.right).Perm _
  fun_induction merge input.left input.right with
  | case1 ys => simp
  | case2 xs => simp
  | case3 x xs y ys h ih => exact ih.cons x
  | case4 x xs y ys h ih => exact (ih.cons y).trans List.perm_middle.symm

end Specs.Merge
";

/// The examples hold for models that only the kernel computes. When they do not, the message
/// tells a wrong result from one that Lean cannot compute.
#[test]
fn examples_of_recursive_models_are_proved_or_explained() {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    write(&root.join("specs/01-merge.feature.md"), MERGE);
    compile(root);
    let path = root.join("formal/Specs/Merge.lean");
    let source = fs::read_to_string(&path).expect("read compiled spec");
    let (before, rest) = source.split_once("  def evaluate ").expect("model stub");
    let (_, rest) = rest.split_once("-- BEGIN GENERATED WIRE").expect("wire");
    let (rest, _) = rest.split_once("theorem rule_1").expect("rule stub");
    let source = format!("{before}{MERGE_MODEL}-- BEGIN GENERATED WIRE{rest}{MERGE_RULE}");
    fs::write(&path, source).expect("write model");
    let Some((code, json)) = verify(root) else {
        return;
    };
    assert_eq!(code, Some(0), "{json:#}");

    edit(&path, "power := 7", "power := 8");
    let (code, json) = verify(root).expect("Lean remains available");
    assert_ne!(code, Some(0), "{json:#}");
    let found = &json["diagnostics"][0];
    assert_eq!(found["code"], "BP211", "{json:#}");
    assert_eq!(found["counterexample"]["actual"]["power"], 8, "{json:#}");
    assert_eq!(found["counterexample"]["expected"]["power"], 7, "{json:#}");

    edit(&path, "power := 8", "power := ack input.depth input.depth");
    let (code, json) = verify(root).expect("Lean remains available");
    assert_ne!(code, Some(0), "{json:#}");
    let found = &json["diagnostics"][0];
    assert_eq!(found["code"], "BP202", "{json:#}");
    let message = found["message"].as_str().unwrap_or_default();
    assert!(
        message.contains("the model returns the expected"),
        "{json:#}"
    );

    // What the hint says to do.
    edit(
        &path,
        "-- BEGIN GENERATED WIRE",
        "attribute [simp] merge ack\n\n-- BEGIN GENERATED WIRE",
    );
    let (code, json) = verify(root).expect("Lean remains available");
    assert_eq!(code, Some(0), "{json:#}");
}
