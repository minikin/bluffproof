import Lean.Data.Json
import Specs.OracleWire

namespace Specs.Semver

open Lean (FromJson Json ToJson)

structure Version where
  major : Nat
  minor : Nat
  patch : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

inductive VersionOrder where
  | lt
  | eq
  | gt
  deriving Repr, DecidableEq, FromJson, ToJson

inductive BumpKind where
  | major
  | minor
  | patch
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  left : Version
  right : Version
  caretBase : Version
  bumpKind : BumpKind
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  comparison : VersionOrder
  bumpedLeft : Version
  leftMatchesCaret : Bool
  rightMatchesCaret : Bool
  bumpedMatchesCaret : Bool
  deriving Repr, DecidableEq, FromJson, ToJson

def versionSafe (v : Version) : Prop :=
  v.major ≤ OracleWire.maxSafeInt ∧
    v.minor ≤ OracleWire.maxSafeInt ∧
    v.patch ≤ OracleWire.maxSafeInt

def compareVersions (a b : Version) : VersionOrder :=
  if a.major < b.major then VersionOrder.lt
  else if b.major < a.major then VersionOrder.gt
  else if a.minor < b.minor then VersionOrder.lt
  else if b.minor < a.minor then VersionOrder.gt
  else if a.patch < b.patch then VersionOrder.lt
  else if b.patch < a.patch then VersionOrder.gt
  else VersionOrder.eq

def satInc (n : Nat) : Nat :=
  if n < OracleWire.maxSafeInt then n + 1 else OracleWire.maxSafeInt

def bumpVersion (v : Version) (kind : BumpKind) : Version :=
  match kind with
  | BumpKind.major => { major := satInc v.major, minor := 0, patch := 0 }
  | BumpKind.minor => { major := v.major, minor := satInc v.minor, patch := 0 }
  | BumpKind.patch => { major := v.major, minor := v.minor, patch := satInc v.patch }

def caretUpper (base : Version) : Version :=
  if 0 < base.major then
    { major := base.major + 1, minor := 0, patch := 0 }
  else if 0 < base.minor then
    { major := 0, minor := base.minor + 1, patch := 0 }
  else
    { major := 0, minor := 0, patch := base.patch + 1 }

def matchesCaret (v base : Version) : Bool :=
  if base.major > 0 then
    v.major == base.major &&
      (v.minor > base.minor || (v.minor == base.minor && v.patch >= base.patch))
  else if base.minor > 0 then
    v.major == 0 && v.minor == base.minor && v.patch >= base.patch
  else
    v.major == 0 && v.minor == 0 && v.patch == base.patch

def evaluate (input : SpecInput) : SpecOutput :=
  let bumped := bumpVersion input.left input.bumpKind
  { comparison := compareVersions input.left input.right
    bumpedLeft := bumped
    leftMatchesCaret := matchesCaret input.left input.caretBase
    rightMatchesCaret := matchesCaret input.right input.caretBase
    bumpedMatchesCaret := matchesCaret bumped input.caretBase }

private def validateVersionJson (ctx : String) (j : Json) : Except String Unit :=
  OracleWire.checkExactKeys ctx ["major", "minor", "patch"] j

private def checkSafeVersion (ctx : String) (v : Version) : Except String Unit := do
  OracleWire.checkSafeNat s!"{ctx}.major" v.major
  OracleWire.checkSafeNat s!"{ctx}.minor" v.minor
  OracleWire.checkSafeNat s!"{ctx}.patch" v.patch

def evalWireJson (j : Json) : Except String Json := do
  OracleWire.checkExactKeys "payload" ["left", "right", "caretBase", "bumpKind"] j
  OracleWire.requireStrField "payload" "bumpKind" j
  let leftJson ← OracleWire.getObjField "payload" "left" j
  let rightJson ← OracleWire.getObjField "payload" "right" j
  let caretJson ← OracleWire.getObjField "payload" "caretBase" j
  validateVersionJson "left" leftJson
  validateVersionJson "right" rightJson
  validateVersionJson "caretBase" caretJson
  let input ← Lean.fromJson? (α := SpecInput) j
  checkSafeVersion "left" input.left
  checkSafeVersion "right" input.right
  checkSafeVersion "caretBase" input.caretBase
  pure (Lean.toJson (evaluate input))

example :
    evaluate
      { left := { major := 1, minor := 2, patch := 3 }
        right := { major := 1, minor := 5, patch := 0 }
        caretBase := { major := 1, minor := 2, patch := 0 }
        bumpKind := BumpKind.major } =
      { comparison := VersionOrder.lt
        bumpedLeft := { major := 2, minor := 0, patch := 0 }
        leftMatchesCaret := true
        rightMatchesCaret := true
        bumpedMatchesCaret := false } := by
  decide

example :
    evaluate
      { left := { major := 0, minor := 2, patch := 5 }
        right := { major := 0, minor := 2, patch := 3 }
        caretBase := { major := 0, minor := 2, patch := 0 }
        bumpKind := BumpKind.minor } =
      { comparison := VersionOrder.gt
        bumpedLeft := { major := 0, minor := 3, patch := 0 }
        leftMatchesCaret := true
        rightMatchesCaret := true
        bumpedMatchesCaret := false } := by
  decide

example :
    evaluate
      { left := { major := 0, minor := 0, patch := 3 }
        right := { major := 0, minor := 0, patch := 3 }
        caretBase := { major := 0, minor := 0, patch := 3 }
        bumpKind := BumpKind.patch } =
      { comparison := VersionOrder.eq
        bumpedLeft := { major := 0, minor := 0, patch := 4 }
        leftMatchesCaret := true
        rightMatchesCaret := true
        bumpedMatchesCaret := false } := by
  decide

example :
    evaluate
      { left := { major := 9007199254740991, minor := 4, patch := 7 }
        right := { major := 9007199254740991, minor := 4, patch := 8 }
        caretBase := { major := 9007199254740991, minor := 0, patch := 0 }
        bumpKind := BumpKind.major } =
      { comparison := VersionOrder.lt
        bumpedLeft := { major := 9007199254740991, minor := 0, patch := 0 }
        leftMatchesCaret := true
        rightMatchesCaret := true
        bumpedMatchesCaret := true } := by
  decide

private theorem compareVersions_lt_iff (a b : Version) :
    compareVersions a b = VersionOrder.lt ↔
      (a.major < b.major ∨
        (a.major = b.major ∧ a.minor < b.minor) ∨
        (a.major = b.major ∧ a.minor = b.minor ∧ a.patch < b.patch)) := by
  rcases a with ⟨am, an, ap⟩
  rcases b with ⟨bm, bn, bp⟩
  unfold compareVersions
  dsimp only
  by_cases h1 : am < bm
  · simp [h1]
  · by_cases h2 : bm < am
    · simp [h1, h2]; omega
    · by_cases h3 : an < bn
      · simp [h1, h2, h3]; omega
      · by_cases h4 : bn < an
        · simp [h1, h2, h3, h4]; omega
        · by_cases h5 : ap < bp
          · simp [h1, h2, h3, h4, h5]; omega
          · by_cases h6 : bp < ap <;> simp [h1, h2, h3, h4, h5, h6] <;> omega

private theorem compareVersions_gt_iff (a b : Version) :
    compareVersions a b = VersionOrder.gt ↔
      (b.major < a.major ∨
        (a.major = b.major ∧ b.minor < a.minor) ∨
        (a.major = b.major ∧ a.minor = b.minor ∧ b.patch < a.patch)) := by
  rcases a with ⟨am, an, ap⟩
  rcases b with ⟨bm, bn, bp⟩
  unfold compareVersions
  dsimp only
  by_cases h1 : am < bm
  · simp [h1]; omega
  · by_cases h2 : bm < am
    · simp [h1, h2]
    · by_cases h3 : an < bn
      · simp [h1, h2, h3]; omega
      · by_cases h4 : bn < an
        · simp [h1, h2, h3, h4]; omega
        · by_cases h5 : ap < bp
          · simp [h1, h2, h3, h4, h5]; omega
          · by_cases h6 : bp < ap <;> simp [h1, h2, h3, h4, h5, h6] <;> omega

theorem compareVersions_refl (v : Version) :
    compareVersions v v = VersionOrder.eq := by
  simp [compareVersions]

theorem compareVersions_eq_iff (a b : Version) :
    compareVersions a b = VersionOrder.eq ↔ a = b := by
  rcases a with ⟨am, an, ap⟩
  rcases b with ⟨bm, bn, bp⟩
  unfold compareVersions
  dsimp only
  by_cases h1 : am < bm
  · simp [h1]; omega
  · by_cases h2 : bm < am
    · simp [h1, h2]; omega
    · by_cases h3 : an < bn
      · simp [h1, h2, h3]; omega
      · by_cases h4 : bn < an
        · simp [h1, h2, h3, h4]; omega
        · by_cases h5 : ap < bp
          · simp [h1, h2, h3, h4, h5]; omega
          · by_cases h6 : bp < ap <;> simp [h1, h2, h3, h4, h5, h6] <;> omega

theorem compareVersions_lt_iff_gt (a b : Version) :
    compareVersions a b = VersionOrder.lt ↔ compareVersions b a = VersionOrder.gt := by
  rw [compareVersions_lt_iff, compareVersions_gt_iff]
  omega

theorem compareVersions_trans_lt (a b c : Version)
    (hab : compareVersions a b = VersionOrder.lt)
    (hbc : compareVersions b c = VersionOrder.lt) :
    compareVersions a c = VersionOrder.lt := by
  rw [compareVersions_lt_iff] at hab hbc ⊢
  omega

theorem bumpVersion_bounded (v : Version) (kind : BumpKind) (hv : versionSafe v) :
    versionSafe (bumpVersion v kind) := by
  rcases hv with ⟨hm, hmin, hp⟩
  cases kind <;> simp [bumpVersion, satInc, versionSafe] <;> split <;> omega

theorem bumpVersion_strict_lt (v : Version) (kind : BumpKind)
    (hroom : match kind with
      | BumpKind.major => v.major < OracleWire.maxSafeInt
      | BumpKind.minor => v.minor < OracleWire.maxSafeInt
      | BumpKind.patch => v.patch < OracleWire.maxSafeInt) :
    compareVersions v (bumpVersion v kind) = VersionOrder.lt := by
  cases kind <;> simp [bumpVersion, satInc, compareVersions] at hroom ⊢ <;>
    simp [hroom] <;> omega

theorem bumpVersion_major_eq (v : Version) :
    bumpVersion v BumpKind.major = { major := satInc v.major, minor := 0, patch := 0 } :=
  rfl

theorem bumpVersion_minor_eq (v : Version) :
    bumpVersion v BumpKind.minor = { major := v.major, minor := satInc v.minor, patch := 0 } :=
  rfl

theorem bumpVersion_patch_eq (v : Version) :
    bumpVersion v BumpKind.patch = { major := v.major, minor := v.minor, patch := satInc v.patch } :=
  rfl

theorem matchesCaret_refl (v : Version) :
    matchesCaret v v = true := by
  by_cases hmaj : 0 < v.major <;> by_cases hmin : 0 < v.minor <;>
    simp [matchesCaret, hmaj, hmin] <;> omega

theorem matchesCaret_zero_zero_iff (v base : Version)
    (hmaj : base.major = 0) (hmin : base.minor = 0) :
    matchesCaret v base = true ↔ v = base := by
  cases v
  cases base
  simp only at hmaj hmin
  subst hmaj hmin
  simp [matchesCaret]
  omega

theorem matchesCaret_iff_bounds (v base : Version) :
    matchesCaret v base = true ↔
      (compareVersions v base ≠ VersionOrder.lt ∧
        compareVersions v (caretUpper base) = VersionOrder.lt) := by
  rw [ne_eq, compareVersions_lt_iff, compareVersions_lt_iff]
  unfold matchesCaret caretUpper
  by_cases hmaj : 0 < base.major <;> by_cases hmin : 0 < base.minor <;>
    simp [hmaj, hmin] <;> omega

theorem evaluate_eq (input : SpecInput) :
    evaluate input =
      { comparison := compareVersions input.left input.right
        bumpedLeft := bumpVersion input.left input.bumpKind
        leftMatchesCaret := matchesCaret input.left input.caretBase
        rightMatchesCaret := matchesCaret input.right input.caretBase
        bumpedMatchesCaret := matchesCaret (bumpVersion input.left input.bumpKind) input.caretBase } :=
  rfl

end Specs.Semver
