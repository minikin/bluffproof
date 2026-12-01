import Lean.Data.Json
import Specs.OracleWire

namespace Specs.SemverCaret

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

structure SpecInput where
  requirement : Version
  candidate : Version
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  compatible : Bool
  ordering : VersionOrder
  deriving Repr, DecidableEq, FromJson, ToJson

def compareVersions (a b : Version) : VersionOrder :=
  if a.major < b.major then .lt
  else if a.major > b.major then .gt
  else if a.minor < b.minor then .lt
  else if a.minor > b.minor then .gt
  else if a.patch < b.patch then .lt
  else if a.patch > b.patch then .gt
  else .eq

def matchesCaret (candidate req : Version) : Bool :=
  if req.major > 0 then
    candidate.major == req.major &&
      (candidate.minor > req.minor ||
        (candidate.minor == req.minor && candidate.patch ≥ req.patch))
  else if req.minor > 0 then
    candidate.major == 0 && candidate.minor == req.minor && candidate.patch ≥ req.patch
  else
    candidate.major == 0 && candidate.minor == 0 && candidate.patch == req.patch

def evaluate (input : SpecInput) : SpecOutput :=
  { compatible := matchesCaret input.candidate input.requirement
    ordering := compareVersions input.requirement input.candidate }

def evalWireJson (j : Json) : Except String Json := do
  OracleWire.checkExactKeys "payload" ["requirement", "candidate"] j
  let reqJson ← OracleWire.getObjField "payload" "requirement" j
  OracleWire.checkExactKeys "payload.requirement" ["major", "minor", "patch"] reqJson
  let candJson ← OracleWire.getObjField "payload" "candidate" j
  OracleWire.checkExactKeys "payload.candidate" ["major", "minor", "patch"] candJson
  let input ← Lean.fromJson? (α := SpecInput) j
  OracleWire.checkSafeNat "payload.requirement.major" input.requirement.major
  OracleWire.checkSafeNat "payload.requirement.minor" input.requirement.minor
  OracleWire.checkSafeNat "payload.requirement.patch" input.requirement.patch
  OracleWire.checkSafeNat "payload.candidate.major" input.candidate.major
  OracleWire.checkSafeNat "payload.candidate.minor" input.candidate.minor
  OracleWire.checkSafeNat "payload.candidate.patch" input.candidate.patch
  pure (Lean.toJson (evaluate input))

example :
    evaluate
      { requirement := { major := 1, minor := 2, patch := 3 }
        candidate := { major := 1, minor := 9, patch := 0 } } =
      { compatible := true, ordering := .lt } := by
  decide

example :
    evaluate
      { requirement := { major := 0, minor := 2, patch := 3 }
        candidate := { major := 0, minor := 3, patch := 0 } } =
      { compatible := false, ordering := .lt } := by
  decide

example :
    evaluate
      { requirement := { major := 0, minor := 0, patch := 3 }
        candidate := { major := 0, minor := 0, patch := 4 } } =
      { compatible := false, ordering := .lt } := by
  decide

theorem caret_reflexive (v : Version) : matchesCaret v v = true := by
  unfold matchesCaret
  by_cases hm : v.major > 0 <;> by_cases hn : v.minor > 0 <;> simp [hm, hn] <;> omega

theorem caret_pins_major (candidate req : Version) :
    matchesCaret candidate req = true → candidate.major = req.major := by
  unfold matchesCaret
  by_cases hm : req.major > 0 <;> by_cases hn : req.minor > 0 <;>
    simp [hm, hn, Bool.and_eq_true] <;> omega

theorem caret_zero_major_pins_minor (candidate req : Version) (h_maj : req.major = 0) :
    matchesCaret candidate req = true →
      candidate.major = 0 ∧ candidate.minor = req.minor ∧ candidate.patch ≥ req.patch := by
  unfold matchesCaret
  by_cases hn : req.minor > 0 <;> simp [h_maj, hn, Bool.and_eq_true] <;> omega

theorem caret_zero_zero_exact (candidate req : Version)
    (h_maj : req.major = 0) (h_min : req.minor = 0) :
    matchesCaret candidate req = true ↔ candidate = req := by
  cases candidate
  cases req
  simp only at h_maj h_min
  subst h_maj
  subst h_min
  unfold matchesCaret
  simp [Bool.and_eq_true, and_assoc]

end Specs.SemverCaret
