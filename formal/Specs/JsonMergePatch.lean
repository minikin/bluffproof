import Lean.Data.Json
import Specs.OracleWire

namespace Specs.JsonMergePatch

open Lean (FromJson ToJson)

inductive ValueKind where
  | uint
  | str
  | bool
  deriving Repr, DecidableEq, FromJson, ToJson

structure MapEntry where
  key : String
  kind : ValueKind
  uintVal : Nat
  strVal : String
  boolVal : Bool
  deriving Repr, DecidableEq, FromJson, ToJson

inductive PatchOp where
  | setUint
  | setStr
  | setBool
  | deleteNull
  deriving Repr, DecidableEq, FromJson, ToJson

structure PatchEntry where
  key : String
  op : PatchOp
  uintVal : Nat
  strVal : String
  boolVal : Bool
  deriving Repr, DecidableEq, FromJson, ToJson

inductive PatchOutcome where
  | added
  | updated
  | removed
  | noopDelete
  deriving Repr, DecidableEq, FromJson, ToJson

structure PatchTrace where
  key : String
  op : PatchOp
  outcome : PatchOutcome
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  target : List MapEntry
  patch : List PatchEntry
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  initialEntryCount : Nat
  finalEntries : List MapEntry
  finalEntryCount : Nat
  traces : List PatchTrace
  addedCount : Nat
  updatedCount : Nat
  removedCount : Nat
  noopDeleteCount : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

def SortedKeys (m : List MapEntry) : Prop :=
  m.Pairwise (fun a b => a.key < b.key)

def normalizeEntry (e : MapEntry) : MapEntry :=
  match e.kind with
  | .uint => { key := e.key, kind := .uint, uintVal := e.uintVal, strVal := "", boolVal := false }
  | .str => { key := e.key, kind := .str, uintVal := 0, strVal := e.strVal, boolVal := false }
  | .bool => { key := e.key, kind := .bool, uintVal := 0, strVal := "", boolVal := e.boolVal }

def patchToEntry (p : PatchEntry) : MapEntry :=
  match p.op with
  | .setUint => { key := p.key, kind := .uint, uintVal := p.uintVal, strVal := "", boolVal := false }
  | .setStr => { key := p.key, kind := .str, uintVal := 0, strVal := p.strVal, boolVal := false }
  | .setBool => { key := p.key, kind := .bool, uintVal := 0, strVal := "", boolVal := p.boolVal }
  | .deleteNull => { key := p.key, kind := .uint, uintVal := 0, strVal := "", boolVal := false }

def upsertSorted (entry : MapEntry) : List MapEntry → List MapEntry × Bool
  | [] => ([entry], true)
  | head :: tail =>
      if entry.key < head.key then
        (entry :: head :: tail, true)
      else if entry.key == head.key then
        (entry :: tail, false)
      else
        let (tail', wasAdded) := upsertSorted entry tail
        (head :: tail', wasAdded)

def deleteSorted (key : String) : List MapEntry → List MapEntry × Bool
  | [] => ([], false)
  | head :: tail =>
      if key < head.key then
        (head :: tail, false)
      else if key == head.key then
        (tail, true)
      else
        let (tail', wasRemoved) := deleteSorted key tail
        (head :: tail', wasRemoved)

def lookupEntry (key : String) : List MapEntry → Option MapEntry
  | [] => none
  | head :: tail =>
      if head.key == key then some head else lookupEntry key tail

def initMap (entries : List MapEntry) : List MapEntry :=
  entries.foldl (fun acc e => (upsertSorted (normalizeEntry e) acc).1) []

def step (m : List MapEntry) (p : PatchEntry) : List MapEntry × PatchTrace :=
  match p.op with
  | .deleteNull =>
      let (m', wasRemoved) := deleteSorted p.key m
      let outcome := if wasRemoved then PatchOutcome.removed else PatchOutcome.noopDelete
      (m', { key := p.key, op := p.op, outcome := outcome })
  | .setUint | .setStr | .setBool =>
      let (m', wasAdded) := upsertSorted (patchToEntry p) m
      let outcome := if wasAdded then PatchOutcome.added else PatchOutcome.updated
      (m', { key := p.key, op := p.op, outcome := outcome })

def runPatch (m : List MapEntry) : List PatchEntry → List MapEntry × List PatchTrace
  | [] => (m, [])
  | p :: ps =>
      let (m', tr) := step m p
      let (finalM, trs) := runPatch m' ps
      (finalM, tr :: trs)

def countOutcome (target : PatchOutcome) (traces : List PatchTrace) : Nat :=
  (traces.filter (fun tr => decide (tr.outcome = target))).length

def evaluate (input : SpecInput) : SpecOutput :=
  let initial := initMap input.target
  let (finalEntries, traces) := runPatch initial input.patch
  { initialEntryCount := initial.length
    finalEntries := finalEntries
    finalEntryCount := finalEntries.length
    traces := traces
    addedCount := countOutcome PatchOutcome.added traces
    updatedCount := countOutcome PatchOutcome.updated traces
    removedCount := countOutcome PatchOutcome.removed traces
    noopDeleteCount := countOutcome PatchOutcome.noopDelete traces }

def evalWireJson (j : Lean.Json) : Except String Lean.Json := do
  OracleWire.checkExactKeys "payload" ["target", "patch"] j
  let targetJson ← OracleWire.getObjField "payload" "target" j
  let targetElems ← OracleWire.getArrElems "payload.target" targetJson
  for (itemJson, idx) in targetElems.zipIdx do
    let ctx := s!"target[{idx}]"
    OracleWire.checkExactKeys ctx ["key", "kind", "uintVal", "strVal", "boolVal"] itemJson
    OracleWire.requireStrField ctx "kind" itemJson
    let uintJson ← OracleWire.getObjField ctx "uintVal" itemJson
    let uintVal ← Lean.fromJson? (α := Nat) uintJson
    OracleWire.checkSafeNat s!"{ctx}.uintVal" uintVal
  let patchJson ← OracleWire.getObjField "payload" "patch" j
  let patchElems ← OracleWire.getArrElems "payload.patch" patchJson
  for (itemJson, idx) in patchElems.zipIdx do
    let ctx := s!"patch[{idx}]"
    OracleWire.checkExactKeys ctx ["key", "op", "uintVal", "strVal", "boolVal"] itemJson
    OracleWire.requireStrField ctx "op" itemJson
    let uintJson ← OracleWire.getObjField ctx "uintVal" itemJson
    let uintVal ← Lean.fromJson? (α := Nat) uintJson
    OracleWire.checkSafeNat s!"{ctx}.uintVal" uintVal
  let input ← Lean.fromJson? (α := SpecInput) j
  pure (Lean.toJson (evaluate input))

example :
    evaluate
      { target :=
          [ { key := "b", kind := .str, uintVal := 0, strVal := "old", boolVal := false }
          , { key := "a", kind := .uint, uintVal := 1, strVal := "", boolVal := false } ]
        patch :=
          [ { key := "b", op := .setStr, uintVal := 0, strVal := "new", boolVal := false }
          , { key := "a", op := .deleteNull, uintVal := 0, strVal := "", boolVal := false }
          , { key := "c", op := .setBool, uintVal := 0, strVal := "", boolVal := true } ] } =
      { initialEntryCount := 2
        finalEntries :=
          [ { key := "b", kind := .str, uintVal := 0, strVal := "new", boolVal := false }
          , { key := "c", kind := .bool, uintVal := 0, strVal := "", boolVal := true } ]
        finalEntryCount := 2
        traces :=
          [ { key := "b", op := .setStr, outcome := .updated }
          , { key := "a", op := .deleteNull, outcome := .removed }
          , { key := "c", op := .setBool, outcome := .added } ]
        addedCount := 1
        updatedCount := 1
        removedCount := 1
        noopDeleteCount := 0 } := by
  decide

example :
    evaluate
      { target :=
          [ { key := "z", kind := .uint, uintVal := 7, strVal := "noise", boolVal := true }
          , { key := "z", kind := .uint, uintVal := 9, strVal := "", boolVal := false } ]
        patch :=
          [ { key := "missing", op := .deleteNull, uintVal := 0, strVal := "", boolVal := false }
          , { key := "a", op := .setUint, uintVal := 9007199254740991, strVal := "", boolVal := false }
          , { key := "a", op := .deleteNull, uintVal := 0, strVal := "", boolVal := false } ] } =
      { initialEntryCount := 1
        finalEntries :=
          [ { key := "z", kind := .uint, uintVal := 9, strVal := "", boolVal := false } ]
        finalEntryCount := 1
        traces :=
          [ { key := "missing", op := .deleteNull, outcome := .noopDelete }
          , { key := "a", op := .setUint, outcome := .added }
          , { key := "a", op := .deleteNull, outcome := .removed } ]
        addedCount := 1
        updatedCount := 0
        removedCount := 1
        noopDeleteCount := 1 } := by
  decide

private theorem string_gt_of_not_lt_ne (a b : String) (h1 : ¬ a < b) (h2 : a ≠ b) : b < a :=
  Std.lt_of_le_of_ne (Std.not_lt.mp h1) (Ne.symm h2)

private theorem ne_of_string_lt {a b : String} (h : a < b) : b ≠ a :=
  fun heq => Std.lt_irrefl (heq ▸ h)

private theorem upsertSorted_mem (e : MapEntry) (m : List MapEntry) :
    ∀ x ∈ (upsertSorted e m).1, x = e ∨ x ∈ m := by
  induction m with
  | nil =>
      intro x hx
      simp [upsertSorted] at hx
      exact Or.inl hx
  | cons head tail ih =>
      intro x hx
      unfold upsertSorted at hx
      split at hx
      · simp at hx
        rcases hx with rfl | rfl | htail
        · exact Or.inl rfl
        · exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem _ htail)
      · split at hx
        · simp at hx
          rcases hx with rfl | htail
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ htail)
        · dsimp only at hx
          simp at hx
          rcases hx with rfl | htail
          · exact Or.inr List.mem_cons_self
          · rcases ih x htail with rfl | hmem
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem _ hmem)

private theorem upsertSorted_preserves_sorted (e : MapEntry) (m : List MapEntry)
    (hm : SortedKeys m) : SortedKeys (upsertSorted e m).1 := by
  induction m with
  | nil =>
      simp [SortedKeys, upsertSorted]
  | cons head tail ih =>
      cases hm with
      | cons hhead htail =>
          unfold upsertSorted
          split
          · rename_i hlt
            refine List.Pairwise.cons ?_ (List.Pairwise.cons hhead htail)
            intro y hy
            simp at hy
            rcases hy with rfl | hy_tail
            · exact hlt
            · exact Std.lt_trans hlt (hhead y hy_tail)
          · rename_i hnlt
            split
            · rename_i heq
              have heq' : e.key = head.key := beq_iff_eq.mp heq
              refine List.Pairwise.cons ?_ htail
              intro y hy
              rw [heq']
              exact hhead y hy
            · rename_i hne_beq
              have hne : e.key ≠ head.key := fun h => hne_beq (beq_iff_eq.mpr h)
              have hgt : head.key < e.key := string_gt_of_not_lt_ne e.key head.key hnlt hne
              dsimp only
              refine List.Pairwise.cons ?_ (ih htail)
              intro y hy
              rcases upsertSorted_mem e tail y hy with rfl | hy_tail
              · exact hgt
              · exact hhead y hy_tail

private theorem deleteSorted_mem (k : String) (m : List MapEntry) :
    ∀ x ∈ (deleteSorted k m).1, x ∈ m := by
  induction m with
  | nil =>
      intro x hx
      simp [deleteSorted] at hx
  | cons head tail ih =>
      intro x hx
      unfold deleteSorted at hx
      split at hx
      · exact hx
      · split at hx
        · exact List.mem_cons_of_mem _ hx
        · dsimp only at hx
          simp at hx
          rcases hx with rfl | htail
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih x htail)

private theorem deleteSorted_preserves_sorted (k : String) (m : List MapEntry)
    (hm : SortedKeys m) : SortedKeys (deleteSorted k m).1 := by
  induction m with
  | nil =>
      simp [SortedKeys, deleteSorted]
  | cons head tail ih =>
      cases hm with
      | cons hhead htail =>
          unfold deleteSorted
          split
          · exact List.Pairwise.cons hhead htail
          · split
            · exact htail
            · dsimp only
              refine List.Pairwise.cons ?_ (ih htail)
              intro y hy
              exact hhead y (deleteSorted_mem k tail y hy)

private theorem foldl_upsert_sorted (entries : List MapEntry) (acc : List MapEntry)
    (hacc : SortedKeys acc) :
    SortedKeys (entries.foldl (fun m e => (upsertSorted (normalizeEntry e) m).1) acc) := by
  induction entries generalizing acc with
  | nil => exact hacc
  | cons e es ih =>
      exact ih (upsertSorted (normalizeEntry e) acc).1 (upsertSorted_preserves_sorted _ acc hacc)

private theorem step_preserves_sorted (m : List MapEntry) (p : PatchEntry)
    (hm : SortedKeys m) : SortedKeys (step m p).1 := by
  unfold step
  cases p.op
  · exact upsertSorted_preserves_sorted _ m hm
  · exact upsertSorted_preserves_sorted _ m hm
  · exact upsertSorted_preserves_sorted _ m hm
  · exact deleteSorted_preserves_sorted _ m hm

private theorem runPatch_preserves_sorted (m : List MapEntry) (ps : List PatchEntry)
    (hm : SortedKeys m) : SortedKeys (runPatch m ps).1 := by
  induction ps generalizing m with
  | nil => exact hm
  | cons p ps ih =>
      exact ih (step m p).1 (step_preserves_sorted m p hm)

theorem initMap_empty :
    initMap [] = [] := by
  rfl

theorem initMap_sorted_distinct (entries : List MapEntry) :
    SortedKeys (initMap entries) := by
  exact foldl_upsert_sorted entries [] List.Pairwise.nil

theorem evaluate_sorted_distinct (input : SpecInput) :
    SortedKeys (evaluate input).finalEntries := by
  unfold evaluate
  exact runPatch_preserves_sorted (initMap input.target) input.patch (initMap_sorted_distinct input.target)

private theorem deleteSorted_removes (k : String) (m : List MapEntry) (hm : SortedKeys m) :
    ∀ e ∈ (deleteSorted k m).1, e.key ≠ k := by
  induction m with
  | nil =>
      intro e he
      simp [deleteSorted] at he
  | cons head tail ih =>
      cases hm with
      | cons hhead htail =>
          intro e he
          unfold deleteSorted at he
          split at he
          · rename_i hlt
            simp at he
            rcases he with rfl | he_tail
            · exact ne_of_string_lt hlt
            · exact ne_of_string_lt (Std.lt_trans hlt (hhead e he_tail))
          · split at he
            · rename_i heq
              have heq' : k = head.key := beq_iff_eq.mp heq
              rw [heq']
              exact ne_of_string_lt (hhead e he)
            · rename_i hne_beq
              have hne : k ≠ head.key := fun h => hne_beq (beq_iff_eq.mpr h)
              dsimp only at he
              simp at he
              rcases he with rfl | he_tail
              · exact Ne.symm hne
              · exact ih htail e he_tail

theorem step_deleteNull_removes (m : List MapEntry) (hm : SortedKeys m) (p : PatchEntry)
    (hop : p.op = PatchOp.deleteNull) :
    ∀ e ∈ (step m p).1, e.key ≠ p.key := by
  simp [step, hop]
  exact deleteSorted_removes p.key m hm

private theorem upsertSorted_lookup (entry : MapEntry) (m : List MapEntry) :
    lookupEntry entry.key (upsertSorted entry m).1 = some entry := by
  induction m with
  | nil =>
      simp [upsertSorted, lookupEntry]
  | cons head tail ih =>
      unfold upsertSorted
      split
      · simp [lookupEntry]
      · rename_i hnlt
        split
        · simp [lookupEntry]
        · rename_i hne_beq
          have hne : entry.key ≠ head.key := fun h => hne_beq (beq_iff_eq.mpr h)
          dsimp only
          have hhead_ne : (head.key == entry.key) = false := beq_false_of_ne (Ne.symm hne)
          simp [lookupEntry, hhead_ne, ih]

theorem step_set_lookup (m : List MapEntry) (p : PatchEntry) (hnotdel : p.op ≠ PatchOp.deleteNull) :
    lookupEntry p.key (step m p).1 = some (patchToEntry p) := by
  cases hop : p.op with
  | deleteNull => exact absurd hop hnotdel
  | setUint =>
      simpa [step, hop, patchToEntry] using upsertSorted_lookup (patchToEntry p) m
  | setStr =>
      simpa [step, hop, patchToEntry] using upsertSorted_lookup (patchToEntry p) m
  | setBool =>
      simpa [step, hop, patchToEntry] using upsertSorted_lookup (patchToEntry p) m

private theorem step_trace_key (m : List MapEntry) (p : PatchEntry) :
    (step m p).2.key = p.key := by
  unfold step
  cases p.op <;> rfl

private theorem runPatch_map_key (m : List MapEntry) (ps : List PatchEntry) :
    (runPatch m ps).2.map PatchTrace.key = ps.map PatchEntry.key := by
  induction ps generalizing m with
  | nil => rfl
  | cons p ps ih =>
      simp [runPatch, step_trace_key, ih]

private theorem countOutcome_sum (traces : List PatchTrace) :
    countOutcome PatchOutcome.added traces + countOutcome PatchOutcome.updated traces +
        countOutcome PatchOutcome.removed traces + countOutcome PatchOutcome.noopDelete traces =
      traces.length := by
  induction traces with
  | nil => rfl
  | cons tr ts ih =>
      cases h : tr.outcome <;> simp [countOutcome, h] at ih ⊢ <;> omega

theorem evaluate_trace_accounting (input : SpecInput) :
    (evaluate input).traces.map PatchTrace.key = input.patch.map PatchEntry.key ∧
      (evaluate input).addedCount + (evaluate input).updatedCount +
          (evaluate input).removedCount + (evaluate input).noopDeleteCount =
        input.patch.length := by
  have hmap :
      (evaluate input).traces.map PatchTrace.key = input.patch.map PatchEntry.key := by
    simpa [evaluate] using runPatch_map_key (initMap input.target) input.patch
  have hlen : (evaluate input).traces.length = input.patch.length := by
    have h := congrArg List.length hmap
    simpa using h
  refine ⟨hmap, ?_⟩
  simpa [evaluate, ← hlen] using countOutcome_sum (evaluate input).traces

private theorem upsertSorted_length (e : MapEntry) (m : List MapEntry) :
    (upsertSorted e m).1.length + (if (upsertSorted e m).2 then 0 else 1) = m.length + 1 := by
  induction m with
  | nil => simp [upsertSorted]
  | cons head tail ih =>
      unfold upsertSorted
      split
      · simp
      · split
        · simp
        · dsimp only
          simp only [List.length_cons]
          omega

private theorem deleteSorted_length (k : String) (m : List MapEntry) :
    (deleteSorted k m).1.length + (if (deleteSorted k m).2 then 1 else 0) = m.length := by
  induction m with
  | nil => simp [deleteSorted]
  | cons head tail ih =>
      unfold deleteSorted
      split
      · simp
      · split
        · simp
        · dsimp only
          simp only [List.length_cons]
          omega

private theorem step_length_balance (m : List MapEntry) (p : PatchEntry) :
    m.length + (if (step m p).2.outcome = PatchOutcome.added then 1 else 0) =
      (step m p).1.length + (if (step m p).2.outcome = PatchOutcome.removed then 1 else 0) := by
  unfold step
  cases p.op
  · have h := upsertSorted_length (patchToEntry p) m
    dsimp only
    by_cases hadd : (upsertSorted (patchToEntry p) m).2 = true <;> simp [hadd] at h ⊢ <;> omega
  · have h := upsertSorted_length (patchToEntry p) m
    dsimp only
    by_cases hadd : (upsertSorted (patchToEntry p) m).2 = true <;> simp [hadd] at h ⊢ <;> omega
  · have h := upsertSorted_length (patchToEntry p) m
    dsimp only
    by_cases hadd : (upsertSorted (patchToEntry p) m).2 = true <;> simp [hadd] at h ⊢ <;> omega
  · have h := deleteSorted_length p.key m
    dsimp only
    by_cases hrem : (deleteSorted p.key m).2 = true <;> simp [hrem] at h ⊢ <;> omega

private theorem runPatch_length_balance (m : List MapEntry) (ps : List PatchEntry) :
    m.length + countOutcome PatchOutcome.added (runPatch m ps).2 =
      (runPatch m ps).1.length + countOutcome PatchOutcome.removed (runPatch m ps).2 := by
  induction ps generalizing m with
  | nil => simp [runPatch, countOutcome]
  | cons p ps ih =>
      have hstep := step_length_balance m p
      have hih := ih (step m p).1
      simp only [runPatch]
      cases ho : (step m p).2.outcome <;>
        simp [countOutcome, ho] at hstep hih ⊢ <;> omega

theorem evaluate_entry_count_conservation (input : SpecInput) :
    (evaluate input).initialEntryCount + (evaluate input).addedCount =
      (evaluate input).finalEntryCount + (evaluate input).removedCount := by
  simpa [evaluate] using runPatch_length_balance (initMap input.target) input.patch

end Specs.JsonMergePatch
