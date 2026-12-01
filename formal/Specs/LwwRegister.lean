import Lean.Data.Json
import Specs.OracleWire

namespace Specs.LwwRegister

open Lean (FromJson ToJson)

inductive LwwOpKind where
  | write
  | merge
  deriving Repr, DecidableEq, FromJson, ToJson

structure RegisterState where
  value : Nat
  timestamp : Nat
  nodeId : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure LwwOp where
  op : LwwOpKind
  value : Nat
  timestamp : Nat
  nodeId : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

inductive StepOutcome where
  | applied
  | ignored
  deriving Repr, DecidableEq, FromJson, ToJson

structure LwwStep where
  op : LwwOpKind
  outcome : StepOutcome
  state : RegisterState
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  initial : RegisterState
  operations : List LwwOp
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  finalState : RegisterState
  steps : List LwwStep
  appliedCount : Nat
  ignoredCount : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

def rankGt (a b : RegisterState) : Bool :=
  a.timestamp > b.timestamp ||
    (a.timestamp == b.timestamp &&
      (a.nodeId > b.nodeId || (a.nodeId == b.nodeId && a.value > b.value)))

def merge (a b : RegisterState) : RegisterState :=
  if rankGt b a then b else a

def step (st : RegisterState) (op : LwwOp) : RegisterState × LwwStep :=
  let cand : RegisterState := { value := op.value, timestamp := op.timestamp, nodeId := op.nodeId }
  if rankGt cand st then
    ( cand
    , { op := op.op
        outcome := StepOutcome.applied
        state := cand } )
  else
    ( st
    , { op := op.op
        outcome := StepOutcome.ignored
        state := st } )

def runSteps (st : RegisterState) : List LwwOp → RegisterState × List LwwStep
  | [] => (st, [])
  | op :: rest =>
      let (st', rec) := step st op
      let (finalSt, recs) := runSteps st' rest
      (finalSt, rec :: recs)

def countOutcome (target : StepOutcome) (recs : List LwwStep) : Nat :=
  (recs.filter (fun r => decide (r.outcome = target))).length

def evaluate (input : SpecInput) : SpecOutput :=
  let (finalSt, stepList) := runSteps input.initial input.operations
  { finalState := finalSt
    steps := stepList
    appliedCount := countOutcome StepOutcome.applied stepList
    ignoredCount := countOutcome StepOutcome.ignored stepList }

private def checkSafeNatField (ctx : String) (field : String) (j : Lean.Json) : Except String Unit := do
  let val ← OracleWire.getObjField ctx field j
  let n ← Lean.fromJson? (α := Nat) val
  OracleWire.checkSafeNat s!"{ctx}.{field}" n

private def checkRegisterStateJson (ctx : String) (j : Lean.Json) : Except String Unit := do
  OracleWire.checkExactKeys ctx ["value", "timestamp", "nodeId"] j
  checkSafeNatField ctx "value" j
  checkSafeNatField ctx "timestamp" j
  checkSafeNatField ctx "nodeId" j

def evalWireJson (j : Lean.Json) : Except String Lean.Json := do
  OracleWire.checkExactKeys "payload" ["initial", "operations"] j
  let initJson ← OracleWire.getObjField "payload" "initial" j
  checkRegisterStateJson "initial" initJson
  let opsJson ← OracleWire.getObjField "payload" "operations" j
  let opElems ← OracleWire.getArrElems "operations" opsJson
  for (item, idx) in opElems.zipIdx do
    let ctx := s!"operations[{idx}]"
    OracleWire.checkExactKeys ctx ["op", "value", "timestamp", "nodeId"] item
    OracleWire.requireStrField ctx "op" item
    let opJson ← OracleWire.getObjField ctx "op" item
    let _ ← Lean.fromJson? (α := LwwOpKind) opJson
    checkSafeNatField ctx "value" item
    checkSafeNatField ctx "timestamp" item
    checkSafeNatField ctx "nodeId" item
  let input ← Lean.fromJson? (α := SpecInput) j
  pure (Lean.toJson (evaluate input))

example :
    evaluate { initial := { value := 7, timestamp := 3, nodeId := 2 }, operations := [] } =
      { finalState := { value := 7, timestamp := 3, nodeId := 2 }
        steps := []
        appliedCount := 0
        ignoredCount := 0 } := by
  decide

example :
    evaluate
      { initial := { value := 10, timestamp := 5, nodeId := 2 }
        operations :=
          [ { op := LwwOpKind.write, value := 20, timestamp := 4, nodeId := 9 }
          , { op := LwwOpKind.write, value := 30, timestamp := 5, nodeId := 1 }
          , { op := LwwOpKind.merge, value := 40, timestamp := 5, nodeId := 4 }
          , { op := LwwOpKind.write, value := 50, timestamp := 5, nodeId := 4 }
          , { op := LwwOpKind.merge, value := 15, timestamp := 8, nodeId := 0 } ] } =
      { finalState := { value := 15, timestamp := 8, nodeId := 0 }
        steps :=
          [ { op := LwwOpKind.write, outcome := StepOutcome.ignored, state := { value := 10, timestamp := 5, nodeId := 2 } }
          , { op := LwwOpKind.write, outcome := StepOutcome.ignored, state := { value := 10, timestamp := 5, nodeId := 2 } }
          , { op := LwwOpKind.merge, outcome := StepOutcome.applied, state := { value := 40, timestamp := 5, nodeId := 4 } }
          , { op := LwwOpKind.write, outcome := StepOutcome.applied, state := { value := 50, timestamp := 5, nodeId := 4 } }
          , { op := LwwOpKind.merge, outcome := StepOutcome.applied, state := { value := 15, timestamp := 8, nodeId := 0 } } ]
        appliedCount := 3
        ignoredCount := 2 } := by
  decide

example :
    evaluate
      { initial := { value := 100, timestamp := 1, nodeId := 3 }
        operations :=
          [ { op := LwwOpKind.merge, value := 99, timestamp := 1, nodeId := 3 }
          , { op := LwwOpKind.write, value := 100, timestamp := 1, nodeId := 3 }
          , { op := LwwOpKind.write, value := 0, timestamp := 2, nodeId := 0 } ] } =
      { finalState := { value := 0, timestamp := 2, nodeId := 0 }
        steps :=
          [ { op := LwwOpKind.merge, outcome := StepOutcome.ignored, state := { value := 100, timestamp := 1, nodeId := 3 } }
          , { op := LwwOpKind.write, outcome := StepOutcome.ignored, state := { value := 100, timestamp := 1, nodeId := 3 } }
          , { op := LwwOpKind.write, outcome := StepOutcome.applied, state := { value := 0, timestamp := 2, nodeId := 0 } } ]
        appliedCount := 1
        ignoredCount := 2 } := by
  decide

example :
    evaluate
      { initial := { value := 0, timestamp := 9007199254740990, nodeId := 1 }
        operations :=
          [ { op := LwwOpKind.write, value := 9007199254740991, timestamp := 9007199254740990, nodeId := 5 }
          , { op := LwwOpKind.merge, value := 42, timestamp := 9007199254740991, nodeId := 0 }
          , { op := LwwOpKind.write, value := 99, timestamp := 9007199254740991, nodeId := 0 } ] } =
      { finalState := { value := 99, timestamp := 9007199254740991, nodeId := 0 }
        steps :=
          [ { op := LwwOpKind.write, outcome := StepOutcome.applied, state := { value := 9007199254740991, timestamp := 9007199254740990, nodeId := 5 } }
          , { op := LwwOpKind.merge, outcome := StepOutcome.applied, state := { value := 42, timestamp := 9007199254740991, nodeId := 0 } }
          , { op := LwwOpKind.write, outcome := StepOutcome.applied, state := { value := 99, timestamp := 9007199254740991, nodeId := 0 } } ]
        appliedCount := 3
        ignoredCount := 0 } := by
  decide

private theorem rankGt_iff (a b : RegisterState) :
    rankGt a b = true ↔
      (a.timestamp > b.timestamp) ∨
        (a.timestamp = b.timestamp ∧ a.nodeId > b.nodeId) ∨
        (a.timestamp = b.timestamp ∧ a.nodeId = b.nodeId ∧ a.value > b.value) := by
  simp only [rankGt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro h
    rcases h with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
  · intro h
    rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, Or.inl h2⟩
    · exact Or.inr ⟨h1, Or.inr ⟨h2, h3⟩⟩

private theorem rankGt_irrefl (a : RegisterState) : rankGt a a = false := by
  cases h : rankGt a a
  · rfl
  · rw [rankGt_iff] at h
    omega

private theorem rankGt_asym {a b : RegisterState} (h : rankGt a b = true) :
    rankGt b a = false := by
  cases h2 : rankGt b a
  · rfl
  · rw [rankGt_iff] at h h2
    omega

private theorem rankGt_trans {a b c : RegisterState}
    (hab : rankGt a b = true) (hbc : rankGt b c = true) :
    rankGt a c = true := by
  rw [rankGt_iff] at hab hbc ⊢
  omega

private theorem rankGt_trichotomy (a b : RegisterState) :
    rankGt a b = true ∨ rankGt b a = true ∨ a = b := by
  by_cases hab : rankGt a b = true
  · exact Or.inl hab
  · by_cases hba : rankGt b a = true
    · exact Or.inr (Or.inl hba)
    · right; right
      have h1 : ¬ (a.timestamp > b.timestamp ∨
          (a.timestamp = b.timestamp ∧ a.nodeId > b.nodeId) ∨
          (a.timestamp = b.timestamp ∧ a.nodeId = b.nodeId ∧ a.value > b.value)) := by
        intro h
        exact hab ((rankGt_iff a b).mpr h)
      have h2 : ¬ (b.timestamp > a.timestamp ∨
          (b.timestamp = a.timestamp ∧ b.nodeId > a.nodeId) ∨
          (b.timestamp = a.timestamp ∧ b.nodeId = a.nodeId ∧ b.value > a.value)) := by
        intro h
        exact hba ((rankGt_iff b a).mpr h)
      cases a with
      | mk va ta na =>
        cases b with
        | mk vb tb nb =>
          simp only at h1 h2
          have hts : ta = tb := by omega
          have hnid : na = nb := by omega
          have hval : va = vb := by omega
          subst hts hnid hval
          rfl

theorem merge_idempotent (a : RegisterState) :
    merge a a = a := by
  simp [merge, rankGt_irrefl]

theorem merge_commutative (a b : RegisterState) :
    merge a b = merge b a := by
  rcases rankGt_trichotomy a b with hab | hba | rfl
  · have hba := rankGt_asym hab
    simp [merge, hab, hba]
  · have hab := rankGt_asym hba
    simp [merge, hab, hba]
  · simp [merge]

theorem merge_associative (a b c : RegisterState) :
    merge (merge a b) c = merge a (merge b c) := by
  unfold merge
  by_cases hba : rankGt b a = true
  · by_cases hcb : rankGt c b = true
    · have hca := rankGt_trans hcb hba
      simp [hba, hcb, hca]
    · simp [hba, hcb]
  · have hca_iff : rankGt c a = true → rankGt c b = true := by
      intro hca
      rcases rankGt_trichotomy a b with hab | hba' | rfl
      · exact rankGt_trans hca hab
      · contradiction
      · exact hca
    by_cases hca : rankGt c a = true
    · have hcb := hca_iff hca
      simp [hba, hca, hcb]
    · by_cases hcb : rankGt c b = true
      · simp [hba, hca, hcb]
      · simp [hba, hca, hcb]

theorem merge_picks_higher_timestamp (a b : RegisterState)
    (h : a.timestamp < b.timestamp) :
    merge a b = b ∧ merge b a = b := by
  have hba : rankGt b a = true := (rankGt_iff b a).mpr (Or.inl h)
  have hab : rankGt a b = false := rankGt_asym hba
  simp [merge, hba, hab]

theorem merge_tiebreak_node_id (a b : RegisterState)
    (hts : a.timestamp = b.timestamp) (hid : a.nodeId < b.nodeId) :
    merge a b = b ∧ merge b a = b := by
  have hba : rankGt b a = true := (rankGt_iff b a).mpr (Or.inr (Or.inl ⟨hts.symm, hid⟩))
  have hab : rankGt a b = false := rankGt_asym hba
  simp [merge, hba, hab]

def SafeState (st : RegisterState) : Prop :=
  st.value ≤ OracleWire.maxSafeInt ∧
    st.timestamp ≤ OracleWire.maxSafeInt ∧
    st.nodeId ≤ OracleWire.maxSafeInt

def SafeOp (op : LwwOp) : Prop :=
  op.value ≤ OracleWire.maxSafeInt ∧
    op.timestamp ≤ OracleWire.maxSafeInt ∧
    op.nodeId ≤ OracleWire.maxSafeInt

theorem step_monotonic (st : RegisterState) (op : LwwOp)
    (hst : SafeState st) (hop : SafeOp op) :
    SafeState (step st op).1 ∧
      st.timestamp ≤ (step st op).1.timestamp ∧
      rankGt st (step st op).1 = false := by
  unfold step
  dsimp only
  by_cases hwin : rankGt { value := op.value, timestamp := op.timestamp, nodeId := op.nodeId } st = true
  · simp only [hwin, ↓reduceIte]
    have hwin' := hwin
    rw [rankGt_iff] at hwin'
    dsimp only at hwin'
    have hts : st.timestamp ≤ op.timestamp := by
      rcases hwin' with h | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    exact ⟨hop, hts, rankGt_asym hwin⟩
  · simp only [hwin]
    exact ⟨hst, Nat.le_refl _, rankGt_irrefl st⟩

private theorem countOutcome_sum (recs : List LwwStep) :
    countOutcome StepOutcome.applied recs + countOutcome StepOutcome.ignored recs = recs.length := by
  induction recs with
  | nil => rfl
  | cons r rs ih =>
    cases h : r.outcome <;> simp [countOutcome, h] at ih ⊢ <;> omega

private theorem runSteps_safe_and_mono (st : RegisterState) (ops : List LwwOp)
    (hst : SafeState st) (hops : ∀ op ∈ ops, SafeOp op) :
    SafeState (runSteps st ops).1 ∧
      st.timestamp ≤ (runSteps st ops).1.timestamp ∧
      (runSteps st ops).2.length = ops.length := by
  induction ops generalizing st with
  | nil => exact ⟨hst, Nat.le_refl _, rfl⟩
  | cons op rest ih =>
    have hop : SafeOp op := hops op (List.mem_cons_self ..)
    have hstep := step_monotonic st op hst hop
    have hrest := ih (step st op).1 hstep.1 (fun o ho => hops o (List.mem_cons_of_mem op ho))
    simp only [runSteps]
    exact ⟨hrest.1, Nat.le_trans hstep.2.1 hrest.2.1, by simp [hrest.2.2]⟩

theorem evaluate_invariants (input : SpecInput)
    (hinit : SafeState input.initial)
    (hops : ∀ op ∈ input.operations, SafeOp op) :
    SafeState (evaluate input).finalState ∧
      input.initial.timestamp ≤ (evaluate input).finalState.timestamp ∧
      (evaluate input).steps.length = input.operations.length ∧
      (evaluate input).appliedCount + (evaluate input).ignoredCount = input.operations.length := by
  have hrun := runSteps_safe_and_mono input.initial input.operations hinit hops
  refine ⟨hrun.1, hrun.2.1, hrun.2.2, ?_⟩
  simp only [evaluate]
  rw [countOutcome_sum]
  exact hrun.2.2

end Specs.LwwRegister
