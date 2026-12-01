import Lean.Data.Json
import Specs.OracleWire

namespace Specs.DoubleEntryLedger

open Lean (FromJson ToJson)

inductive TransferStatus where
  | applied
  | outOfBounds
  | selfTransfer
  | insufficientBalance
  | balanceOverflow
  deriving Repr, DecidableEq, FromJson, ToJson

structure Transfer where
  fromIdx : Nat
  toIdx : Nat
  amount : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure TransferStep where
  fromIdx : Nat
  toIdx : Nat
  amount : Nat
  status : TransferStatus
  applied : Bool
  balances : List Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  initialBalances : List Nat
  transfers : List Transfer
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  accountCount : Nat
  finalBalances : List Nat
  initialTotal : Nat
  finalTotal : Nat
  steps : List TransferStep
  appliedCount : Nat
  rejectedCount : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

def getAt : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getAt xs k

def setAt : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, k + 1, v => x :: setAt xs k v

def rawSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + rawSum xs

def clampedTotal (balances : List Nat) : Nat :=
  Nat.min OracleWire.maxSafeInt (rawSum balances)

def step (balances : List Nat) (t : Transfer) : List Nat × TransferStep :=
  if t.fromIdx ≥ balances.length ∨ t.toIdx ≥ balances.length then
    ( balances
    , { fromIdx := t.fromIdx
        toIdx := t.toIdx
        amount := t.amount
        status := TransferStatus.outOfBounds
        applied := false
        balances := balances } )
  else if t.fromIdx = t.toIdx then
    ( balances
    , { fromIdx := t.fromIdx
        toIdx := t.toIdx
        amount := t.amount
        status := TransferStatus.selfTransfer
        applied := false
        balances := balances } )
  else
    let fromBal := getAt balances t.fromIdx
    let toBal := getAt balances t.toIdx
    if fromBal < t.amount then
      ( balances
      , { fromIdx := t.fromIdx
          toIdx := t.toIdx
          amount := t.amount
          status := TransferStatus.insufficientBalance
          applied := false
          balances := balances } )
    else if toBal + t.amount > OracleWire.maxSafeInt then
      ( balances
      , { fromIdx := t.fromIdx
          toIdx := t.toIdx
          amount := t.amount
          status := TransferStatus.balanceOverflow
          applied := false
          balances := balances } )
    else
      let debited := setAt balances t.fromIdx (fromBal - t.amount)
      let credited := setAt debited t.toIdx (toBal + t.amount)
      ( credited
      , { fromIdx := t.fromIdx
          toIdx := t.toIdx
          amount := t.amount
          status := TransferStatus.applied
          applied := true
          balances := credited } )

def runSteps (balances : List Nat) : List Transfer → List Nat × List TransferStep
  | [] => (balances, [])
  | t :: rest =>
      let (balances', rec) := step balances t
      let (finalBalances, recs) := runSteps balances' rest
      (finalBalances, rec :: recs)

def countApplied (steps : List TransferStep) : Nat :=
  (steps.filter (fun s => s.applied)).length

def countRejected (steps : List TransferStep) : Nat :=
  (steps.filter (fun s => !s.applied)).length

def evaluate (input : SpecInput) : SpecOutput :=
  let (finalBalances, steps) := runSteps input.initialBalances input.transfers
  { accountCount := input.initialBalances.length
    finalBalances := finalBalances
    initialTotal := clampedTotal input.initialBalances
    finalTotal := clampedTotal finalBalances
    steps := steps
    appliedCount := countApplied steps
    rejectedCount := countRejected steps }

def evalWireJson (j : Lean.Json) : Except String Lean.Json := do
  OracleWire.checkExactKeys "payload" ["initialBalances", "transfers"] j
  let initJson ← OracleWire.getObjField "payload" "initialBalances" j
  let initElems ← OracleWire.getArrElems "initialBalances" initJson
  for (elem, idx) in initElems.zipIdx do
    let n ← Lean.fromJson? (α := Nat) elem
    OracleWire.checkSafeNat s!"initialBalances[{idx}]" n
  let txJson ← OracleWire.getObjField "payload" "transfers" j
  let txElems ← OracleWire.getArrElems "transfers" txJson
  for (item, idx) in txElems.zipIdx do
    let ctx := s!"transfers[{idx}]"
    OracleWire.checkExactKeys ctx ["fromIdx", "toIdx", "amount"] item
    let fromVal ← Lean.fromJson? (α := Nat) (← OracleWire.getObjField ctx "fromIdx" item)
    OracleWire.checkSafeNat s!"{ctx}.fromIdx" fromVal
    let toVal ← Lean.fromJson? (α := Nat) (← OracleWire.getObjField ctx "toIdx" item)
    OracleWire.checkSafeNat s!"{ctx}.toIdx" toVal
    let amtVal ← Lean.fromJson? (α := Nat) (← OracleWire.getObjField ctx "amount" item)
    OracleWire.checkSafeNat s!"{ctx}.amount" amtVal
  let input ← Lean.fromJson? (α := SpecInput) j
  pure (Lean.toJson (evaluate input))

example :
    evaluate
      { initialBalances := [100, 40, 10]
        transfers :=
          [ { fromIdx := 0, toIdx := 1, amount := 35 }
          , { fromIdx := 1, toIdx := 1, amount := 5 }
          , { fromIdx := 2, toIdx := 0, amount := 11 }
          , { fromIdx := 0, toIdx := 3, amount := 5 }
          , { fromIdx := 1, toIdx := 2, amount := 25 } ] } =
      { accountCount := 3
        finalBalances := [65, 50, 35]
        initialTotal := 150
        finalTotal := 150
        steps :=
          [ { fromIdx := 0, toIdx := 1, amount := 35, status := TransferStatus.applied, applied := true, balances := [65, 75, 10] }
          , { fromIdx := 1, toIdx := 1, amount := 5, status := TransferStatus.selfTransfer, applied := false, balances := [65, 75, 10] }
          , { fromIdx := 2, toIdx := 0, amount := 11, status := TransferStatus.insufficientBalance, applied := false, balances := [65, 75, 10] }
          , { fromIdx := 0, toIdx := 3, amount := 5, status := TransferStatus.outOfBounds, applied := false, balances := [65, 75, 10] }
          , { fromIdx := 1, toIdx := 2, amount := 25, status := TransferStatus.applied, applied := true, balances := [65, 50, 35] } ]
        appliedCount := 2
        rejectedCount := 3 } := by
  decide

example :
    evaluate
      { initialBalances := [20, 9007199254740985]
        transfers :=
          [ { fromIdx := 0, toIdx := 1, amount := 0 }
          , { fromIdx := 0, toIdx := 1, amount := 10 }
          , { fromIdx := 0, toIdx := 1, amount := 6 } ] } =
      { accountCount := 2
        finalBalances := [14, 9007199254740991]
        initialTotal := 9007199254740991
        finalTotal := 9007199254740991
        steps :=
          [ { fromIdx := 0, toIdx := 1, amount := 0, status := TransferStatus.applied, applied := true, balances := [20, 9007199254740985] }
          , { fromIdx := 0, toIdx := 1, amount := 10, status := TransferStatus.balanceOverflow, applied := false, balances := [20, 9007199254740985] }
          , { fromIdx := 0, toIdx := 1, amount := 6, status := TransferStatus.applied, applied := true, balances := [14, 9007199254740991] } ]
        appliedCount := 2
        rejectedCount := 1 } := by
  decide

example :
    evaluate
      { initialBalances := []
        transfers := [ { fromIdx := 0, toIdx := 1, amount := 5 } ] } =
      { accountCount := 0
        finalBalances := []
        initialTotal := 0
        finalTotal := 0
        steps :=
          [ { fromIdx := 0, toIdx := 1, amount := 5, status := TransferStatus.outOfBounds, applied := false, balances := [] } ]
        appliedCount := 0
        rejectedCount := 1 } := by
  decide

private theorem setAt_length (xs : List Nat) (idx val : Nat) :
    (setAt xs idx val).length = xs.length := by
  induction xs generalizing idx with
  | nil => rfl
  | cons x rest ih =>
      cases idx with
      | zero => rfl
      | succ k => simp [setAt, ih]

private theorem getAt_setAt_eq (xs : List Nat) (idx val : Nat) (h : idx < xs.length) :
    getAt (setAt xs idx val) idx = val := by
  induction xs generalizing idx with
  | nil => simp at h
  | cons x rest ih =>
      cases idx with
      | zero => rfl
      | succ k =>
          simp only [List.length_cons] at h
          exact ih k (by omega)

private theorem getAt_setAt_ne (xs : List Nat) (idx j val : Nat) (hne : idx ≠ j) :
    getAt (setAt xs idx val) j = getAt xs j := by
  induction xs generalizing idx j with
  | nil => rfl
  | cons x rest ih =>
      cases idx with
      | zero =>
          cases j with
          | zero => exact absurd rfl hne
          | succ m => rfl
      | succ k =>
          cases j with
          | zero => rfl
          | succ m =>
              exact ih k m (fun h => hne (congrArg Nat.succ h))

private theorem rawSum_setAt (xs : List Nat) (idx val : Nat) (h : idx < xs.length) :
    rawSum (setAt xs idx val) + getAt xs idx = rawSum xs + val := by
  induction xs generalizing idx with
  | nil => simp at h
  | cons x rest ih =>
      cases idx with
      | zero =>
          simp [setAt, getAt, rawSum]
          omega
      | succ k =>
          simp only [List.length_cons] at h
          have hk := ih k (by omega)
          simp only [setAt, getAt, rawSum]
          omega

private theorem getAt_safe (xs : List Nat) (idx : Nat)
    (hxs : ∀ b ∈ xs, b ≤ OracleWire.maxSafeInt) (h : idx < xs.length) :
    getAt xs idx ≤ OracleWire.maxSafeInt := by
  induction xs generalizing idx with
  | nil => simp at h
  | cons x rest ih =>
      cases idx with
      | zero => exact hxs x (List.mem_cons_self ..)
      | succ k =>
          simp only [List.length_cons] at h
          exact ih k (fun z hz => hxs z (List.mem_cons_of_mem x hz)) (by omega)

private theorem setAt_safe (xs : List Nat) (idx val : Nat)
    (hxs : ∀ b ∈ xs, b ≤ OracleWire.maxSafeInt)
    (hval : val ≤ OracleWire.maxSafeInt) :
    ∀ b ∈ setAt xs idx val, b ≤ OracleWire.maxSafeInt := by
  induction xs generalizing idx with
  | nil =>
      intro b hb
      simp [setAt] at hb
  | cons x rest ih =>
      cases idx with
      | zero =>
          intro b hb
          simp only [setAt, List.mem_cons] at hb
          rcases hb with rfl | hb
          · exact hval
          · exact hxs b (List.mem_cons_of_mem x hb)
      | succ k =>
          intro b hb
          simp only [setAt, List.mem_cons] at hb
          rcases hb with rfl | hb
          · exact hxs b (List.mem_cons_self ..)
          · exact ih k (fun z hz => hxs z (List.mem_cons_of_mem x hz)) b hb

private theorem countApplied_add_rejected (steps : List TransferStep) :
    countApplied steps + countRejected steps = steps.length := by
  induction steps with
  | nil => rfl
  | cons s rest ih =>
      cases h : s.applied <;> simp [countApplied, countRejected, h] at ih ⊢ <;> omega

theorem evaluate_empty_transfers (balances : List Nat) :
    evaluate { initialBalances := balances, transfers := [] } =
      { accountCount := balances.length
        finalBalances := balances
        initialTotal := clampedTotal balances
        finalTotal := clampedTotal balances
        steps := []
        appliedCount := 0
        rejectedCount := 0 } := rfl

theorem step_reject_out_of_bounds (balances : List Nat) (t : Transfer)
    (hoob : t.fromIdx ≥ balances.length ∨ t.toIdx ≥ balances.length) :
    (step balances t).1 = balances ∧
      (step balances t).2.status = TransferStatus.outOfBounds ∧
      (step balances t).2.applied = false := by
  unfold step
  simp [hoob]

theorem step_reject_self_transfer (balances : List Nat) (t : Transfer)
    (heq : t.fromIdx = t.toIdx) :
    (step balances t).1 = balances ∧ (step balances t).2.applied = false := by
  unfold step
  by_cases hbounds : t.fromIdx ≥ balances.length ∨ t.toIdx ≥ balances.length
  · simp [hbounds]
  · have hnot : ¬ (balances.length ≤ t.toIdx) := by omega
    simp [heq, hnot]

theorem step_reject_insufficient_balance (balances : List Nat) (t : Transfer)
    (hfrom : t.fromIdx < balances.length)
    (hto : t.toIdx < balances.length)
    (hne : t.fromIdx ≠ t.toIdx)
    (hinsuff : getAt balances t.fromIdx < t.amount) :
    (step balances t).1 = balances ∧
      (step balances t).2.status = TransferStatus.insufficientBalance ∧
      (step balances t).2.applied = false := by
  unfold step
  have hnot : ¬ (t.fromIdx ≥ balances.length ∨ t.toIdx ≥ balances.length) := by omega
  simp [hnot, hne, hinsuff]

theorem step_reject_overflow (balances : List Nat) (t : Transfer)
    (hfrom : t.fromIdx < balances.length)
    (hto : t.toIdx < balances.length)
    (hne : t.fromIdx ≠ t.toIdx)
    (hsuff : t.amount ≤ getAt balances t.fromIdx)
    (hover : getAt balances t.toIdx + t.amount > OracleWire.maxSafeInt) :
    (step balances t).1 = balances ∧
      (step balances t).2.status = TransferStatus.balanceOverflow ∧
      (step balances t).2.applied = false := by
  unfold step
  have hnot : ¬ (t.fromIdx ≥ balances.length ∨ t.toIdx ≥ balances.length) := by omega
  have hnotlt : ¬ (getAt balances t.fromIdx < t.amount) := by omega
  simp [hnot, hne, hnotlt, hover]

theorem step_applied_effects (balances : List Nat) (t : Transfer)
    (hfrom : t.fromIdx < balances.length)
    (hto : t.toIdx < balances.length)
    (hne : t.fromIdx ≠ t.toIdx)
    (hsuff : t.amount ≤ getAt balances t.fromIdx)
    (hnoover : getAt balances t.toIdx + t.amount ≤ OracleWire.maxSafeInt) :
    (step balances t).2.status = TransferStatus.applied ∧
      (step balances t).2.applied = true ∧
      getAt (step balances t).1 t.fromIdx = getAt balances t.fromIdx - t.amount ∧
      getAt (step balances t).1 t.toIdx = getAt balances t.toIdx + t.amount ∧
      (∀ k, k ≠ t.fromIdx → k ≠ t.toIdx → getAt (step balances t).1 k = getAt balances k) := by
  unfold step
  have hnot : ¬ (t.fromIdx ≥ balances.length ∨ t.toIdx ≥ balances.length) := by omega
  have hnotlt : ¬ (getAt balances t.fromIdx < t.amount) := by omega
  have hnotover : ¬ (getAt balances t.toIdx + t.amount > OracleWire.maxSafeInt) := by omega
  simp only [hnot, ↓reduceIte, hne, hnotlt, hnotover]
  refine ⟨trivial, trivial, ?_, ?_, ?_⟩
  · rw [getAt_setAt_ne _ t.toIdx t.fromIdx _ hne.symm]
    exact getAt_setAt_eq balances t.fromIdx (getAt balances t.fromIdx - t.amount) hfrom
  · apply getAt_setAt_eq
    rw [setAt_length]
    exact hto
  · intro k hkf hkt
    rw [getAt_setAt_ne _ t.toIdx k _ hkt.symm]
    exact getAt_setAt_ne balances t.fromIdx k _ hkf.symm

theorem step_conserves_and_bounds (balances : List Nat) (t : Transfer)
    (hsafe : ∀ b ∈ balances, b ≤ OracleWire.maxSafeInt) :
    (step balances t).1.length = balances.length ∧
      rawSum (step balances t).1 = rawSum balances ∧
      (∀ b ∈ (step balances t).1, b ≤ OracleWire.maxSafeInt) ∧
      (step balances t).2.balances = (step balances t).1 ∧
      ((step balances t).2.applied = true ↔ (step balances t).2.status = TransferStatus.applied) := by
  unfold step
  by_cases hbounds : t.fromIdx ≥ balances.length ∨ t.toIdx ≥ balances.length
  · simp [hbounds]; exact hsafe
  · have hfrom : t.fromIdx < balances.length := by omega
    have hto : t.toIdx < balances.length := by omega
    simp only [hbounds, ↓reduceIte]
    by_cases heq : t.fromIdx = t.toIdx
    · simp [heq]; exact hsafe
    · simp only [heq, ↓reduceIte]
      by_cases hlt : getAt balances t.fromIdx < t.amount
      · simp [hlt]; exact hsafe
      · simp only [hlt, ↓reduceIte]
        by_cases hover : getAt balances t.toIdx + t.amount > OracleWire.maxSafeInt
        · simp [hover]; exact hsafe
        · simp only [hover, ↓reduceIte]
          have hfromSafe : getAt balances t.fromIdx ≤ OracleWire.maxSafeInt :=
            getAt_safe balances t.fromIdx hsafe hfrom
          have hdebLen : (setAt balances t.fromIdx (getAt balances t.fromIdx - t.amount)).length =
              balances.length :=
            setAt_length _ _ _
          have hdebSum :
              rawSum (setAt balances t.fromIdx (getAt balances t.fromIdx - t.amount)) +
                  getAt balances t.fromIdx =
                rawSum balances + (getAt balances t.fromIdx - t.amount) :=
            rawSum_setAt balances t.fromIdx (getAt balances t.fromIdx - t.amount) hfrom
          have hdebTo :
              getAt (setAt balances t.fromIdx (getAt balances t.fromIdx - t.amount)) t.toIdx =
                getAt balances t.toIdx :=
            getAt_setAt_ne balances t.fromIdx t.toIdx _ heq
          have hcredSum :
              rawSum
                    (setAt (setAt balances t.fromIdx (getAt balances t.fromIdx - t.amount)) t.toIdx
                      (getAt balances t.toIdx + t.amount)) +
                  getAt (setAt balances t.fromIdx (getAt balances t.fromIdx - t.amount)) t.toIdx =
                rawSum (setAt balances t.fromIdx (getAt balances t.fromIdx - t.amount)) +
                  (getAt balances t.toIdx + t.amount) := by
            apply rawSum_setAt
            rw [hdebLen]
            exact hto
          have hdebSafe :
              ∀ b ∈ setAt balances t.fromIdx (getAt balances t.fromIdx - t.amount),
                b ≤ OracleWire.maxSafeInt :=
            setAt_safe balances t.fromIdx _ hsafe (by omega)
          have hcredSafe :
              ∀ b ∈
                setAt (setAt balances t.fromIdx (getAt balances t.fromIdx - t.amount)) t.toIdx
                  (getAt balances t.toIdx + t.amount),
                b ≤ OracleWire.maxSafeInt :=
            setAt_safe _ t.toIdx _ hdebSafe (by omega)
          refine ⟨?_, ?_, hcredSafe, trivial, by simp⟩
          · rw [setAt_length, hdebLen]
          · rw [hdebTo] at hcredSum
            omega

private theorem runSteps_conserves_and_bounds (balances : List Nat) (transfers : List Transfer)
    (hsafe : ∀ b ∈ balances, b ≤ OracleWire.maxSafeInt) :
    (runSteps balances transfers).1.length = balances.length ∧
      rawSum (runSteps balances transfers).1 = rawSum balances ∧
      (∀ b ∈ (runSteps balances transfers).1, b ≤ OracleWire.maxSafeInt) ∧
      (runSteps balances transfers).2.length = transfers.length := by
  induction transfers generalizing balances with
  | nil =>
      exact ⟨rfl, rfl, hsafe, rfl⟩
  | cons t rest ih =>
      have hstep := step_conserves_and_bounds balances t hsafe
      have hrest := ih (step balances t).1 hstep.2.2.1
      simp only [runSteps]
      refine ⟨?_, ?_, hrest.2.2.1, ?_⟩
      · rw [hrest.1, hstep.1]
      · rw [hrest.2.1, hstep.2.1]
      · simp [hrest.2.2.2]

theorem evaluate_conserves_sum_and_bounds (input : SpecInput)
    (hsafe : ∀ b ∈ input.initialBalances, b ≤ OracleWire.maxSafeInt) :
    (evaluate input).accountCount = input.initialBalances.length ∧
      (evaluate input).finalBalances.length = input.initialBalances.length ∧
      rawSum (evaluate input).finalBalances = rawSum input.initialBalances ∧
      (evaluate input).finalTotal = (evaluate input).initialTotal ∧
      (∀ b ∈ (evaluate input).finalBalances, b ≤ OracleWire.maxSafeInt) := by
  have hrun := runSteps_conserves_and_bounds input.initialBalances input.transfers hsafe
  refine ⟨rfl, hrun.1, hrun.2.1, ?_, hrun.2.2.1⟩
  simp only [evaluate, clampedTotal]
  rw [hrun.2.1]

theorem step_rejected_atomic (balances : List Nat) (t : Transfer)
    (hrej : (step balances t).2.applied = false) :
    (step balances t).1 = balances ∧ (step balances t).2.status ≠ TransferStatus.applied := by
  unfold step at hrej ⊢
  by_cases hbounds : t.fromIdx ≥ balances.length ∨ t.toIdx ≥ balances.length
  · simp [hbounds]
  · simp only [hbounds, ↓reduceIte] at hrej ⊢
    by_cases heq : t.fromIdx = t.toIdx
    · simp [heq]
    · simp only [heq, ↓reduceIte] at hrej ⊢
      by_cases hlt : getAt balances t.fromIdx < t.amount
      · simp [hlt]
      · simp only [hlt, ↓reduceIte] at hrej ⊢
        by_cases hover : getAt balances t.toIdx + t.amount > OracleWire.maxSafeInt
        · simp [hover]
        · simp [hover] at hrej

theorem evaluate_trace_accounting (input : SpecInput) :
    (evaluate input).steps.length = input.transfers.length ∧
      (evaluate input).appliedCount + (evaluate input).rejectedCount = input.transfers.length := by
  have hlen : ∀ (bs : List Nat) (ts : List Transfer), (runSteps bs ts).2.length = ts.length := by
    intro bs ts
    induction ts generalizing bs with
    | nil => rfl
    | cons t rest ih => simp [runSteps, ih]
  have hsteps := hlen input.initialBalances input.transfers
  refine ⟨hsteps, ?_⟩
  simp only [evaluate]
  rw [countApplied_add_rejected]
  exact hsteps

end Specs.DoubleEntryLedger
