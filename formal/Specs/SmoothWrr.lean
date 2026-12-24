import Lean.Data.Json
import Specs.OracleWire

namespace Specs.SmoothWrr

open Lean (FromJson ToJson)

structure NodeWeight where
  nodeId : Nat
  weight : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure RouteRequest where
  requestId : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

inductive ConfigStatus where
  | valid
  | emptyNodes
  | zeroWeight
  deriving Repr, DecidableEq, FromJson, ToJson

inductive WeightSign where
  | nonNegative
  | negative
  deriving Repr, DecidableEq, FromJson, ToJson

structure SignedWeight where
  sign : WeightSign
  magnitudeCapped : Nat
  overflowed : Bool
  deriving Repr, DecidableEq, FromJson, ToJson

structure WrrStep where
  requestId : Nat
  selectedIndex : Nat
  selectedNodeId : Nat
  currentWeights : List SignedWeight
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  nodes : List NodeWeight
  requests : List RouteRequest
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  status : ConfigStatus
  totalWeightCapped : Nat
  totalWeightOverflowed : Bool
  selectedNodeIds : List Nat
  finalWeights : List SignedWeight
  steps : List WrrStep
  zeroSumInvariant : Bool
  deriving Repr, DecidableEq, FromJson, ToJson

def toSignedWeight (v : Int) : SignedWeight :=
  let mag := v.natAbs
  { sign := if v < 0 then WeightSign.negative else WeightSign.nonNegative
    magnitudeCapped := Nat.min mag OracleWire.maxSafeInt
    overflowed := decide (OracleWire.maxSafeInt < mag) }

def totalWeight : List NodeWeight → Nat
  | [] => 0
  | n :: ns => n.weight + totalWeight ns

def hasZeroWeight : List NodeWeight → Bool
  | [] => false
  | n :: ns => n.weight == 0 || hasZeroWeight ns

def initWeights : List NodeWeight → List Int
  | [] => []
  | _ :: ns => (0 : Int) :: initWeights ns

def sumInts : List Int → Int
  | [] => 0
  | x :: xs => x + sumInts xs

def addWeights : List Int → List NodeWeight → List Int
  | c :: cs, n :: ns => (c + Int.ofNat n.weight) :: addWeights cs ns
  | _, _ => []

def bestIndexAux (bestIdx : Nat) (bestVal : Int) (curIdx : Nat) : List Int → Nat
  | [] => bestIdx
  | v :: vs =>
      if v > bestVal then
        bestIndexAux curIdx v (curIdx + 1) vs
      else
        bestIndexAux bestIdx bestVal (curIdx + 1) vs

def bestIndex : List Int → Nat
  | [] => 0
  | v :: vs => bestIndexAux 0 v 1 vs

def subAt (idx : Nat) (delta : Int) : List Int → List Int
  | [] => []
  | x :: xs =>
      match idx with
      | 0 => (x - delta) :: xs
      | k + 1 => x :: subAt k delta xs

def nodeIdAt (idx : Nat) : List NodeWeight → Nat
  | [] => 0
  | n :: ns =>
      match idx with
      | 0 => n.nodeId
      | k + 1 => nodeIdAt k ns

def stepWeights (nodes : List NodeWeight) (totalW : Nat) (cw : List Int) : Nat × List Int :=
  let added := addWeights cw nodes
  let bestIdx := bestIndex added
  let nextCw := subAt bestIdx (Int.ofNat totalW) added
  (bestIdx, nextCw)

def runRequests (nodes : List NodeWeight) (totalW : Nat) (cw : List Int) :
    List RouteRequest → List Int × List Nat × List WrrStep
  | [] => (cw, [], [])
  | req :: rest =>
      let (bestIdx, nextCw) := stepWeights nodes totalW cw
      let nodeId := nodeIdAt bestIdx nodes
      let stepRec : WrrStep :=
        { requestId := req.requestId
          selectedIndex := bestIdx
          selectedNodeId := nodeId
          currentWeights := nextCw.map toSignedWeight }
      let (finalCw, tailIds, tailSteps) := runRequests nodes totalW nextCw rest
      (finalCw, nodeId :: tailIds, stepRec :: tailSteps)

def evaluate (input : SpecInput) : SpecOutput :=
  if input.nodes.isEmpty then
    { status := ConfigStatus.emptyNodes
      totalWeightCapped := 0
      totalWeightOverflowed := false
      selectedNodeIds := []
      finalWeights := []
      steps := []
      zeroSumInvariant := true }
  else if hasZeroWeight input.nodes then
    { status := ConfigStatus.zeroWeight
      totalWeightCapped := 0
      totalWeightOverflowed := false
      selectedNodeIds := []
      finalWeights := []
      steps := []
      zeroSumInvariant := true }
  else
    let totalW := totalWeight input.nodes
    let initCw := initWeights input.nodes
    let (finalCw, selectedIds, steps) := runRequests input.nodes totalW initCw input.requests
    { status := ConfigStatus.valid
      totalWeightCapped := Nat.min totalW OracleWire.maxSafeInt
      totalWeightOverflowed := decide (OracleWire.maxSafeInt < totalW)
      selectedNodeIds := selectedIds
      finalWeights := finalCw.map toSignedWeight
      steps := steps
      zeroSumInvariant := decide (sumInts finalCw = 0) }

private def checkSafeNatField (ctx : String) (field : String) (j : Lean.Json) : Except String Unit := do
  let val ← OracleWire.getObjField ctx field j
  let n ← Lean.fromJson? (α := Nat) val
  OracleWire.checkSafeNat s!"{ctx}.{field}" n

def evalWireJson (j : Lean.Json) : Except String Lean.Json := do
  OracleWire.checkExactKeys "payload" ["nodes", "requests"] j
  let nodesJson ← OracleWire.getObjField "payload" "nodes" j
  let nodeElems ← OracleWire.getArrElems "nodes" nodesJson
  for (item, idx) in nodeElems.zipIdx do
    let ctx := s!"nodes[{idx}]"
    OracleWire.checkExactKeys ctx ["nodeId", "weight"] item
    checkSafeNatField ctx "nodeId" item
    checkSafeNatField ctx "weight" item
  let reqsJson ← OracleWire.getObjField "payload" "requests" j
  let reqElems ← OracleWire.getArrElems "requests" reqsJson
  for (item, idx) in reqElems.zipIdx do
    let ctx := s!"requests[{idx}]"
    OracleWire.checkExactKeys ctx ["requestId"] item
    checkSafeNatField ctx "requestId" item
  let input ← Lean.fromJson? (α := SpecInput) j
  pure (Lean.toJson (evaluate input))

example :
    evaluate
      { nodes :=
          [ { nodeId := 10, weight := 5 }
          , { nodeId := 20, weight := 1 }
          , { nodeId := 30, weight := 1 } ]
        requests :=
          [ { requestId := 1 }
          , { requestId := 2 }
          , { requestId := 3 }
          , { requestId := 4 }
          , { requestId := 5 }
          , { requestId := 6 }
          , { requestId := 7 } ] } =
      { status := ConfigStatus.valid
        totalWeightCapped := 7
        totalWeightOverflowed := false
        selectedNodeIds := [10, 10, 20, 10, 30, 10, 10]
        finalWeights :=
          [ { sign := WeightSign.nonNegative, magnitudeCapped := 0, overflowed := false }
          , { sign := WeightSign.nonNegative, magnitudeCapped := 0, overflowed := false }
          , { sign := WeightSign.nonNegative, magnitudeCapped := 0, overflowed := false } ]
        steps :=
          [ { requestId := 1, selectedIndex := 0, selectedNodeId := 10
              currentWeights :=
                [ { sign := WeightSign.negative, magnitudeCapped := 2, overflowed := false }
                , { sign := WeightSign.nonNegative, magnitudeCapped := 1, overflowed := false }
                , { sign := WeightSign.nonNegative, magnitudeCapped := 1, overflowed := false } ] }
          , { requestId := 2, selectedIndex := 0, selectedNodeId := 10
              currentWeights :=
                [ { sign := WeightSign.negative, magnitudeCapped := 4, overflowed := false }
                , { sign := WeightSign.nonNegative, magnitudeCapped := 2, overflowed := false }
                , { sign := WeightSign.nonNegative, magnitudeCapped := 2, overflowed := false } ] }
          , { requestId := 3, selectedIndex := 1, selectedNodeId := 20
              currentWeights :=
                [ { sign := WeightSign.nonNegative, magnitudeCapped := 1, overflowed := false }
                , { sign := WeightSign.negative, magnitudeCapped := 4, overflowed := false }
                , { sign := WeightSign.nonNegative, magnitudeCapped := 3, overflowed := false } ] }
          , { requestId := 4, selectedIndex := 0, selectedNodeId := 10
              currentWeights :=
                [ { sign := WeightSign.negative, magnitudeCapped := 1, overflowed := false }
                , { sign := WeightSign.negative, magnitudeCapped := 3, overflowed := false }
                , { sign := WeightSign.nonNegative, magnitudeCapped := 4, overflowed := false } ] }
          , { requestId := 5, selectedIndex := 2, selectedNodeId := 30
              currentWeights :=
                [ { sign := WeightSign.nonNegative, magnitudeCapped := 4, overflowed := false }
                , { sign := WeightSign.negative, magnitudeCapped := 2, overflowed := false }
                , { sign := WeightSign.negative, magnitudeCapped := 2, overflowed := false } ] }
          , { requestId := 6, selectedIndex := 0, selectedNodeId := 10
              currentWeights :=
                [ { sign := WeightSign.nonNegative, magnitudeCapped := 2, overflowed := false }
                , { sign := WeightSign.negative, magnitudeCapped := 1, overflowed := false }
                , { sign := WeightSign.negative, magnitudeCapped := 1, overflowed := false } ] }
          , { requestId := 7, selectedIndex := 0, selectedNodeId := 10
              currentWeights :=
                [ { sign := WeightSign.nonNegative, magnitudeCapped := 0, overflowed := false }
                , { sign := WeightSign.nonNegative, magnitudeCapped := 0, overflowed := false }
                , { sign := WeightSign.nonNegative, magnitudeCapped := 0, overflowed := false } ] } ]
        zeroSumInvariant := true } := by
  decide

example :
    evaluate
      { nodes := [ { nodeId := 1, weight := 3 }, { nodeId := 2, weight := 0 } ]
        requests := [ { requestId := 1 } ] } =
      { status := ConfigStatus.zeroWeight
        totalWeightCapped := 0
        totalWeightOverflowed := false
        selectedNodeIds := []
        finalWeights := []
        steps := []
        zeroSumInvariant := true } := by
  decide

example :
    evaluate
      { nodes :=
          [ { nodeId := 101, weight := 9007199254740991 }
          , { nodeId := 102, weight := 9007199254740991 } ]
        requests := [ { requestId := 9 } ] } =
      { status := ConfigStatus.valid
        totalWeightCapped := 9007199254740991
        totalWeightOverflowed := true
        selectedNodeIds := [101]
        finalWeights :=
          [ { sign := WeightSign.negative, magnitudeCapped := 9007199254740991, overflowed := false }
          , { sign := WeightSign.nonNegative, magnitudeCapped := 9007199254740991, overflowed := false } ]
        steps :=
          [ { requestId := 9, selectedIndex := 0, selectedNodeId := 101
              currentWeights :=
                [ { sign := WeightSign.negative, magnitudeCapped := 9007199254740991, overflowed := false }
                , { sign := WeightSign.nonNegative, magnitudeCapped := 9007199254740991, overflowed := false } ] } ]
        zeroSumInvariant := true } := by
  simp [evaluate, hasZeroWeight, totalWeight, initWeights, runRequests, stepWeights,
    addWeights, bestIndex, bestIndexAux, subAt, nodeIdAt, toSignedWeight, sumInts,
    OracleWire.maxSafeInt]

private theorem initWeights_length (nodes : List NodeWeight) :
    (initWeights nodes).length = nodes.length := by
  induction nodes with
  | nil => rfl
  | cons _ _ ih => simp [initWeights, ih]

private theorem initWeights_sum (nodes : List NodeWeight) :
    sumInts (initWeights nodes) = 0 := by
  induction nodes with
  | nil => rfl
  | cons _ _ ih => simp [initWeights, sumInts, ih]

private theorem addWeights_length (cw : List Int) (nodes : List NodeWeight)
    (hlen : cw.length = nodes.length) :
    (addWeights cw nodes).length = nodes.length := by
  induction cw generalizing nodes with
  | nil =>
      cases nodes with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons c cs ih =>
      cases nodes with
      | nil => simp at hlen
      | cons n ns =>
          simp only [List.length_cons] at hlen
          simp [addWeights, ih ns (by omega)]

private theorem sumInts_addWeights (cw : List Int) (nodes : List NodeWeight)
    (hlen : cw.length = nodes.length) :
    sumInts (addWeights cw nodes) = sumInts cw + Int.ofNat (totalWeight nodes) := by
  induction cw generalizing nodes with
  | nil =>
      cases nodes with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons c cs ih =>
      cases nodes with
      | nil => simp at hlen
      | cons n ns =>
          simp only [List.length_cons] at hlen
          have htail := ih ns (by omega)
          simp only [addWeights, sumInts, totalWeight]
          have hadd : Int.ofNat (n.weight + totalWeight ns) =
              Int.ofNat n.weight + Int.ofNat (totalWeight ns) := rfl
          omega

private theorem subAt_length (idx : Nat) (delta : Int) (xs : List Int) :
    (subAt idx delta xs).length = xs.length := by
  induction xs generalizing idx with
  | nil => simp [subAt]
  | cons x rest ih =>
      cases idx with
      | zero => simp [subAt]
      | succ k => simp [subAt, ih]

private theorem sumInts_subAt (idx : Nat) (delta : Int) (xs : List Int)
    (hlt : idx < xs.length) :
    sumInts (subAt idx delta xs) = sumInts xs - delta := by
  induction xs generalizing idx with
  | nil =>
      simp at hlt
  | cons x rest ih =>
      cases idx with
      | zero =>
          simp only [subAt, sumInts]
          omega
      | succ k =>
          simp only [List.length_cons] at hlt
          have htail := ih k (by omega)
          simp only [subAt, sumInts]
          omega

private theorem bestIndexAux_bound (bestIdx : Nat) (bestVal : Int) (curIdx : Nat) (xs : List Int)
    (hbest : bestIdx < curIdx) :
    bestIndexAux bestIdx bestVal curIdx xs < curIdx + xs.length := by
  induction xs generalizing bestIdx bestVal curIdx with
  | nil =>
      simpa [bestIndexAux]
  | cons v vs ih =>
      simp only [bestIndexAux, List.length_cons]
      split
      · have h := ih curIdx v (curIdx + 1) (by omega)
        omega
      · have h := ih bestIdx bestVal (curIdx + 1) (by omega)
        omega

private theorem bestIndex_lt (xs : List Int) (hne : xs ≠ []) :
    bestIndex xs < xs.length := by
  cases xs with
  | nil => contradiction
  | cons v vs =>
      simpa [bestIndex, List.length_cons, Nat.add_comm] using bestIndexAux_bound 0 v 1 vs (by omega)

private theorem bestIndexAux_spec (bestIdx : Nat) (bestVal : Int) (curIdx : Nat)
    (prefixList suffix : List Int)
    (hlen : prefixList.length = curIdx)
    (hbest_lt : bestIdx < curIdx)
    (hbest_val : prefixList.getD bestIdx 0 = bestVal)
    (hpref_le : ∀ i < curIdx, prefixList.getD i 0 ≤ bestVal)
    (hpref_lt : ∀ i < bestIdx, prefixList.getD i 0 < bestVal) :
    let full := prefixList ++ suffix
    let res := bestIndexAux bestIdx bestVal curIdx suffix
    res < full.length ∧
      (∀ i < full.length, full.getD i 0 ≤ full.getD res 0) ∧
      (∀ i < res, full.getD i 0 < full.getD res 0) := by
  induction suffix generalizing bestIdx bestVal curIdx prefixList with
  | nil =>
      simp only [List.append_nil, bestIndexAux]
      refine ⟨by omega, ?_, ?_⟩
      · intro i hi
        rw [hbest_val]
        exact hpref_le i (hlen ▸ hi)
      · intro i hi
        rw [hbest_val]
        exact hpref_lt i hi
  | cons v vs ih =>
      have hlen_next : (prefixList ++ [v]).length = curIdx + 1 := by
        simp [hlen]
      have hget_append_lt : ∀ (ys : List Int) (j : Nat), j < prefixList.length →
          (prefixList ++ ys).getD j 0 = prefixList.getD j 0 := by
        intro ys j hj
        simp [List.getD, List.getElem?_append_left hj]
      have hget_v : (prefixList ++ [v]).getD curIdx 0 = v := by
        simp [List.getD, hlen]
      simp only [bestIndexAux]
      by_cases hgt : v > bestVal
      · simp only [hgt, ↓reduceIte]
        have hspec := ih curIdx v (curIdx + 1) (prefixList ++ [v]) hlen_next (by omega) hget_v
          (fun i hi => by
            by_cases hieq : i = curIdx
            · subst hieq; rw [hget_v]; exact Int.le_refl _
            · have hilt : i < prefixList.length := by omega
              rw [hget_append_lt [v] i hilt]
              exact Int.le_of_lt (Int.lt_of_le_of_lt (hpref_le i (by omega)) hgt))
          (fun i hi => by
            have hilt : i < prefixList.length := by omega
            rw [hget_append_lt [v] i hilt]
            exact Int.lt_of_le_of_lt (hpref_le i hi) hgt)
        simpa [List.append_assoc] using hspec
      · simp only [hgt, ↓reduceIte]
        have hle_v : v ≤ bestVal := Int.not_lt.mp hgt
        have hbest_next : (prefixList ++ [v]).getD bestIdx 0 = bestVal := by
          rw [hget_append_lt [v] bestIdx (by omega), hbest_val]
        have hspec := ih bestIdx bestVal (curIdx + 1) (prefixList ++ [v]) hlen_next (by omega)
          hbest_next
          (fun i hi => by
            by_cases hieq : i = curIdx
            · subst hieq; rw [hget_v]; exact hle_v
            · have hilt : i < prefixList.length := by omega
              rw [hget_append_lt [v] i hilt]
              exact hpref_le i (by omega))
          (fun i hi => by
            have hilt : i < prefixList.length := by omega
            rw [hget_append_lt [v] i hilt]
            exact hpref_lt i hi)
        simpa [List.append_assoc] using hspec

theorem evaluate_empty_requests (nodes : List NodeWeight)
    (hne : nodes ≠ []) (hpos : hasZeroWeight nodes = false) :
    let out := evaluate { nodes := nodes, requests := [] }
    out.status = ConfigStatus.valid ∧
      out.steps = [] ∧
      out.selectedNodeIds = [] ∧
      out.finalWeights.length = nodes.length ∧
      out.zeroSumInvariant = true := by
  have hempty : nodes.isEmpty = false := by
    cases nodes with
    | nil => contradiction
    | cons _ _ => rfl
  simp only [evaluate, hempty, Bool.false_eq_true, ↓reduceIte, hpos, runRequests]
  refine ⟨trivial, trivial, trivial, ?_, ?_⟩
  · simp [initWeights_length]
  · simp [initWeights_sum]

theorem evaluate_invalid_configs (input : SpecInput) :
    (input.nodes = [] → (evaluate input).status = ConfigStatus.emptyNodes ∧ (evaluate input).steps = []) ∧
      (input.nodes ≠ [] → hasZeroWeight input.nodes = true →
        (evaluate input).status = ConfigStatus.zeroWeight ∧ (evaluate input).steps = []) := by
  constructor
  · intro hnil
    simp [evaluate, hnil]
  · intro hne hzero
    have hempty : input.nodes.isEmpty = false := by
      cases h : input.nodes with
      | nil => contradiction
      | cons _ _ => rfl
    simp [evaluate, hempty, hzero]

theorem stepWeights_preserves_zero_sum (nodes : List NodeWeight) (cw : List Int)
    (hne : nodes ≠ []) (hlen : cw.length = nodes.length) (hsum : sumInts cw = 0) :
    let (bestIdx, nextCw) := stepWeights nodes (totalWeight nodes) cw
    bestIdx < nodes.length ∧ nextCw.length = nodes.length ∧ sumInts nextCw = 0 := by
  dsimp only [stepWeights]
  have hadded_len : (addWeights cw nodes).length = nodes.length := addWeights_length cw nodes hlen
  have hadded_ne : addWeights cw nodes ≠ [] := by
    intro hnil
    rw [hnil] at hadded_len
    cases nodes with
    | nil => contradiction
    | cons _ _ => simp at hadded_len
  have hbest : bestIndex (addWeights cw nodes) < nodes.length := by
    rw [← hadded_len]
    exact bestIndex_lt (addWeights cw nodes) hadded_ne
  refine ⟨hbest, ?_, ?_⟩
  · rw [subAt_length, hadded_len]
  · rw [sumInts_subAt _ _ _ (by rw [hadded_len]; exact hbest), sumInts_addWeights cw nodes hlen, hsum]
    omega

theorem bestIndex_maximal_and_lowest (xs : List Int) (hne : xs ≠ []) :
    bestIndex xs < xs.length ∧
      (∀ i < xs.length, xs.getD i 0 ≤ xs.getD (bestIndex xs) 0) ∧
      (∀ i < bestIndex xs, xs.getD i 0 < xs.getD (bestIndex xs) 0) := by
  cases xs with
  | nil => contradiction
  | cons v vs =>
      have h := bestIndexAux_spec 0 v 1 [v] vs rfl (by omega) rfl
        (fun i hi => by
          have : i = 0 := by omega
          subst this; simp [List.getD])
        (fun i hi => by omega)
      simpa [bestIndex] using h

private theorem runRequests_invariants (nodes : List NodeWeight) (cw : List Int)
    (reqs : List RouteRequest)
    (hne : nodes ≠ []) (hlen : cw.length = nodes.length) (hsum : sumInts cw = 0) :
    let (finalCw, selIds, steps) := runRequests nodes (totalWeight nodes) cw reqs
    finalCw.length = nodes.length ∧
      sumInts finalCw = 0 ∧
      selIds.length = reqs.length ∧
      steps.length = reqs.length ∧
      (∀ s ∈ steps, s.selectedIndex < nodes.length ∧ s.currentWeights.length = nodes.length) := by
  induction reqs generalizing cw with
  | nil =>
      simp only [runRequests]
      exact ⟨hlen, hsum, rfl, rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons req rest ih =>
      have hstep := stepWeights_preserves_zero_sum nodes cw hne hlen hsum
      dsimp only at hstep
      have hrest := ih (stepWeights nodes (totalWeight nodes) cw).2 hstep.2.1 hstep.2.2
      simp only [runRequests]
      refine ⟨hrest.1, hrest.2.1, by simp [hrest.2.2.1], by simp [hrest.2.2.2.1], ?_⟩
      intro s hs
      simp only [List.mem_cons] at hs
      rcases hs with rfl | htail
      · exact ⟨hstep.1, by simp [hstep.2.1]⟩
      · exact hrest.2.2.2.2 s htail

theorem evaluate_zero_sum_invariant (input : SpecInput) :
    (evaluate input).zeroSumInvariant = true ∧
      ∀ w ∈ (evaluate input).finalWeights, w.magnitudeCapped ≤ OracleWire.maxSafeInt := by
  by_cases hempty : input.nodes.isEmpty
  · simp [evaluate, hempty]
  · have hne : input.nodes ≠ [] := by
      intro hnil
      simp [hnil] at hempty
    by_cases hzero : hasZeroWeight input.nodes
    · simp [evaluate, hempty, hzero]
    · have hrun := runRequests_invariants input.nodes (initWeights input.nodes) input.requests
        hne (initWeights_length input.nodes) (initWeights_sum input.nodes)
      simp only [evaluate, hempty, Bool.false_eq_true, ↓reduceIte, hzero]
      refine ⟨?_, ?_⟩
      · simp [hrun.2.1]
      · intro w hw
        simp only [List.mem_map] at hw
        rcases hw with ⟨_, _, rfl⟩
        exact Nat.min_le_right _ _

theorem evaluate_trace_accounting (input : SpecInput)
    (hne : input.nodes ≠ []) (hpos : hasZeroWeight input.nodes = false) :
    let out := evaluate input
    out.status = ConfigStatus.valid ∧
      out.steps.length = input.requests.length ∧
      out.selectedNodeIds.length = input.requests.length ∧
      out.finalWeights.length = input.nodes.length ∧
      (∀ s ∈ out.steps, s.selectedIndex < input.nodes.length ∧ s.currentWeights.length = input.nodes.length) := by
  have hempty : input.nodes.isEmpty = false := by
    cases h : input.nodes with
    | nil => contradiction
    | cons _ _ => rfl
  have hrun := runRequests_invariants input.nodes (initWeights input.nodes) input.requests
    hne (initWeights_length input.nodes) (initWeights_sum input.nodes)
  simp only [evaluate, hempty, Bool.false_eq_true, ↓reduceIte, hpos]
  refine ⟨trivial, hrun.2.2.2.1, hrun.2.2.1, ?_, hrun.2.2.2.2⟩
  simpa using hrun.1

/-- Without nodes, or with a node of weight 0, nothing is counted and nothing is selected. -/
theorem evaluate_invalid_config_is_blank (input : SpecInput)
    (h : input.nodes = [] ∨ hasZeroWeight input.nodes = true) :
    (evaluate input).totalWeightCapped = 0 ∧
      (evaluate input).totalWeightOverflowed = false ∧
      (evaluate input).selectedNodeIds = [] ∧
      (evaluate input).finalWeights = [] := by
  by_cases hempty : input.nodes.isEmpty
  · simp [evaluate, hempty]
  · rcases h with h | h
    · simp [h] at hempty
    · simp [evaluate, hempty, h]

private theorem totalWeight_eq_sum (nodes : List NodeWeight) :
    totalWeight nodes = (nodes.map (·.weight)).sum := by
  induction nodes with
  | nil => rfl
  | cons n ns ih => simp [totalWeight, ih]

/-- The total weight is the sum of all weights, cut at the largest safe number and marked then. -/
theorem evaluate_total_weight (input : SpecInput)
    (hne : input.nodes ≠ []) (hpos : hasZeroWeight input.nodes = false) :
    (evaluate input).totalWeightCapped =
        min (input.nodes.map (·.weight)).sum OracleWire.maxSafeInt ∧
      ((evaluate input).totalWeightOverflowed = true ↔
        OracleWire.maxSafeInt < (input.nodes.map (·.weight)).sum) := by
  have hempty : input.nodes.isEmpty = false := by simpa using hne
  simp [evaluate, hempty, hpos, totalWeight_eq_sum, Nat.min_def]

private theorem addWeights_getD (cw : List Int) (nodes : List NodeWeight)
    (hlen : cw.length = nodes.length) (i : Nat) (n : NodeWeight) (hn : nodes[i]? = some n) :
    (addWeights cw nodes).getD i 0 = cw.getD i 0 + n.weight := by
  induction cw generalizing nodes i with
  | nil => cases nodes <;> simp at hlen hn
  | cons c cs ih =>
    cases nodes with
    | nil => simp at hlen
    | cons m ms =>
      cases i with
      | zero => simp at hn; subst hn; simp [addWeights]
      | succ i => simpa [addWeights] using ih ms (by simpa using hlen) i (by simpa using hn)

private theorem subAt_getD (idx : Nat) (delta : Int) (xs : List Int) (i : Nat)
    (hi : i < xs.length) :
    (subAt idx delta xs).getD i 0 = xs.getD i 0 - if idx = i then delta else 0 := by
  induction xs generalizing idx i with
  | nil => simp at hi
  | cons x xs ih =>
    cases idx <;> cases i <;> simp [subAt]
    rename_i k j
    simpa using ih k j (by simpa using hi)

private theorem runRequests_weight (nodes : List NodeWeight) (i : Nat) (n : NodeWeight)
    (hn : nodes[i]? = some n) (cw : List Int) (reqs : List RouteRequest)
    (hlen : cw.length = nodes.length) :
    (runRequests nodes (totalWeight nodes) cw reqs).1.getD i 0 =
      cw.getD i 0 + reqs.length * n.weight -
        ((runRequests nodes (totalWeight nodes) cw reqs).2.2.countP (·.selectedIndex = i)) *
          (totalWeight nodes : Int) := by
  induction reqs generalizing cw with
  | nil => simp [runRequests]
  | cons r rs ih =>
    have hi : i < nodes.length := (List.getElem?_eq_some_iff.mp hn).1
    have hadd : (addWeights cw nodes).length = nodes.length := addWeights_length cw nodes hlen
    have hnext : (stepWeights nodes (totalWeight nodes) cw).2.length = nodes.length := by
      simp [stepWeights, subAt_length, hadd]
    have hstep : (stepWeights nodes (totalWeight nodes) cw).2.getD i 0 = cw.getD i 0 + n.weight -
        if (stepWeights nodes (totalWeight nodes) cw).1 = i then (totalWeight nodes : Int) else 0 := by
      simp only [stepWeights]
      rw [subAt_getD _ _ _ _ (by omega), addWeights_getD cw nodes hlen i n hn]
      rfl
    simp only [runRequests, ih _ hnext, hstep, List.countP_cons, List.length_cons]
    generalize List.countP _ _ = selected
    by_cases hsel : (stepWeights nodes (totalWeight nodes) cw).1 = i <;>
      simp only [hsel, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, Int.add_mul,
        Int.natCast_add, Int.natCast_one, Int.one_mul, Nat.add_zero] <;> omega

/-- Each request adds the weight of a node to its account, and each selection takes the total
weight away. The account shows the sign, the size up to the largest safe number, and a mark when it
is larger. -/
theorem evaluate_final_weight_exact (input : SpecInput)
    (hpos : hasZeroWeight input.nodes = false) (i : Nat) (hi : i < input.nodes.length) :
    let out := evaluate input
    let total : Nat := (input.nodes.map (·.weight)).sum
    let account : Int := (input.requests.length * input.nodes[i].weight : Nat) -
      (out.steps.countP (·.selectedIndex = i) * total : Nat)
    out.finalWeights[i]? = some
      { sign := if account < 0 then WeightSign.negative else WeightSign.nonNegative
        magnitudeCapped := min account.natAbs OracleWire.maxSafeInt
        overflowed := OracleWire.maxSafeInt < account.natAbs } := by
  have hne : input.nodes ≠ [] := by intro h; simp [h] at hi
  have hempty : input.nodes.isEmpty = false := by simpa using hne
  have hn : input.nodes[i]? = some input.nodes[i] := List.getElem?_eq_getElem hi
  have hinit : (initWeights input.nodes).getD i 0 = 0 := by
    have : ∀ (ns : List NodeWeight) (k : Nat), (initWeights ns).getD k 0 = 0 := by
      intro ns
      induction ns with
      | nil => simp [initWeights]
      | cons m ms ih => intro k; cases k <;> simp [initWeights]; simpa using ih _
    exact this _ _
  have hw := runRequests_weight input.nodes i _ hn (initWeights input.nodes) input.requests
    (initWeights_length input.nodes)
  have hl := (runRequests_invariants input.nodes (initWeights input.nodes) input.requests
    hne (initWeights_length input.nodes) (initWeights_sum input.nodes)).1
  rw [hinit, Int.zero_add] at hw
  simp only [evaluate, hempty, hpos, Bool.false_eq_true, ↓reduceIte, ← totalWeight_eq_sum,
    Int.natCast_mul, ← hw]
  rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [hl]; exact hi)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hl]; exact hi)]
  rfl

end Specs.SmoothWrr
