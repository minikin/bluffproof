import Lean.Data.Json
import Specs.OracleWire

namespace Specs.VectorClock

open Lean (FromJson ToJson)

inductive OpKind where
  | tick
  | merge
  | compare
  deriving Repr, DecidableEq, FromJson, ToJson

inductive CausalOrder where
  | before
  | after
  | equal
  | concurrent
  deriving Repr, DecidableEq, FromJson, ToJson

structure Operation where
  kind : OpKind
  nodeA : Nat
  nodeB : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  initialClocks : List (List Nat)
  operations : List Operation
  deriving Repr, DecidableEq, FromJson, ToJson

structure StepResult where
  kind : OpKind
  nodeA : Nat
  nodeB : Nat
  applied : Bool
  order : Option CausalOrder
  clock : List Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  nodeCount : Nat
  finalClocks : List (List Nat)
  steps : List StepResult
  appliedCount : Nat
  beforeCount : Nat
  afterCount : Nat
  equalCount : Nat
  concurrentCount : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

def normalizeClock : Nat → List Nat → List Nat
  | 0, _ => []
  | n + 1, [] => 0 :: normalizeClock n []
  | n + 1, x :: xs => x :: normalizeClock n xs

def initClocks (rows : List (List Nat)) : List (List Nat) :=
  rows.map (normalizeClock rows.length)

def getClock (clocks : List (List Nat)) (idx : Nat) : List Nat :=
  match clocks, idx with
  | [], _ => []
  | c :: _, 0 => c
  | _ :: cs, i + 1 => getClock cs i

def setClock (clocks : List (List Nat)) (idx : Nat) (val : List Nat) : List (List Nat) :=
  match clocks, idx with
  | [], _ => []
  | _ :: cs, 0 => val :: cs
  | c :: cs, i + 1 => c :: setClock cs i val

def safeSucc (v : Nat) : Nat :=
  if v < OracleWire.maxSafeInt then v + 1 else v

def tickAt : List Nat → Nat → List Nat
  | [], _ => []
  | x :: xs, 0 => safeSucc x :: xs
  | x :: xs, i + 1 => x :: tickAt xs i

def mergeClocks : List Nat → List Nat → List Nat
  | [], [] => []
  | x :: xs, y :: ys => Nat.max x y :: mergeClocks xs ys
  | x :: xs, [] => x :: xs
  | [], y :: ys => y :: ys

def leClock : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => decide (x ≤ y) && leClock xs ys
  | _, _ => false

def compareClocks (a b : List Nat) : CausalOrder :=
  let aLeB := leClock a b
  let bLeA := leClock b a
  if aLeB && bLeA then CausalOrder.equal
  else if aLeB then CausalOrder.before
  else if bLeA then CausalOrder.after
  else CausalOrder.concurrent

def step (clocks : List (List Nat)) (op : Operation) : List (List Nat) × StepResult :=
  match op.kind with
  | OpKind.tick =>
      if op.nodeA < clocks.length then
        let nextClock := tickAt (getClock clocks op.nodeA) op.nodeA
        ( setClock clocks op.nodeA nextClock
        , { kind := OpKind.tick
            nodeA := op.nodeA
            nodeB := op.nodeB
            applied := true
            order := none
            clock := nextClock } )
      else
        ( clocks
        , { kind := OpKind.tick
            nodeA := op.nodeA
            nodeB := op.nodeB
            applied := false
            order := none
            clock := [] } )
  | OpKind.merge =>
      if op.nodeA < clocks.length && op.nodeB < clocks.length then
        let merged := mergeClocks (getClock clocks op.nodeA) (getClock clocks op.nodeB)
        ( setClock clocks op.nodeA merged
        , { kind := OpKind.merge
            nodeA := op.nodeA
            nodeB := op.nodeB
            applied := true
            order := none
            clock := merged } )
      else
        ( clocks
        , { kind := OpKind.merge
            nodeA := op.nodeA
            nodeB := op.nodeB
            applied := false
            order := none
            clock := [] } )
  | OpKind.compare =>
      if op.nodeA < clocks.length && op.nodeB < clocks.length then
        let ca := getClock clocks op.nodeA
        let cb := getClock clocks op.nodeB
        let ord := compareClocks ca cb
        ( clocks
        , { kind := OpKind.compare
            nodeA := op.nodeA
            nodeB := op.nodeB
            applied := true
            order := some ord
            clock := ca } )
      else
        ( clocks
        , { kind := OpKind.compare
            nodeA := op.nodeA
            nodeB := op.nodeB
            applied := false
            order := none
            clock := [] } )

def runSteps (clocks : List (List Nat)) : List Operation → List (List Nat) × List StepResult
  | [] => (clocks, [])
  | op :: ops =>
      let (clocks', res) := step clocks op
      let (finalClocks, results) := runSteps clocks' ops
      (finalClocks, res :: results)

def countApplied (steps : List StepResult) : Nat :=
  (steps.filter (fun s => s.applied)).length

def countOrder (target : CausalOrder) (steps : List StepResult) : Nat :=
  (steps.filter (fun s => decide (s.order = some target))).length

def evaluate (input : SpecInput) : SpecOutput :=
  let init := initClocks input.initialClocks
  let (finalClocks, steps) := runSteps init input.operations
  { nodeCount := input.initialClocks.length
    finalClocks := finalClocks
    steps := steps
    appliedCount := countApplied steps
    beforeCount := countOrder CausalOrder.before steps
    afterCount := countOrder CausalOrder.after steps
    equalCount := countOrder CausalOrder.equal steps
    concurrentCount := countOrder CausalOrder.concurrent steps }

def evalWireJson (j : Lean.Json) : Except String Lean.Json := do
  OracleWire.checkExactKeys "payload" ["initialClocks", "operations"] j
  let clocksJson ← OracleWire.getObjField "payload" "initialClocks" j
  let rows ← OracleWire.getArrElems "initialClocks" clocksJson
  for (rowJson, rowIdx) in rows.zipIdx do
    let cols ← OracleWire.getArrElems s!"initialClocks[{rowIdx}]" rowJson
    for (colJson, colIdx) in cols.zipIdx do
      let val ← colJson.getNat?
      OracleWire.checkSafeNat s!"initialClocks[{rowIdx}][{colIdx}]" val
  let opsJson ← OracleWire.getObjField "payload" "operations" j
  let ops ← OracleWire.getArrElems "operations" opsJson
  for (opJson, idx) in ops.zipIdx do
    let ctx := s!"operations[{idx}]"
    OracleWire.checkExactKeys ctx ["kind", "nodeA", "nodeB"] opJson
    OracleWire.requireStrField ctx "kind" opJson
    let _ ← OracleWire.getObjField ctx "kind" opJson
    let nodeA ← (← OracleWire.getObjField ctx "nodeA" opJson).getNat?
    OracleWire.checkSafeNat s!"{ctx}.nodeA" nodeA
    let nodeB ← (← OracleWire.getObjField ctx "nodeB" opJson).getNat?
    OracleWire.checkSafeNat s!"{ctx}.nodeB" nodeB
  let input ← Lean.fromJson? (α := SpecInput) j
  pure (Lean.toJson (evaluate input))

example :
    evaluate
      { initialClocks := [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
        operations :=
          [ { kind := OpKind.tick, nodeA := 0, nodeB := 0 }
          , { kind := OpKind.tick, nodeA := 1, nodeB := 0 }
          , { kind := OpKind.compare, nodeA := 0, nodeB := 1 }
          , { kind := OpKind.merge, nodeA := 2, nodeB := 0 }
          , { kind := OpKind.compare, nodeA := 2, nodeB := 0 }
          , { kind := OpKind.compare, nodeA := 2, nodeB := 2 }
          , { kind := OpKind.merge, nodeA := 2, nodeB := 1 }
          , { kind := OpKind.tick, nodeA := 2, nodeB := 0 }
          , { kind := OpKind.compare, nodeA := 0, nodeB := 2 }
          , { kind := OpKind.compare, nodeA := 1, nodeB := 2 }
          , { kind := OpKind.tick, nodeA := 2, nodeB := 0 }
          , { kind := OpKind.compare, nodeA := 0, nodeB := 2 } ] } =
      { nodeCount := 3
        finalClocks := [[1, 0, 0], [0, 1, 0], [1, 1, 2]]
        steps :=
          [ { kind := OpKind.tick, nodeA := 0, nodeB := 0, applied := true, order := none, clock := [1, 0, 0] }
          , { kind := OpKind.tick, nodeA := 1, nodeB := 0, applied := true, order := none, clock := [0, 1, 0] }
          , { kind := OpKind.compare, nodeA := 0, nodeB := 1, applied := true, order := some CausalOrder.concurrent, clock := [1, 0, 0] }
          , { kind := OpKind.merge, nodeA := 2, nodeB := 0, applied := true, order := none, clock := [1, 0, 0] }
          , { kind := OpKind.compare, nodeA := 2, nodeB := 0, applied := true, order := some CausalOrder.equal, clock := [1, 0, 0] }
          , { kind := OpKind.compare, nodeA := 2, nodeB := 2, applied := true, order := some CausalOrder.equal, clock := [1, 0, 0] }
          , { kind := OpKind.merge, nodeA := 2, nodeB := 1, applied := true, order := none, clock := [1, 1, 0] }
          , { kind := OpKind.tick, nodeA := 2, nodeB := 0, applied := true, order := none, clock := [1, 1, 1] }
          , { kind := OpKind.compare, nodeA := 0, nodeB := 2, applied := true, order := some CausalOrder.before, clock := [1, 0, 0] }
          , { kind := OpKind.compare, nodeA := 1, nodeB := 2, applied := true, order := some CausalOrder.before, clock := [0, 1, 0] }
          , { kind := OpKind.tick, nodeA := 2, nodeB := 0, applied := true, order := none, clock := [1, 1, 2] }
          , { kind := OpKind.compare, nodeA := 0, nodeB := 2, applied := true, order := some CausalOrder.before, clock := [1, 0, 0] } ]
        appliedCount := 12
        beforeCount := 3
        afterCount := 0
        equalCount := 2
        concurrentCount := 1 } := by
  decide

example :
    evaluate
      { initialClocks := [[9007199254740991, 2, 99], [1]]
        operations :=
          [ { kind := OpKind.tick, nodeA := 0, nodeB := 0 }
          , { kind := OpKind.tick, nodeA := 5, nodeB := 0 }
          , { kind := OpKind.merge, nodeA := 1, nodeB := 0 }
          , { kind := OpKind.tick, nodeA := 1, nodeB := 0 }
          , { kind := OpKind.compare, nodeA := 1, nodeB := 0 } ] } =
      { nodeCount := 2
        finalClocks := [[9007199254740991, 2], [9007199254740991, 3]]
        steps :=
          [ { kind := OpKind.tick, nodeA := 0, nodeB := 0, applied := true, order := none, clock := [9007199254740991, 2] }
          , { kind := OpKind.tick, nodeA := 5, nodeB := 0, applied := false, order := none, clock := [] }
          , { kind := OpKind.merge, nodeA := 1, nodeB := 0, applied := true, order := none, clock := [9007199254740991, 2] }
          , { kind := OpKind.tick, nodeA := 1, nodeB := 0, applied := true, order := none, clock := [9007199254740991, 3] }
          , { kind := OpKind.compare, nodeA := 1, nodeB := 0, applied := true, order := some CausalOrder.after, clock := [9007199254740991, 3] } ]
        appliedCount := 4
        beforeCount := 0
        afterCount := 1
        equalCount := 0
        concurrentCount := 0 } := by
  decide

example :
    evaluate
      { initialClocks := []
        operations :=
          [ { kind := OpKind.tick, nodeA := 0, nodeB := 0 }
          , { kind := OpKind.merge, nodeA := 0, nodeB := 0 }
          , { kind := OpKind.compare, nodeA := 0, nodeB := 0 } ] } =
      { nodeCount := 0
        finalClocks := []
        steps :=
          [ { kind := OpKind.tick, nodeA := 0, nodeB := 0, applied := false, order := none, clock := [] }
          , { kind := OpKind.merge, nodeA := 0, nodeB := 0, applied := false, order := none, clock := [] }
          , { kind := OpKind.compare, nodeA := 0, nodeB := 0, applied := false, order := none, clock := [] } ]
        appliedCount := 0
        beforeCount := 0
        afterCount := 0
        equalCount := 0
        concurrentCount := 0 } := by
  decide

example :
    evaluate
      { initialClocks := [[2, 5], [7, 1]]
        operations :=
          [ { kind := OpKind.compare, nodeA := 0, nodeB := 1 }
          , { kind := OpKind.merge, nodeA := 0, nodeB := 1 }
          , { kind := OpKind.compare, nodeA := 0, nodeB := 1 }
          , { kind := OpKind.compare, nodeA := 1, nodeB := 0 } ] } =
      { nodeCount := 2
        finalClocks := [[7, 5], [7, 1]]
        steps :=
          [ { kind := OpKind.compare, nodeA := 0, nodeB := 1, applied := true, order := some CausalOrder.concurrent, clock := [2, 5] }
          , { kind := OpKind.merge, nodeA := 0, nodeB := 1, applied := true, order := none, clock := [7, 5] }
          , { kind := OpKind.compare, nodeA := 0, nodeB := 1, applied := true, order := some CausalOrder.after, clock := [7, 5] }
          , { kind := OpKind.compare, nodeA := 1, nodeB := 0, applied := true, order := some CausalOrder.before, clock := [7, 1] } ]
        appliedCount := 4
        beforeCount := 1
        afterCount := 1
        equalCount := 0
        concurrentCount := 1 } := by
  decide

private theorem leClock_refl (a : List Nat) : leClock a a = true := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [leClock, ih]

private theorem leClock_antisymm (a b : List Nat) (hab : leClock a b = true) (hba : leClock b a = true) :
    a = b := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => rfl
      | cons _ _ => simp [leClock] at hab
  | cons x xs ih =>
      cases b with
      | nil => simp [leClock] at hab
      | cons y ys =>
          simp only [leClock, Bool.and_eq_true, decide_eq_true_eq] at hab hba
          have hxy : x = y := Nat.le_antisymm hab.1 hba.1
          subst hxy
          congr 1
          exact ih ys hab.2 hba.2

private theorem normalizeClock_length (n : Nat) (xs : List Nat) :
    (normalizeClock n xs).length = n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
      cases xs with
      | nil => simp [normalizeClock, ih]
      | cons x rest => simp [normalizeClock, ih]

private theorem getClock_length (clocks : List (List Nat)) (n idx : Nat)
    (hrows : ∀ c ∈ clocks, c.length = n) (hidx : idx < clocks.length) :
    (getClock clocks idx).length = n := by
  induction clocks generalizing idx with
  | nil => simp at hidx
  | cons c cs ih =>
      cases idx with
      | zero => exact hrows c (by simp)
      | succ i =>
          apply ih i
          · intro x hx
            exact hrows x (by simp [hx])
          · simp only [List.length_cons] at hidx
            omega

private theorem setClock_length (clocks : List (List Nat)) (idx : Nat) (val : List Nat) :
    (setClock clocks idx val).length = clocks.length := by
  induction clocks generalizing idx with
  | nil => rfl
  | cons c cs ih =>
      cases idx with
      | zero => rfl
      | succ i => simp [setClock, ih]

private theorem setClock_mem (clocks : List (List Nat)) (idx n : Nat) (val : List Nat)
    (hrows : ∀ c ∈ clocks, c.length = n) (hval : val.length = n) :
    ∀ c ∈ setClock clocks idx val, c.length = n := by
  induction clocks generalizing idx with
  | nil =>
      intro y hy
      simp [setClock] at hy
  | cons hd tl ih =>
      cases idx with
      | zero =>
          intro y hy
          simp only [setClock, List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact hval
          · exact hrows y (by simp [hy])
      | succ i =>
          intro y hy
          simp only [setClock, List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact hrows y (by simp)
          · exact ih i (fun z hz => hrows z (by simp [hz])) y hy

private theorem tickAt_length (c : List Nat) (idx : Nat) :
    (tickAt c idx).length = c.length := by
  induction c generalizing idx with
  | nil => rfl
  | cons x xs ih =>
      cases idx with
      | zero => rfl
      | succ i => simp [tickAt, ih]

private theorem mergeClocks_length (a b : List Nat) (ha : a.length = n) (hb : b.length = n) :
    (mergeClocks a b).length = n := by
  induction a generalizing b n with
  | nil =>
      cases b with
      | nil => simpa [mergeClocks] using ha
      | cons _ _ =>
          simp only [List.length_nil] at ha
          simp only [List.length_cons] at hb
          omega
  | cons x xs ih =>
      cases b with
      | nil =>
          simp only [List.length_cons] at ha
          simp only [List.length_nil] at hb
          omega
      | cons y ys =>
          cases n with
          | zero => simp at ha
          | succ k =>
              simp only [List.length_cons, Nat.succ.injEq] at ha hb
              simp [mergeClocks, ih ys ha hb]

private theorem step_preserves_dims (clocks : List (List Nat)) (op : Operation) (n : Nat)
    (hrows : ∀ c ∈ clocks, c.length = n) :
    (step clocks op).1.length = clocks.length ∧
      (∀ c ∈ (step clocks op).1, c.length = n) := by
  unfold step
  cases hkind : op.kind with
  | tick =>
      dsimp only
      split
      · rename_i hlt
        refine ⟨setClock_length _ _ _, setClock_mem _ _ n _ hrows ?_⟩
        rw [tickAt_length]
        exact getClock_length clocks n op.nodeA hrows hlt
      · exact ⟨rfl, hrows⟩
  | merge =>
      dsimp only
      split
      · rename_i hboth
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hboth
        refine ⟨setClock_length _ _ _, setClock_mem _ _ n _ hrows ?_⟩
        exact mergeClocks_length _ _
          (getClock_length clocks n op.nodeA hrows hboth.1)
          (getClock_length clocks n op.nodeB hrows hboth.2)
      · exact ⟨rfl, hrows⟩
  | compare =>
      dsimp only
      split <;> exact ⟨rfl, hrows⟩

private theorem runSteps_preserves_dims_and_len (clocks : List (List Nat)) (ops : List Operation) (n : Nat)
    (hrows : ∀ c ∈ clocks, c.length = n) :
    (runSteps clocks ops).1.length = clocks.length ∧
      (∀ c ∈ (runSteps clocks ops).1, c.length = n) ∧
      (runSteps clocks ops).2.length = ops.length := by
  induction ops generalizing clocks with
  | nil => exact ⟨rfl, hrows, rfl⟩
  | cons op ops ih =>
      have ⟨hlen, hmem⟩ := step_preserves_dims clocks op n hrows
      have ⟨ihLen, ihMem, ihSteps⟩ := ih (step clocks op).1 hmem
      refine ⟨?_, ?_, ?_⟩
      · simp [runSteps, ihLen, hlen]
      · simpa [runSteps] using ihMem
      · simp [runSteps, ihSteps]

private theorem step_order_implies_applied (clocks : List (List Nat)) (op : Operation) :
    (step clocks op).2.order.isSome → (step clocks op).2.applied = true := by
  unfold step
  cases op.kind <;> dsimp only <;> split <;> simp

private theorem runSteps_order_implies_applied (clocks : List (List Nat)) (ops : List Operation) :
    ∀ s ∈ (runSteps clocks ops).2, s.order.isSome → s.applied = true := by
  induction ops generalizing clocks with
  | nil =>
      intro s hs
      simp [runSteps] at hs
  | cons op ops ih =>
      intro s hs hord
      simp only [runSteps, List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact step_order_implies_applied clocks op hord
      · exact ih (step clocks op).1 s hs hord

private theorem countOrder_sum_le_applied (steps : List StepResult)
    (hord : ∀ s ∈ steps, s.order.isSome → s.applied = true) :
    countOrder CausalOrder.before steps + countOrder CausalOrder.after steps +
        countOrder CausalOrder.equal steps + countOrder CausalOrder.concurrent steps ≤
      countApplied steps ∧
      countApplied steps ≤ steps.length := by
  induction steps with
  | nil => simp [countOrder, countApplied]
  | cons s ss ih =>
      have hss : ∀ x ∈ ss, x.order.isSome → x.applied = true :=
        fun x hx => hord x (by simp [hx])
      have ih1 := (ih hss).1
      have ih2 := (ih hss).2
      simp only [countOrder, countApplied] at ih1 ih2 ⊢
      cases ha : s.applied
      · cases ho : s.order with
        | none =>
            simp only [List.filter_cons, ha, ho, Bool.false_eq_true, ↓reduceIte,
              reduceCtorEq, decide_false, List.length_cons]
            omega
        | some ord =>
            have hcontra := hord s (by simp) (by simp [ho])
            simp [ha] at hcontra
      · cases ho : s.order with
        | none =>
            simp only [List.filter_cons, ha, ho, ↓reduceIte, reduceCtorEq,
              decide_false, List.length_cons]
            omega
        | some ord =>
            cases ord <;>
              simp only [List.filter_cons, ha, ho, ↓reduceIte, decide_true, Option.some.injEq,
                reduceCtorEq, decide_false, List.length_cons] <;>
              omega

theorem compareClocks_refl (a : List Nat) :
    compareClocks a a = CausalOrder.equal := by
  unfold compareClocks
  simp [leClock_refl]

theorem mergeClocks_comm (a b : List Nat) :
    mergeClocks a b = mergeClocks b a := by
  induction a generalizing b with
  | nil =>
      cases b <;> rfl
  | cons x xs ih =>
      cases b with
      | nil => rfl
      | cons y ys => simp [mergeClocks, Nat.max_comm, ih]

theorem mergeClocks_idem (a : List Nat) :
    mergeClocks a a = a := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [mergeClocks, ih]

theorem mergeClocks_assoc (a b c : List Nat) :
    mergeClocks (mergeClocks a b) c = mergeClocks a (mergeClocks b c) := by
  induction a generalizing b c with
  | nil =>
      cases b <;> cases c <;> rfl
  | cons x xs ih =>
      cases b with
      | nil =>
          cases c <;> rfl
      | cons y ys =>
          cases c with
          | nil => rfl
          | cons z zs => simp [mergeClocks, Nat.max_assoc, ih]

theorem compareClocks_eq_iff (a b : List Nat) :
    compareClocks a b = CausalOrder.equal ↔ a = b := by
  constructor
  · intro h
    unfold compareClocks at h
    cases hab : leClock a b <;> cases hba : leClock b a <;> simp [hab, hba] at h
    exact leClock_antisymm a b hab hba
  · intro h
    subst h
    exact compareClocks_refl a

theorem compareClocks_before_after (a b : List Nat) :
    compareClocks a b = CausalOrder.before ↔ compareClocks b a = CausalOrder.after := by
  unfold compareClocks
  cases hab : leClock a b <;> cases hba : leClock b a <;> simp

theorem leClock_merge_left (a b : List Nat) (hlen : a.length = b.length) :
    leClock a (mergeClocks a b) = true := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases b with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp [mergeClocks, leClock, Nat.le_max_left, ih ys hlen]

theorem leClock_merge_right (a b : List Nat) (hlen : a.length = b.length) :
    leClock b (mergeClocks a b) = true := by
  rw [mergeClocks_comm]
  exact leClock_merge_left b a hlen.symm

theorem evaluate_dimensions (input : SpecInput) :
    (evaluate input).nodeCount = input.initialClocks.length ∧
      (evaluate input).finalClocks.length = input.initialClocks.length ∧
      (∀ c ∈ (evaluate input).finalClocks, c.length = input.initialClocks.length) := by
  unfold evaluate
  have hinitLen : (initClocks input.initialClocks).length = input.initialClocks.length := by
    simp [initClocks]
  have hinitRows : ∀ c ∈ initClocks input.initialClocks, c.length = input.initialClocks.length := by
    intro c hc
    simp only [initClocks, List.mem_map] at hc
    rcases hc with ⟨row, _, rfl⟩
    exact normalizeClock_length input.initialClocks.length row
  have ⟨hlen, hmem, _⟩ :=
    runSteps_preserves_dims_and_len (initClocks input.initialClocks) input.operations
      input.initialClocks.length hinitRows
  refine ⟨rfl, ?_, hmem⟩
  simpa [hinitLen] using hlen

theorem evaluate_trace_accounting (input : SpecInput) :
    (evaluate input).steps.length = input.operations.length ∧
      (evaluate input).beforeCount + (evaluate input).afterCount +
          (evaluate input).equalCount + (evaluate input).concurrentCount ≤
        (evaluate input).appliedCount ∧
      (evaluate input).appliedCount ≤ input.operations.length := by
  unfold evaluate
  have hinitRows : ∀ c ∈ initClocks input.initialClocks, c.length = input.initialClocks.length := by
    intro c hc
    simp only [initClocks, List.mem_map] at hc
    rcases hc with ⟨row, _, rfl⟩
    exact normalizeClock_length input.initialClocks.length row
  have ⟨_, _, hstepsLen⟩ :=
    runSteps_preserves_dims_and_len (initClocks input.initialClocks) input.operations
      input.initialClocks.length hinitRows
  have hcounts :=
    countOrder_sum_le_applied (runSteps (initClocks input.initialClocks) input.operations).2
      (runSteps_order_implies_applied (initClocks input.initialClocks) input.operations)
  refine ⟨hstepsLen, hcounts.1, ?_⟩
  simpa [hstepsLen] using hcounts.2

/-- An operation is applied exactly when every node that it names exists. One that is not applied
shows no order and no clock. -/
theorem evaluate_applied_iff_nodes_exist (input : SpecInput) :
    ∀ s ∈ (evaluate input).steps,
      (s.applied = true ↔ s.nodeA < input.initialClocks.length ∧
        (s.kind ≠ OpKind.tick → s.nodeB < input.initialClocks.length)) ∧
      (s.applied = false → s.order = none ∧ s.clock = []) := by
  have hset : ∀ (cs : List (List Nat)) (i : Nat) (v : List Nat),
      (setClock cs i v).length = cs.length := setClock_length
  have hstep : ∀ (cs : List (List Nat)) (op : Operation),
      (step cs op).1.length = cs.length ∧
      ((step cs op).2.applied = true ↔ (step cs op).2.nodeA < cs.length ∧
        ((step cs op).2.kind ≠ OpKind.tick → (step cs op).2.nodeB < cs.length)) ∧
      ((step cs op).2.applied = false → (step cs op).2.order = none ∧ (step cs op).2.clock = []) := by
    intro cs op
    cases hk : op.kind <;> simp only [step, hk] <;> split <;> simp_all
  have hrun : ∀ (ops : List Operation) (cs : List (List Nat)),
      ∀ s ∈ (runSteps cs ops).2,
        (s.applied = true ↔ s.nodeA < cs.length ∧ (s.kind ≠ OpKind.tick → s.nodeB < cs.length)) ∧
        (s.applied = false → s.order = none ∧ s.clock = []) := by
    intro ops
    induction ops with
    | nil => intro cs s hs; simp [runSteps] at hs
    | cons op rest ih =>
      intro cs s hs
      simp only [runSteps, List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact (hstep cs op).2
      · have h := ih (step cs op).1 s hs
        rwa [(hstep cs op).1] at h
  intro s hs
  have h := hrun input.operations (initClocks input.initialClocks) s hs
  simpa [initClocks] using h

private theorem normalizeClock_eq (n : Nat) (c : List Nat) :
    normalizeClock n c = c.take n ++ List.replicate (n - c.length) 0 := by
  induction n generalizing c with
  | zero => simp [normalizeClock]
  | succ n ih =>
    cases c with
    | nil => simp [normalizeClock, ih, List.replicate_succ]
    | cons x xs => simp [normalizeClock, ih]

/-- At the start, each clock is cut to one counter for each node, or filled up with zeros. -/
theorem evaluate_start_clocks (input : SpecInput) (hops : input.operations = []) :
    (evaluate input).finalClocks = input.initialClocks.map (fun c =>
      c.take input.initialClocks.length ++
        List.replicate (input.initialClocks.length - c.length) 0) := by
  simp [evaluate, hops, runSteps, initClocks, normalizeClock_eq]

end Specs.VectorClock
