import Lean.Data.Json
import Specs.OracleWire

namespace Specs.EdfScheduler

open Lean (FromJson ToJson)

structure TaskSpec where
  taskId : Nat
  deadline : Nat
  execTime : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure ExecSlice where
  taskId : Nat
  deadline : Nat
  ranTicks : Nat
  remainingAfter : Nat
  finished : Bool
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  tasks : List TaskSpec
  stepTicks : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  slices : List ExecSlice
  completedTaskIds : List Nat
  remainingTasks : List TaskSpec
  ticksExecuted : Nat
  idleTicks : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

def filterActive : List TaskSpec → List TaskSpec
  | [] => []
  | t :: ts => if 0 < t.execTime then t :: filterActive ts else filterActive ts

def taskLeBool (a b : TaskSpec) : Bool :=
  a.deadline < b.deadline || (a.deadline == b.deadline && a.taskId ≤ b.taskId)

def insertSorted (t : TaskSpec) : List TaskSpec → List TaskSpec
  | [] => [t]
  | x :: xs => if taskLeBool t x then t :: x :: xs else x :: insertSorted t xs

def sortTasks : List TaskSpec → List TaskSpec
  | [] => []
  | x :: xs => insertSorted x (sortTasks xs)

def totalExec : List TaskSpec → Nat
  | [] => 0
  | t :: ts => t.execTime + totalExec ts

structure RunResult where
  slices : List ExecSlice
  completedTaskIds : List Nat
  remainingTasks : List TaskSpec
  ticksExecuted : Nat
  idleTicks : Nat
  deriving Repr, DecidableEq

def runBudget (budget : Nat) : List TaskSpec → RunResult
  | [] =>
      { slices := []
        completedTaskIds := []
        remainingTasks := []
        ticksExecuted := 0
        idleTicks := budget }
  | t :: rest =>
      if budget == 0 then
        { slices := []
          completedTaskIds := []
          remainingTasks := t :: rest
          ticksExecuted := 0
          idleTicks := 0 }
      else if t.execTime ≤ budget then
        let ran := t.execTime
        let slice : ExecSlice :=
          { taskId := t.taskId
            deadline := t.deadline
            ranTicks := ran
            remainingAfter := 0
            finished := true }
        let tail := runBudget (budget - ran) rest
        { slices := slice :: tail.slices
          completedTaskIds := t.taskId :: tail.completedTaskIds
          remainingTasks := tail.remainingTasks
          ticksExecuted := ran + tail.ticksExecuted
          idleTicks := tail.idleTicks }
      else
        let rem := t.execTime - budget
        let slice : ExecSlice :=
          { taskId := t.taskId
            deadline := t.deadline
            ranTicks := budget
            remainingAfter := rem
            finished := false }
        let updatedTask : TaskSpec := { t with execTime := rem }
        { slices := [slice]
          completedTaskIds := []
          remainingTasks := updatedTask :: rest
          ticksExecuted := budget
          idleTicks := 0 }

def evaluate (input : SpecInput) : SpecOutput :=
  let queue := sortTasks (filterActive input.tasks)
  let res := runBudget input.stepTicks queue
  { slices := res.slices
    completedTaskIds := res.completedTaskIds
    remainingTasks := res.remainingTasks
    ticksExecuted := res.ticksExecuted
    idleTicks := res.idleTicks }

private def checkSafeNatField (ctx : String) (field : String) (j : Lean.Json) : Except String Unit := do
  let val ← OracleWire.getObjField ctx field j
  let n ← Lean.fromJson? (α := Nat) val
  OracleWire.checkSafeNat s!"{ctx}.{field}" n

def evalWireJson (j : Lean.Json) : Except String Lean.Json := do
  OracleWire.checkExactKeys "payload" ["tasks", "stepTicks"] j
  let tasksJson ← OracleWire.getObjField "payload" "tasks" j
  let taskElems ← OracleWire.getArrElems "tasks" tasksJson
  for (item, idx) in taskElems.zipIdx do
    let ctx := s!"tasks[{idx}]"
    OracleWire.checkExactKeys ctx ["taskId", "deadline", "execTime"] item
    checkSafeNatField ctx "taskId" item
    checkSafeNatField ctx "deadline" item
    checkSafeNatField ctx "execTime" item
  checkSafeNatField "payload" "stepTicks" j
  let input ← Lean.fromJson? (α := SpecInput) j
  pure (Lean.toJson (evaluate input))

example :
    evaluate
      { tasks :=
          [ { taskId := 20, deadline := 10, execTime := 3 }
          , { taskId := 10, deadline := 5, execTime := 2 }
          , { taskId := 5, deadline := 10, execTime := 4 }
          , { taskId := 99, deadline := 1, execTime := 0 } ]
        stepTicks := 7 } =
      { slices :=
          [ { taskId := 10, deadline := 5, ranTicks := 2, remainingAfter := 0, finished := true }
          , { taskId := 5, deadline := 10, ranTicks := 4, remainingAfter := 0, finished := true }
          , { taskId := 20, deadline := 10, ranTicks := 1, remainingAfter := 2, finished := false } ]
        completedTaskIds := [10, 5]
        remainingTasks := [ { taskId := 20, deadline := 10, execTime := 2 } ]
        ticksExecuted := 7
        idleTicks := 0 } := by
  decide

example :
    evaluate
      { tasks := [ { taskId := 3, deadline := 4, execTime := 3 } ]
        stepTicks := 10 } =
      { slices :=
          [ { taskId := 3, deadline := 4, ranTicks := 3, remainingAfter := 0, finished := true } ]
        completedTaskIds := [3]
        remainingTasks := []
        ticksExecuted := 3
        idleTicks := 7 } := by
  decide

example :
    evaluate
      { tasks :=
          [ { taskId := 8, deadline := 2, execTime := 5 }
          , { taskId := 2, deadline := 2, execTime := 0 } ]
        stepTicks := 0 } =
      { slices := []
        completedTaskIds := []
        remainingTasks := [ { taskId := 8, deadline := 2, execTime := 5 } ]
        ticksExecuted := 0
        idleTicks := 0 } := by
  decide

example :
    evaluate
      { tasks :=
          [ { taskId := 1, deadline := 9007199254740991, execTime := 9007199254740991 } ]
        stepTicks := 9007199254740990 } =
      { slices :=
          [ { taskId := 1, deadline := 9007199254740991, ranTicks := 9007199254740990, remainingAfter := 1, finished := false } ]
        completedTaskIds := []
        remainingTasks := [ { taskId := 1, deadline := 9007199254740991, execTime := 1 } ]
        ticksExecuted := 9007199254740990
        idleTicks := 0 } := by
  decide

def TaskLe (a b : TaskSpec) : Prop :=
  a.deadline < b.deadline ∨ (a.deadline = b.deadline ∧ a.taskId ≤ b.taskId)

inductive TaskSorted : List TaskSpec → Prop where
  | nil : TaskSorted []
  | single (x : TaskSpec) : TaskSorted [x]
  | cons {x y : TaskSpec} {rest : List TaskSpec} :
      TaskLe x y → TaskSorted (y :: rest) → TaskSorted (x :: y :: rest)

private theorem taskLeBool_true_iff (a b : TaskSpec) :
    taskLeBool a b = true ↔ TaskLe a b := by
  simp [taskLeBool, TaskLe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]

private theorem taskLe_total_neg {a b : TaskSpec} (h : ¬ TaskLe a b) : TaskLe b a := by
  unfold TaskLe at *
  by_cases hlt : b.deadline < a.deadline
  · exact Or.inl hlt
  · by_cases heq : b.deadline = a.deadline
    · right
      refine ⟨heq, ?_⟩
      have hnot : ¬ a.taskId ≤ b.taskId := fun hle => h (Or.inr ⟨heq.symm, hle⟩)
      exact Nat.le_of_lt (Nat.lt_of_not_le hnot)
    · exfalso
      apply h
      left
      omega

private theorem taskLe_trans {a b c : TaskSpec} (hab : TaskLe a b) (hbc : TaskLe b c) :
    TaskLe a c := by
  rcases hab with h1 | ⟨hd1, hi1⟩ <;> rcases hbc with h2 | ⟨hd2, hi2⟩
  · exact Or.inl (Nat.lt_trans h1 h2)
  · exact Or.inl (hd2 ▸ h1)
  · exact Or.inl (hd1.symm ▸ h2)
  · exact Or.inr ⟨hd1.trans hd2, Nat.le_trans hi1 hi2⟩

private theorem taskSorted_head_le_all {x : TaskSpec} {xs : List TaskSpec}
    (hs : TaskSorted (x :: xs)) : ∀ y ∈ x :: xs, TaskLe x y := by
  induction xs generalizing x with
  | nil =>
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy
      exact Or.inr ⟨rfl, Nat.le_refl _⟩
  | cons z zs ih =>
      cases hs with
      | cons hxz htail =>
          intro y hy
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hrest
          · exact Or.inr ⟨rfl, Nat.le_refl _⟩
          · exact taskLe_trans hxz (ih htail y (List.mem_cons.mpr hrest))

private theorem taskSorted_tail {x : TaskSpec} {xs : List TaskSpec}
    (hs : TaskSorted (x :: xs)) : TaskSorted xs := by
  cases hs with
  | single _ => exact TaskSorted.nil
  | cons _ htail => exact htail

private theorem filterActive_props (xs : List TaskSpec) :
    (∀ t ∈ filterActive xs, 0 < t.execTime) ∧ totalExec (filterActive xs) = totalExec xs := by
  induction xs with
  | nil => exact ⟨fun _ h => False.elim (List.not_mem_nil h), rfl⟩
  | cons x rest ih =>
      simp only [filterActive]
      by_cases hpos : 0 < x.execTime
      · simp only [hpos, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · intro t ht
          simp only [List.mem_cons] at ht
          rcases ht with rfl | htail
          · exact hpos
          · exact ih.1 t htail
        · simp [totalExec, ih.2]
      · simp only [hpos, ↓reduceIte]
        have hx0 : x.execTime = 0 := by omega
        refine ⟨ih.1, ?_⟩
        simp [totalExec, hx0, ih.2]

private theorem insertSorted_mem (t : TaskSpec) (xs : List TaskSpec) :
    ∀ u, u ∈ insertSorted t xs ↔ u = t ∨ u ∈ xs := by
  induction xs with
  | nil =>
      intro u
      simp [insertSorted]
  | cons x rest ih =>
      intro u
      simp only [insertSorted]
      split
      · simp [List.mem_cons]
      · simp [List.mem_cons, ih u, or_left_comm]

private theorem insertSorted_totalExec (t : TaskSpec) (xs : List TaskSpec) :
    totalExec (insertSorted t xs) = t.execTime + totalExec xs := by
  induction xs with
  | nil => simp [insertSorted, totalExec]
  | cons x rest ih =>
      simp only [insertSorted]
      split
      · simp [totalExec]
      · simp [totalExec, ih]
        omega

private theorem insertSorted_sorted (t : TaskSpec) (xs : List TaskSpec)
    (hs : TaskSorted xs) : TaskSorted (insertSorted t xs) := by
  induction xs with
  | nil =>
      exact TaskSorted.single t
  | cons x rest ih =>
      simp only [insertSorted]
      by_cases hle : taskLeBool t x
      · simp only [hle, ↓reduceIte]
        exact TaskSorted.cons ((taskLeBool_true_iff t x).mp hle) hs
      · simp only [hle, Bool.false_eq_true, ↓reduceIte]
        have hxt : TaskLe x t := taskLe_total_neg (fun h => hle ((taskLeBool_true_iff t x).mpr h))
        have htail_sorted := ih (taskSorted_tail hs)
        cases hins : insertSorted t rest with
        | nil =>
            exfalso
            have hmem := (insertSorted_mem t rest t).mpr (Or.inl rfl)
            rw [hins] at hmem
            exact List.not_mem_nil hmem
        | cons y ys =>
            have hy_mem : y ∈ insertSorted t rest := by rw [hins]; exact List.mem_cons_self ..
            have hy_src := (insertSorted_mem t rest y).mp hy_mem
            have hxy : TaskLe x y := by
              rcases hy_src with rfl | hrest
              · exact hxt
              · cases hs with
                | single _ => exact False.elim (List.not_mem_nil hrest)
                | cons hxz hz => exact taskLe_trans hxz (taskSorted_head_le_all hz y hrest)
            exact TaskSorted.cons hxy (hins ▸ htail_sorted)

private theorem sortTasks_mem (xs : List TaskSpec) (t : TaskSpec) :
    t ∈ sortTasks xs ↔ t ∈ xs := by
  induction xs with
  | nil => simp [sortTasks]
  | cons x rest ih =>
      simp [sortTasks, insertSorted_mem, ih]

private theorem sortTasks_totalExec (xs : List TaskSpec) :
    totalExec (sortTasks xs) = totalExec xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp [sortTasks, insertSorted_totalExec, totalExec, ih]

private theorem sortTasks_sorted (xs : List TaskSpec) : TaskSorted (sortTasks xs) := by
  induction xs with
  | nil => exact TaskSorted.nil
  | cons x rest ih => exact insertSorted_sorted x (sortTasks rest) ih

private theorem runBudget_invariants (budget : Nat) (queue : List TaskSpec)
    (hpos : ∀ t ∈ queue, 0 < t.execTime) (hsorted : TaskSorted queue) :
    let res := runBudget budget queue
    res.ticksExecuted + res.idleTicks = budget ∧
      totalExec res.remainingTasks + res.ticksExecuted = totalExec queue ∧
      (∀ t ∈ res.remainingTasks, 0 < t.execTime) ∧
      TaskSorted res.remainingTasks := by
  induction queue generalizing budget with
  | nil =>
      simp [runBudget, totalExec, TaskSorted.nil]
  | cons t rest ih =>
      simp only [runBudget]
      by_cases hb0 : budget = 0
      · subst hb0
        simp only [beq_self_eq_true, ↓reduceIte]
        exact ⟨trivial, by simp, hpos, hsorted⟩
      · have hbeq0 : (budget == 0) = false := beq_false_of_ne hb0
        simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
        by_cases hle : t.execTime ≤ budget
        · simp only [hle, ↓reduceIte]
          have hpos_rest : ∀ u ∈ rest, 0 < u.execTime :=
            fun u hu => hpos u (List.mem_cons_of_mem t hu)
          have hih := ih (budget - t.execTime) hpos_rest (taskSorted_tail hsorted)
          dsimp only at hih
          refine ⟨?_, ?_, hih.2.2.1, hih.2.2.2⟩
          · omega
          · simp only [totalExec]
            omega
        · simp only [hle, ↓reduceIte]
          have hrem_pos : 0 < t.execTime - budget := by omega
          refine ⟨by omega, ?_, ?_, ?_⟩
          · simp only [totalExec]
            omega
          · intro u hu
            simp only [List.mem_cons] at hu
            rcases hu with rfl | hrest
            · exact hrem_pos
            · exact hpos u (List.mem_cons_of_mem t hrest)
          · cases hsorted with
            | single _ => exact TaskSorted.single _
            | cons hty htail => exact TaskSorted.cons hty htail

theorem evaluate_zero_ticks (tasks : List TaskSpec) :
    evaluate { tasks := tasks, stepTicks := 0 } =
      { slices := []
        completedTaskIds := []
        remainingTasks := sortTasks (filterActive tasks)
        ticksExecuted := 0
        idleTicks := 0 } := by
  simp only [evaluate]
  cases sortTasks (filterActive tasks) <;> simp [runBudget]

theorem evaluate_empty_tasks (stepTicks : Nat) :
    evaluate { tasks := [], stepTicks := stepTicks } =
      { slices := []
        completedTaskIds := []
        remainingTasks := []
        ticksExecuted := 0
        idleTicks := stepTicks } := by
  rfl

theorem evaluate_tick_conservation (input : SpecInput) :
    (evaluate input).ticksExecuted + (evaluate input).idleTicks = input.stepTicks := by
  have hf := filterActive_props input.tasks
  have hpos : ∀ t ∈ sortTasks (filterActive input.tasks), 0 < t.execTime := by
    intro t ht
    exact hf.1 t ((sortTasks_mem _ _).mp ht)
  have hinv := runBudget_invariants input.stepTicks (sortTasks (filterActive input.tasks))
    hpos (sortTasks_sorted _)
  exact hinv.1

theorem evaluate_work_conservation (input : SpecInput) :
    totalExec (evaluate input).remainingTasks + (evaluate input).ticksExecuted =
      totalExec input.tasks := by
  have hf := filterActive_props input.tasks
  have hpos : ∀ t ∈ sortTasks (filterActive input.tasks), 0 < t.execTime := by
    intro t ht
    exact hf.1 t ((sortTasks_mem _ _).mp ht)
  have hinv := runBudget_invariants input.stepTicks (sortTasks (filterActive input.tasks))
    hpos (sortTasks_sorted _)
  simp only [evaluate]
  rw [hinv.2.1, sortTasks_totalExec, hf.2]

theorem evaluate_remaining_positive_and_sorted (input : SpecInput) :
    (∀ t ∈ (evaluate input).remainingTasks, 0 < t.execTime) ∧
      TaskSorted (evaluate input).remainingTasks := by
  have hf := filterActive_props input.tasks
  have hpos : ∀ t ∈ sortTasks (filterActive input.tasks), 0 < t.execTime := by
    intro t ht
    exact hf.1 t ((sortTasks_mem _ _).mp ht)
  have hinv := runBudget_invariants input.stepTicks (sortTasks (filterActive input.tasks))
    hpos (sortTasks_sorted _)
  exact ⟨hinv.2.2.1, hinv.2.2.2⟩

theorem step_picks_earliest_deadline (budget : Nat) (t : TaskSpec) (rest : List TaskSpec)
    (hpos_b : 0 < budget) (hsorted : TaskSorted (t :: rest)) :
    ∃ s tail,
      (runBudget budget (t :: rest)).slices = s :: tail ∧
      s.taskId = t.taskId ∧
      s.deadline = t.deadline ∧
      ∀ u ∈ t :: rest, t.deadline < u.deadline ∨ (t.deadline = u.deadline ∧ t.taskId ≤ u.taskId) := by
  have hne : budget ≠ 0 := Nat.ne_of_gt hpos_b
  have hbeq0 : (budget == 0) = false := beq_false_of_ne hne
  have hle_all := taskSorted_head_le_all hsorted
  by_cases hle : t.execTime ≤ budget
  · refine ⟨{ taskId := t.taskId, deadline := t.deadline, ranTicks := t.execTime, remainingAfter := 0, finished := true },
      (runBudget (budget - t.execTime) rest).slices, ?_, rfl, rfl, hle_all⟩
    simp [runBudget, hbeq0, hle]
  · refine ⟨{ taskId := t.taskId, deadline := t.deadline, ranTicks := budget, remainingAfter := t.execTime - budget, finished := false },
      [], ?_, rfl, rfl, hle_all⟩
    simp [runBudget, hbeq0, hle]

end Specs.EdfScheduler
