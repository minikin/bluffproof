import Lean.Data.Json
import Specs.OracleWire

namespace Specs.IntervalMerge

open Lean (FromJson ToJson)

structure Interval where
  start : Nat
  stop : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  intervals : List Interval
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  merged : List Interval
  inputCount : Nat
  keptCount : Nat
  droppedCount : Nat
  mergedCount : Nat
  totalCovered : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

def isValidInterval (iv : Interval) : Bool :=
  decide (iv.start < iv.stop)

def intervalLe (a b : Interval) : Bool :=
  decide (a.start < b.start ∨ (a.start = b.start ∧ a.stop ≤ b.stop))

def filterValid (xs : List Interval) : List Interval :=
  xs.filter isValidInterval

def insertInterval (x : Interval) : List Interval → List Interval
  | [] => [x]
  | y :: ys =>
      if intervalLe x y then
        x :: y :: ys
      else
        y :: insertInterval x ys

def sortIntervals : List Interval → List Interval
  | [] => []
  | x :: xs => insertInterval x (sortIntervals xs)

def mergeFrom (cur : Interval) : List Interval → List Interval
  | [] => [cur]
  | nxt :: rest =>
      if nxt.start ≤ cur.stop then
        mergeFrom { start := cur.start, stop := Nat.max cur.stop nxt.stop } rest
      else
        cur :: mergeFrom nxt rest

def coalesceSorted : List Interval → List Interval
  | [] => []
  | x :: xs => mergeFrom x xs

def normalizeIntervals (xs : List Interval) : List Interval :=
  coalesceSorted (sortIntervals (filterValid xs))

def rawCovered : List Interval → Nat
  | [] => 0
  | iv :: rest => (iv.stop - iv.start) + rawCovered rest

def inInterval (p : Nat) (iv : Interval) : Bool :=
  decide (iv.start ≤ p ∧ p < iv.stop)

def inAnyInterval (p : Nat) (xs : List Interval) : Bool :=
  xs.any (inInterval p)

def allValid (xs : List Interval) : Prop :=
  ∀ iv ∈ xs, iv.start < iv.stop

def allSafe (xs : List Interval) : Prop :=
  ∀ iv ∈ xs, iv.start ≤ OracleWire.maxSafeInt ∧ iv.stop ≤ OracleWire.maxSafeInt

def strictlyDisjoint : List Interval → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.stop < b.start ∧ strictlyDisjoint (b :: rest)

def evaluate (input : SpecInput) : SpecOutput :=
  let valid := filterValid input.intervals
  let merged := coalesceSorted (sortIntervals valid)
  { merged := merged
    inputCount := input.intervals.length
    keptCount := valid.length
    droppedCount := input.intervals.length - valid.length
    mergedCount := merged.length
    totalCovered := rawCovered merged }

def evalWireJson (j : Lean.Json) : Except String Lean.Json := do
  OracleWire.checkExactKeys "payload" ["intervals"] j
  let ivsJson ← OracleWire.getObjField "payload" "intervals" j
  let ivElems ← OracleWire.getArrElems "intervals" ivsJson
  for (item, idx) in ivElems.zipIdx do
    let ctx := s!"intervals[{idx}]"
    OracleWire.checkExactKeys ctx ["start", "stop"] item
    let startVal ← Lean.fromJson? (α := Nat) (← OracleWire.getObjField ctx "start" item)
    OracleWire.checkSafeNat s!"{ctx}.start" startVal
    let stopVal ← Lean.fromJson? (α := Nat) (← OracleWire.getObjField ctx "stop" item)
    OracleWire.checkSafeNat s!"{ctx}.stop" stopVal
  let input ← Lean.fromJson? (α := SpecInput) j
  pure (Lean.toJson (evaluate input))

example :
    evaluate
      { intervals :=
          [ { start := 10, stop := 15 }
          , { start := 2, stop := 5 }
          , { start := 4, stop := 4 }
          , { start := 9, stop := 3 }
          , { start := 5, stop := 8 }
          , { start := 12, stop := 14 } ] } =
      { merged := [ { start := 2, stop := 8 }, { start := 10, stop := 15 } ]
        inputCount := 6
        keptCount := 4
        droppedCount := 2
        mergedCount := 2
        totalCovered := 11 } := by
  decide

example :
    evaluate
      { intervals :=
          [ { start := 0, stop := 0 }
          , { start := 7, stop := 7 }
          , { start := 12, stop := 5 } ] } =
      { merged := []
        inputCount := 3
        keptCount := 0
        droppedCount := 3
        mergedCount := 0
        totalCovered := 0 } := by
  decide

example :
    evaluate
      { intervals :=
          [ { start := 9007199254740985, stop := 9007199254740991 }
          , { start := 0, stop := 9007199254740985 } ] } =
      { merged := [ { start := 0, stop := 9007199254740991 } ]
        inputCount := 2
        keptCount := 2
        droppedCount := 0
        mergedCount := 1
        totalCovered := 9007199254740991 } := by
  decide

example :
    evaluate
      { intervals :=
          [ { start := 3, stop := 7 }
          , { start := 3, stop := 5 }
          , { start := 8, stop := 9 }
          , { start := 1, stop := 2 } ] } =
      { merged :=
          [ { start := 1, stop := 2 }
          , { start := 3, stop := 7 }
          , { start := 8, stop := 9 } ]
        inputCount := 4
        keptCount := 4
        droppedCount := 0
        mergedCount := 3
        totalCovered := 6 } := by
  decide

private def startsFrom (low : Nat) (xs : List Interval) : Prop :=
  ∀ iv ∈ xs, low ≤ iv.start

private def sortedStarts : List Interval → Prop
  | [] => True
  | x :: xs => startsFrom x.start xs ∧ sortedStarts xs

private theorem filterValid_allValid (xs : List Interval) : allValid (filterValid xs) := by
  intro iv hiv
  simp only [filterValid, List.mem_filter, isValidInterval, decide_eq_true_eq] at hiv
  exact hiv.2

private theorem filterValid_safe (xs : List Interval) (hsafe : allSafe xs) :
    allSafe (filterValid xs) := by
  intro iv hiv
  simp only [filterValid, List.mem_filter] at hiv
  exact hsafe iv hiv.1

private theorem filterValid_length_le (xs : List Interval) :
    (filterValid xs).length ≤ xs.length := by
  exact List.length_filter_le _ _

private theorem filterValid_inAny (p : Nat) (xs : List Interval) :
    inAnyInterval p (filterValid xs) = inAnyInterval p xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [filterValid, List.filter_cons]
      cases hv : isValidInterval x with
      | true =>
          simp only [↓reduceIte, inAnyInterval, List.any_cons]
          have hsub : List.any (List.filter isValidInterval rest) (inInterval p) =
              List.any rest (inInterval p) := ih
          rw [hsub]
      | false =>
          have hinv : x.stop ≤ x.start := by
            simp only [isValidInterval, decide_eq_false_iff_not] at hv
            omega
          have hout : inInterval p x = false := by
            simp only [inInterval, decide_eq_false_iff_not]
            omega
          simp only [Bool.false_eq_true, ↓reduceIte]
          calc
            inAnyInterval p (List.filter isValidInterval rest)
                = inAnyInterval p rest := ih
            _ = (inInterval p x || inAnyInterval p rest) := by simp [hout]
            _ = inAnyInterval p (x :: rest) := by simp [inAnyInterval]

private theorem insertInterval_mem (x iv : Interval) (xs : List Interval) :
    iv ∈ insertInterval x xs ↔ iv = x ∨ iv ∈ xs := by
  induction xs with
  | nil =>
      simp [insertInterval]
  | cons y ys ih =>
      simp only [insertInterval]
      split
      · simp [List.mem_cons]
      · simp only [List.mem_cons, ih, or_left_comm]

private theorem sortIntervals_mem (xs : List Interval) (iv : Interval) :
    iv ∈ sortIntervals xs ↔ iv ∈ xs := by
  induction xs with
  | nil => simp [sortIntervals]
  | cons x rest ih =>
      simp only [sortIntervals, insertInterval_mem, List.mem_cons, ih]

private theorem sortIntervals_allValid (xs : List Interval) (h : allValid xs) :
    allValid (sortIntervals xs) := by
  intro iv hiv
  rw [sortIntervals_mem] at hiv
  exact h iv hiv

private theorem sortIntervals_safe (xs : List Interval) (h : allSafe xs) :
    allSafe (sortIntervals xs) := by
  intro iv hiv
  rw [sortIntervals_mem] at hiv
  exact h iv hiv

private theorem insertInterval_inAny (p : Nat) (x : Interval) (xs : List Interval) :
    inAnyInterval p (insertInterval x xs) = (inInterval p x || inAnyInterval p xs) := by
  induction xs with
  | nil =>
      simp [insertInterval, inAnyInterval]
  | cons y ys ih =>
      simp only [insertInterval]
      split
      · simp [inAnyInterval]
      · simp only [inAnyInterval, List.any_cons] at ih ⊢
        rw [ih]
        cases inInterval p x <;> cases inInterval p y <;> simp

private theorem sortIntervals_inAny (p : Nat) (xs : List Interval) :
    inAnyInterval p (sortIntervals xs) = inAnyInterval p xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [sortIntervals, insertInterval_inAny, ih]
      rfl

private theorem intervalLe_true_start (a b : Interval) (h : intervalLe a b = true) :
    a.start ≤ b.start := by
  simp only [intervalLe, decide_eq_true_eq] at h
  omega

private theorem intervalLe_false_start (a b : Interval) (h : intervalLe a b = false) :
    b.start ≤ a.start := by
  simp only [intervalLe, decide_eq_false_iff_not] at h
  omega

private theorem startsFrom_insert (low : Nat) (x : Interval) (ys : List Interval)
    (hx : low ≤ x.start) (hys : startsFrom low ys) :
    startsFrom low (insertInterval x ys) := by
  intro iv hiv
  rw [insertInterval_mem] at hiv
  rcases hiv with rfl | hy
  · exact hx
  · exact hys iv hy

private theorem sortedStarts_insert (x : Interval) (ys : List Interval) (h : sortedStarts ys) :
    sortedStarts (insertInterval x ys) := by
  induction ys with
  | nil =>
      simp [insertInterval, sortedStarts, startsFrom]
  | cons y rest ih =>
      simp only [insertInterval]
      cases hle : intervalLe x y with
      | true =>
          simp only [↓reduceIte, sortedStarts]
          have hxy : x.start ≤ y.start := intervalLe_true_start x y hle
          refine ⟨?_, h⟩
          intro iv hiv
          simp only [List.mem_cons] at hiv
          rcases hiv with rfl | hrest
          · exact hxy
          · exact Nat.le_trans hxy (h.1 iv hrest)
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, sortedStarts]
          have hyx : y.start ≤ x.start := intervalLe_false_start x y hle
          exact ⟨startsFrom_insert y.start x rest hyx h.1, ih h.2⟩

private theorem sortedStarts_sort (xs : List Interval) :
    sortedStarts (sortIntervals xs) := by
  induction xs with
  | nil => simp [sortIntervals, sortedStarts]
  | cons x rest ih =>
      exact sortedStarts_insert x (sortIntervals rest) ih

private theorem mergeFrom_startsFrom (low : Nat) (cur : Interval) (rest : List Interval)
    (hcur : low ≤ cur.start) (hrest : startsFrom low rest) :
    startsFrom low (mergeFrom cur rest) := by
  induction rest generalizing cur with
  | nil =>
      intro iv hiv
      simp only [mergeFrom, List.mem_singleton] at hiv
      subst hiv
      exact hcur
  | cons nxt tl ih =>
      simp only [mergeFrom]
      split
      · apply ih
        · exact hcur
        · intro z hz
          exact hrest z (List.mem_cons_of_mem nxt hz)
      · intro iv hiv
        simp only [List.mem_cons] at hiv
        rcases hiv with rfl | htl
        · exact hcur
        · exact ih nxt (hrest nxt (List.mem_cons_self ..))
            (fun z hz => hrest z (List.mem_cons_of_mem nxt hz)) iv htl

private theorem mergeFrom_valid_disjoint (cur : Interval) (rest : List Interval)
    (hcur : cur.start < cur.stop)
    (hvalid : allValid rest)
    (hfrom : startsFrom cur.start rest)
    (hsorted : sortedStarts rest) :
    allValid (mergeFrom cur rest) ∧ strictlyDisjoint (mergeFrom cur rest) := by
  induction rest generalizing cur with
  | nil =>
      refine ⟨?_, by simp [mergeFrom, strictlyDisjoint]⟩
      intro iv hiv
      simp only [mergeFrom, List.mem_singleton] at hiv
      subst hiv
      exact hcur
  | cons nxt tl ih =>
      have hnxtValid : nxt.start < nxt.stop := hvalid nxt (List.mem_cons_self ..)
      have htlValid : allValid tl := fun z hz => hvalid z (List.mem_cons_of_mem nxt hz)
      have htlFromCur : startsFrom cur.start tl := fun z hz => hfrom z (List.mem_cons_of_mem nxt hz)
      simp only [mergeFrom]
      by_cases hmerge : nxt.start ≤ cur.stop
      · simp only [hmerge, ↓reduceIte]
        apply ih { start := cur.start, stop := Nat.max cur.stop nxt.stop }
        · dsimp only
          have hle : cur.stop ≤ Nat.max cur.stop nxt.stop := Nat.le_max_left _ _
          omega
        · exact htlValid
        · exact htlFromCur
        · exact hsorted.2
      · simp only [hmerge, ↓reduceIte]
        have ihRes := ih nxt hnxtValid htlValid hsorted.1 hsorted.2
        refine ⟨?_, ?_⟩
        · intro iv hiv
          simp only [List.mem_cons] at hiv
          rcases hiv with rfl | hmem
          · exact hcur
          · exact ihRes.1 iv hmem
        · cases hm : mergeFrom nxt tl with
          | nil => simp [strictlyDisjoint]
          | cons z zs =>
              simp only [strictlyDisjoint]
              refine ⟨?_, ?_⟩
              · have hz : z ∈ mergeFrom nxt tl := by rw [hm]; exact List.mem_cons_self ..
                have hzStart : nxt.start ≤ z.start :=
                  mergeFrom_startsFrom nxt.start nxt tl (Nat.le_refl _) hsorted.1 z hz
                omega
              · have hsd := ihRes.2
                rw [hm] at hsd
                exact hsd

private theorem merge_two_inInterval (p : Nat) (a b : Interval)
    (hab : a.start ≤ b.start) (hcov : b.start ≤ a.stop) :
    inInterval p { start := a.start, stop := Nat.max a.stop b.stop } =
      (inInterval p a || inInterval p b) := by
  have hla : a.stop ≤ Nat.max a.stop b.stop := Nat.le_max_left _ _
  have hlb : b.stop ≤ Nat.max a.stop b.stop := Nat.le_max_right _ _
  by_cases hp : (a.start ≤ p ∧ p < a.stop) ∨ (b.start ≤ p ∧ p < b.stop)
  · have lhs : inInterval p { start := a.start, stop := Nat.max a.stop b.stop } = true := by
      simp only [inInterval, decide_eq_true_eq]
      omega
    have rhs : (inInterval p a || inInterval p b) = true := by
      simp only [Bool.or_eq_true, inInterval, decide_eq_true_eq]
      exact hp
    rw [lhs, rhs]
  · have lhs : inInterval p { start := a.start, stop := Nat.max a.stop b.stop } = false := by
      simp only [inInterval, decide_eq_false_iff_not, Nat.max_def]
      split <;> omega
    have rhs : (inInterval p a || inInterval p b) = false := by
      simp only [Bool.or_eq_false_iff, inInterval, decide_eq_false_iff_not]
      omega
    rw [lhs, rhs]

private theorem mergeFrom_inAny (p : Nat) (cur : Interval) (rest : List Interval)
    (hfrom : startsFrom cur.start rest) (hsorted : sortedStarts rest) :
    inAnyInterval p (mergeFrom cur rest) = (inInterval p cur || inAnyInterval p rest) := by
  induction rest generalizing cur with
  | nil =>
      simp [mergeFrom, inAnyInterval]
  | cons nxt tl ih =>
      have hnxt : cur.start ≤ nxt.start := hfrom nxt (List.mem_cons_self ..)
      have htlFrom : startsFrom cur.start tl := fun z hz => hfrom z (List.mem_cons_of_mem nxt hz)
      simp only [mergeFrom]
      by_cases hmerge : nxt.start ≤ cur.stop
      · simp only [hmerge, ↓reduceIte]
        rw [ih { start := cur.start, stop := Nat.max cur.stop nxt.stop } htlFrom hsorted.2]
        rw [merge_two_inInterval p cur nxt hnxt hmerge]
        simp [inAnyInterval, Bool.or_assoc]
      · simp only [hmerge, ↓reduceIte]
        simp only [inAnyInterval, List.any_cons]
        have hrec := ih nxt hsorted.1 hsorted.2
        simp only [inAnyInterval] at hrec
        rw [hrec]

private theorem mergeFrom_safe (cur : Interval) (rest : List Interval)
    (hcur : cur.start ≤ OracleWire.maxSafeInt ∧ cur.stop ≤ OracleWire.maxSafeInt)
    (hrest : allSafe rest) :
    allSafe (mergeFrom cur rest) := by
  induction rest generalizing cur with
  | nil =>
      intro iv hiv
      simp only [mergeFrom, List.mem_singleton] at hiv
      subst hiv
      exact hcur
  | cons nxt tl ih =>
      have hnxt : nxt.start ≤ OracleWire.maxSafeInt ∧ nxt.stop ≤ OracleWire.maxSafeInt :=
        hrest nxt (List.mem_cons_self ..)
      have htl : allSafe tl := fun z hz => hrest z (List.mem_cons_of_mem nxt hz)
      simp only [mergeFrom]
      split
      · apply ih
        · dsimp only
          have hmax : Nat.max cur.stop nxt.stop ≤ OracleWire.maxSafeInt :=
            Nat.max_le.mpr ⟨hcur.2, hnxt.2⟩
          exact ⟨hcur.1, hmax⟩
        · exact htl
      · intro iv hiv
        simp only [List.mem_cons] at hiv
        rcases hiv with rfl | hmem
        · exact hcur
        · exact ih nxt hnxt htl iv hmem

private theorem strictlyDisjoint_startsFrom (iv : Interval) (rest : List Interval)
    (hvalid : allValid (iv :: rest)) (hdisj : strictlyDisjoint (iv :: rest)) :
    startsFrom iv.stop rest := by
  induction rest generalizing iv with
  | nil =>
      intro z hz
      simp at hz
  | cons nxt tl ih =>
      intro z hz
      simp only [strictlyDisjoint] at hdisj
      simp only [List.mem_cons] at hz
      rcases hz with rfl | htl
      · omega
      · have hnxtValid : allValid (nxt :: tl) := fun w hw => hvalid w (List.mem_cons_of_mem iv hw)
        have hzGe : nxt.stop ≤ z.start := ih nxt hnxtValid hdisj.2 z htl
        have hnxtLt : nxt.start < nxt.stop := hvalid nxt (List.mem_cons_of_mem iv (List.mem_cons_self ..))
        omega

private theorem rawCovered_bounded (xs : List Interval) (low : Nat)
    (hlow : low ≤ OracleWire.maxSafeInt)
    (hvalid : allValid xs)
    (hdisj : strictlyDisjoint xs)
    (hfrom : startsFrom low xs)
    (hsafe : allSafe xs) :
    rawCovered xs + low ≤ OracleWire.maxSafeInt := by
  induction xs generalizing low with
  | nil =>
      simp only [rawCovered]
      omega
  | cons iv rest ih =>
      have hivValid : iv.start < iv.stop := hvalid iv (List.mem_cons_self ..)
      have hivSafe := hsafe iv (List.mem_cons_self ..)
      have hlowIv : low ≤ iv.start := hfrom iv (List.mem_cons_self ..)
      have hrestValid : allValid rest := fun z hz => hvalid z (List.mem_cons_of_mem iv hz)
      have hrestSafe : allSafe rest := fun z hz => hsafe z (List.mem_cons_of_mem iv hz)
      have hrestFrom : startsFrom iv.stop rest := strictlyDisjoint_startsFrom iv rest hvalid hdisj
      have hrestDisj : strictlyDisjoint rest := by
        cases rest with
        | nil => trivial
        | cons nxt tl => exact hdisj.2
      have hrestCov := ih iv.stop hivSafe.2 hrestValid hrestDisj hrestFrom hrestSafe
      simp only [rawCovered]
      omega

private theorem filterValid_of_allValid (xs : List Interval) (h : allValid xs) :
    filterValid xs = xs := by
  induction xs with
  | nil => rfl
  | cons iv rest ih =>
      have hiv : isValidInterval iv = true := by
        simp [isValidInterval, h iv (List.mem_cons_self ..)]
      have hrest : allValid rest := fun z hz => h z (List.mem_cons_of_mem iv hz)
      have hsub := ih hrest
      simp only [filterValid, List.filter_cons, hiv, ↓reduceIte]
      congr 1

private theorem sortIntervals_of_strictlyDisjoint (xs : List Interval)
    (hvalid : allValid xs) (hdisj : strictlyDisjoint xs) :
    sortIntervals xs = xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
      have ha : a.start < a.stop := hvalid a (List.mem_cons_self ..)
      have hrestValid : allValid rest := fun z hz => hvalid z (List.mem_cons_of_mem a hz)
      cases rest with
      | nil => rfl
      | cons b tl =>
          have hrestDisj : strictlyDisjoint (b :: tl) := hdisj.2
          have hih := ih hrestValid hrestDisj
          have hle : intervalLe a b = true := by
            simp only [intervalLe, decide_eq_true_eq]
            left
            exact Nat.lt_trans ha hdisj.1
          change insertInterval a (sortIntervals (b :: tl)) = a :: b :: tl
          rw [hih]
          simp [insertInterval, hle]

private theorem coalesceSorted_of_strictlyDisjoint (xs : List Interval)
    (hdisj : strictlyDisjoint xs) :
    coalesceSorted xs = xs := by
  cases xs with
  | nil => rfl
  | cons a rest =>
      simp only [coalesceSorted]
      induction rest generalizing a with
      | nil => rfl
      | cons b tl ih =>
          have hab : a.stop < b.start := hdisj.1
          have hnot : ¬ (b.start ≤ a.stop) := by omega
          simp only [mergeFrom, hnot, ↓reduceIte]
          congr 1
          exact ih b hdisj.2

theorem evaluate_empty :
    evaluate { intervals := [] } =
      { merged := []
        inputCount := 0
        keptCount := 0
        droppedCount := 0
        mergedCount := 0
        totalCovered := 0 } := rfl

theorem evaluate_all_invalid_empty (input : SpecInput)
    (hinv : ∀ iv ∈ input.intervals, iv.stop ≤ iv.start) :
    (evaluate input).merged = [] ∧
      (evaluate input).keptCount = 0 ∧
      (evaluate input).droppedCount = input.intervals.length ∧
      (evaluate input).mergedCount = 0 ∧
      (evaluate input).totalCovered = 0 := by
  have hfilt : filterValid input.intervals = [] := by
    rw [filterValid, List.filter_eq_nil_iff]
    intro iv hiv
    simp only [isValidInterval, decide_eq_true_eq]
    have hi := hinv iv hiv
    omega
  simp [evaluate, hfilt, sortIntervals, coalesceSorted, rawCovered]

theorem evaluate_output_disjoint_and_valid (input : SpecInput) :
    allValid (evaluate input).merged ∧ strictlyDisjoint (evaluate input).merged := by
  simp only [evaluate]
  have hvalid : allValid (filterValid input.intervals) := filterValid_allValid input.intervals
  have hsortedValid : allValid (sortIntervals (filterValid input.intervals)) :=
    sortIntervals_allValid _ hvalid
  have hsortedStarts : sortedStarts (sortIntervals (filterValid input.intervals)) :=
    sortedStarts_sort _
  cases hs : sortIntervals (filterValid input.intervals) with
  | nil =>
      simp only [coalesceSorted]
      refine ⟨fun _ h => ?_, trivial⟩
      cases h
  | cons hd tl =>
      have hhdValid : hd.start < hd.stop := hsortedValid hd (by rw [hs]; exact List.mem_cons_self ..)
      have htlValid : allValid tl :=
        fun z hz => hsortedValid z (by rw [hs]; exact List.mem_cons_of_mem hd hz)
      have hss : sortedStarts (hd :: tl) := by rw [← hs]; exact hsortedStarts
      simp only [coalesceSorted]
      exact mergeFrom_valid_disjoint hd tl hhdValid htlValid hss.1 hss.2

theorem evaluate_preserves_membership (input : SpecInput) (p : Nat) :
    inAnyInterval p (evaluate input).merged = inAnyInterval p input.intervals := by
  simp only [evaluate]
  have hfilt : inAnyInterval p (filterValid input.intervals) = inAnyInterval p input.intervals :=
    filterValid_inAny p input.intervals
  have hsort : inAnyInterval p (sortIntervals (filterValid input.intervals)) =
      inAnyInterval p (filterValid input.intervals) :=
    sortIntervals_inAny p (filterValid input.intervals)
  have hsortedStarts : sortedStarts (sortIntervals (filterValid input.intervals)) :=
    sortedStarts_sort (filterValid input.intervals)
  cases hs : sortIntervals (filterValid input.intervals) with
  | nil =>
      rw [← hfilt, ← hsort, hs]
      rfl
  | cons hd tl =>
      have hss : sortedStarts (hd :: tl) := by rw [← hs]; exact hsortedStarts
      have hcoal := mergeFrom_inAny p hd tl hss.1 hss.2
      have hcoalEq : inAnyInterval p (coalesceSorted (hd :: tl)) = inAnyInterval p (hd :: tl) := by
        simpa [coalesceSorted, inAnyInterval, List.any_cons] using hcoal
      rw [hcoalEq, ← hs, hsort, hfilt]

theorem evaluate_counts_and_bounds (input : SpecInput) (hsafe : allSafe input.intervals) :
    (evaluate input).inputCount = input.intervals.length ∧
      (evaluate input).keptCount + (evaluate input).droppedCount = input.intervals.length ∧
      (evaluate input).mergedCount = (evaluate input).merged.length ∧
      allSafe (evaluate input).merged ∧
      (evaluate input).totalCovered ≤ OracleWire.maxSafeInt := by
  have hfltLen : (filterValid input.intervals).length ≤ input.intervals.length :=
    filterValid_length_le input.intervals
  have hdisj := evaluate_output_disjoint_and_valid input
  have hsafeOut : allSafe (evaluate input).merged := by
    simp only [evaluate]
    have h1 := filterValid_safe input.intervals hsafe
    have h2 := sortIntervals_safe (filterValid input.intervals) h1
    cases hs : sortIntervals (filterValid input.intervals) with
    | nil =>
        intro iv hiv
        simp [coalesceSorted] at hiv
    | cons hd tl =>
        have hhd := h2 hd (by rw [hs]; exact List.mem_cons_self ..)
        have htl : allSafe tl := fun z hz => h2 z (by rw [hs]; exact List.mem_cons_of_mem hd hz)
        exact mergeFrom_safe hd tl hhd htl
  have hcov : rawCovered (evaluate input).merged + 0 ≤ OracleWire.maxSafeInt := by
    apply rawCovered_bounded (evaluate input).merged 0 (Nat.zero_le _) hdisj.1 hdisj.2
    · intro iv hiv
      exact Nat.zero_le _
    · exact hsafeOut
  refine ⟨rfl, ?_, rfl, hsafeOut, ?_⟩
  · simp only [evaluate]
    omega
  · simpa [evaluate] using hcov

theorem evaluate_idempotent (input : SpecInput) :
    (evaluate { intervals := (evaluate input).merged }).merged = (evaluate input).merged := by
  have hdisj := evaluate_output_disjoint_and_valid input
  simp only [evaluate] at hdisj ⊢
  rw [filterValid_of_allValid _ hdisj.1]
  rw [sortIntervals_of_strictlyDisjoint _ hdisj.1 hdisj.2]
  exact coalesceSorted_of_strictlyDisjoint _ hdisj.2

end Specs.IntervalMerge
