import Lean.Data.Json
import Specs.OracleWire

namespace Specs.LruCache

open Lean (FromJson ToJson)

inductive CacheOpKind where
  | get
  | put
  deriving Repr, DecidableEq, FromJson, ToJson

structure CacheOp where
  kind : CacheOpKind
  key : Nat
  value : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure CacheEntry where
  key : Nat
  value : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

inductive StepOutcome where
  | hit
  | miss
  | inserted
  | updated
  | evicted
  | ignored
  deriving Repr, DecidableEq, FromJson, ToJson

structure CacheStep where
  kind : CacheOpKind
  key : Nat
  outcome : StepOutcome
  foundValue : Option Nat
  evictedKey : Option Nat
  orderKeys : List Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  capacity : Nat
  ops : List CacheOp
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  capacity : Nat
  entries : List CacheEntry
  orderKeys : List Nat
  steps : List CacheStep
  hitCount : Nat
  missCount : Nat
  evictionCount : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

def findEntry (k : Nat) : List CacheEntry → Option Nat
  | [] => none
  | e :: es => if e.key == k then some e.value else findEntry k es

def eraseKey (k : Nat) : List CacheEntry → List CacheEntry
  | [] => []
  | e :: es => if e.key == k then eraseKey k es else e :: eraseKey k es

def dropLast : List CacheEntry → List CacheEntry
  | [] => []
  | [_] => []
  | e :: es => e :: dropLast es

def lastKey? : List CacheEntry → Option Nat
  | [] => none
  | [e] => some e.key
  | _ :: es => lastKey? es

def keysOf (entries : List CacheEntry) : List Nat :=
  entries.map (·.key)

def step (cap : Nat) (entries : List CacheEntry) (op : CacheOp) :
    List CacheEntry × CacheStep :=
  match op.kind with
  | CacheOpKind.get =>
      match findEntry op.key entries with
      | some v =>
          let next := { key := op.key, value := v } :: eraseKey op.key entries
          ( next
          , { kind := CacheOpKind.get
              key := op.key
              outcome := StepOutcome.hit
              foundValue := some v
              evictedKey := none
              orderKeys := keysOf next } )
      | none =>
          ( entries
          , { kind := CacheOpKind.get
              key := op.key
              outcome := StepOutcome.miss
              foundValue := none
              evictedKey := none
              orderKeys := keysOf entries } )
  | CacheOpKind.put =>
      if cap == 0 then
        ( entries
        , { kind := CacheOpKind.put
            key := op.key
            outcome := StepOutcome.ignored
            foundValue := none
            evictedKey := none
            orderKeys := keysOf entries } )
      else
        match findEntry op.key entries with
        | some _ =>
            let next := { key := op.key, value := op.value } :: eraseKey op.key entries
            ( next
            , { kind := CacheOpKind.put
                key := op.key
                outcome := StepOutcome.updated
                foundValue := none
                evictedKey := none
                orderKeys := keysOf next } )
        | none =>
            if entries.length < cap then
              let next := { key := op.key, value := op.value } :: entries
              ( next
              , { kind := CacheOpKind.put
                  key := op.key
                  outcome := StepOutcome.inserted
                  foundValue := none
                  evictedKey := none
                  orderKeys := keysOf next } )
            else
              let ev := lastKey? entries
              let next := { key := op.key, value := op.value } :: dropLast entries
              ( next
              , { kind := CacheOpKind.put
                  key := op.key
                  outcome := StepOutcome.evicted
                  foundValue := none
                  evictedKey := ev
                  orderKeys := keysOf next } )

def runSteps (cap : Nat) (entries : List CacheEntry) :
    List CacheOp → List CacheEntry × List CacheStep
  | [] => (entries, [])
  | op :: rest =>
      let (entries', rec) := step cap entries op
      let (finalEntries, recs) := runSteps cap entries' rest
      (finalEntries, rec :: recs)

def countOutcome (target : StepOutcome) (steps : List CacheStep) : Nat :=
  (steps.filter (fun s => decide (s.outcome = target))).length

def evaluate (input : SpecInput) : SpecOutput :=
  let (finalEntries, stepList) := runSteps input.capacity [] input.ops
  { capacity := input.capacity
    entries := finalEntries
    orderKeys := keysOf finalEntries
    steps := stepList
    hitCount := countOutcome StepOutcome.hit stepList
    missCount := countOutcome StepOutcome.miss stepList
    evictionCount := countOutcome StepOutcome.evicted stepList }

private def checkSafeNatField (ctx : String) (field : String) (j : Lean.Json) : Except String Unit := do
  let val ← OracleWire.getObjField ctx field j
  let n ← Lean.fromJson? (α := Nat) val
  OracleWire.checkSafeNat s!"{ctx}.{field}" n

def evalWireJson (j : Lean.Json) : Except String Lean.Json := do
  OracleWire.checkExactKeys "payload" ["capacity", "ops"] j
  checkSafeNatField "payload" "capacity" j
  let opsJson ← OracleWire.getObjField "payload" "ops" j
  let opElems ← OracleWire.getArrElems "ops" opsJson
  for (item, idx) in opElems.zipIdx do
    let ctx := s!"ops[{idx}]"
    OracleWire.checkExactKeys ctx ["kind", "key", "value"] item
    OracleWire.requireStrField ctx "kind" item
    let kindJson ← OracleWire.getObjField ctx "kind" item
    let _ ← Lean.fromJson? (α := CacheOpKind) kindJson
    checkSafeNatField ctx "key" item
    checkSafeNatField ctx "value" item
  let input ← Lean.fromJson? (α := SpecInput) j
  pure (Lean.toJson (evaluate input))

example :
    evaluate
      { capacity := 2
        ops :=
          [ { kind := CacheOpKind.put, key := 1, value := 10 }
          , { kind := CacheOpKind.put, key := 2, value := 20 }
          , { kind := CacheOpKind.get, key := 1, value := 999 }
          , { kind := CacheOpKind.put, key := 3, value := 30 }
          , { kind := CacheOpKind.get, key := 2, value := 0 }
          , { kind := CacheOpKind.put, key := 1, value := 99 }
          , { kind := CacheOpKind.get, key := 1, value := 0 } ] } =
      { capacity := 2
        entries := [{ key := 1, value := 99 }, { key := 3, value := 30 }]
        orderKeys := [1, 3]
        steps :=
          [ { kind := CacheOpKind.put, key := 1, outcome := StepOutcome.inserted, foundValue := none, evictedKey := none, orderKeys := [1] }
          , { kind := CacheOpKind.put, key := 2, outcome := StepOutcome.inserted, foundValue := none, evictedKey := none, orderKeys := [2, 1] }
          , { kind := CacheOpKind.get, key := 1, outcome := StepOutcome.hit, foundValue := some 10, evictedKey := none, orderKeys := [1, 2] }
          , { kind := CacheOpKind.put, key := 3, outcome := StepOutcome.evicted, foundValue := none, evictedKey := some 2, orderKeys := [3, 1] }
          , { kind := CacheOpKind.get, key := 2, outcome := StepOutcome.miss, foundValue := none, evictedKey := none, orderKeys := [3, 1] }
          , { kind := CacheOpKind.put, key := 1, outcome := StepOutcome.updated, foundValue := none, evictedKey := none, orderKeys := [1, 3] }
          , { kind := CacheOpKind.get, key := 1, outcome := StepOutcome.hit, foundValue := some 99, evictedKey := none, orderKeys := [1, 3] } ]
        hitCount := 2
        missCount := 1
        evictionCount := 1 } := by
  decide

example :
    evaluate
      { capacity := 0
        ops :=
          [ { kind := CacheOpKind.put, key := 7, value := 42 }
          , { kind := CacheOpKind.get, key := 7, value := 0 } ] } =
      { capacity := 0
        entries := []
        orderKeys := []
        steps :=
          [ { kind := CacheOpKind.put, key := 7, outcome := StepOutcome.ignored, foundValue := none, evictedKey := none, orderKeys := [] }
          , { kind := CacheOpKind.get, key := 7, outcome := StepOutcome.miss, foundValue := none, evictedKey := none, orderKeys := [] } ]
        hitCount := 0
        missCount := 1
        evictionCount := 0 } := by
  decide

example :
    evaluate
      { capacity := 9007199254740991
        ops :=
          [ { kind := CacheOpKind.put, key := 42, value := 0 }
          , { kind := CacheOpKind.get, key := 42, value := 5 } ] } =
      { capacity := 9007199254740991
        entries := [{ key := 42, value := 0 }]
        orderKeys := [42]
        steps :=
          [ { kind := CacheOpKind.put, key := 42, outcome := StepOutcome.inserted, foundValue := none, evictedKey := none, orderKeys := [42] }
          , { kind := CacheOpKind.get, key := 42, outcome := StepOutcome.hit, foundValue := some 0, evictedKey := none, orderKeys := [42] } ]
        hitCount := 1
        missCount := 0
        evictionCount := 0 } := by
  decide

def NodupKeys (xs : List CacheEntry) : Prop :=
  List.Pairwise (fun a b => a.key ≠ b.key) xs

private theorem findEntry_none_not_mem {k : Nat} {xs : List CacheEntry}
    (h : findEntry k xs = none) : ∀ e ∈ xs, e.key ≠ k := by
  induction xs with
  | nil =>
    intro e he
    simp at he
  | cons x xs' ih =>
    simp only [findEntry] at h
    by_cases hxk : (x.key == k) = true
    · simp [hxk] at h
    · simp only [hxk, Bool.false_eq_true, ↓reduceIte] at h
      intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | he_tail
      · exact fun heq => hxk (beq_iff_eq.mpr heq)
      · exact ih h e he_tail

private theorem mem_eraseKey {k : Nat} {e : CacheEntry} {xs : List CacheEntry} :
    e ∈ eraseKey k xs ↔ e ∈ xs ∧ e.key ≠ k := by
  induction xs with
  | nil => simp [eraseKey]
  | cons x xs' ih =>
    simp only [eraseKey]
    by_cases hxk : (x.key == k) = true
    · simp only [hxk, ↓reduceIte, List.mem_cons, ih]
      have hx_eq : x.key = k := beq_iff_eq.mp hxk
      constructor
      · rintro ⟨hmem, hne⟩
        exact ⟨Or.inr hmem, hne⟩
      · rintro ⟨rfl | hmem, hne⟩
        · exact absurd hx_eq hne
        · exact ⟨hmem, hne⟩
    · simp only [hxk, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
      have hx_ne : x.key ≠ k := fun heq => hxk (beq_iff_eq.mpr heq)
      constructor
      · rintro (rfl | ⟨hmem, hne⟩)
        · exact ⟨Or.inl rfl, hx_ne⟩
        · exact ⟨Or.inr hmem, hne⟩
      · rintro ⟨rfl | hmem, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hmem, hne⟩

private theorem eraseKey_nodupKeys {k : Nat} {xs : List CacheEntry}
    (hnd : NodupKeys xs) : NodupKeys (eraseKey k xs) := by
  induction xs with
  | nil => simp [NodupKeys, eraseKey]
  | cons x xs' ih =>
    have hcons := List.pairwise_cons.mp hnd
    simp only [eraseKey]
    by_cases hxk : (x.key == k) = true
    · simp only [hxk, ↓reduceIte]
      exact ih hcons.2
    · simp only [hxk, Bool.false_eq_true, ↓reduceIte]
      refine List.pairwise_cons.mpr ⟨?_, ih hcons.2⟩
      intro y hy
      exact hcons.1 y (mem_eraseKey.mp hy).1

private theorem eraseKey_eq_self_of_not_mem (k : Nat) (xs : List CacheEntry)
    (h : ∀ e ∈ xs, e.key ≠ k) : eraseKey k xs = xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [eraseKey]
    have hy_ne : y.key ≠ k := h y (List.mem_cons_self ..)
    have hy_beq : (y.key == k) = false := beq_false_of_ne hy_ne
    simp only [hy_beq, Bool.false_eq_true, ↓reduceIte]
    congr 1
    exact ih (fun z hz => h z (List.mem_cons_of_mem y hz))

private theorem eraseKey_length_of_find_some {k v : Nat} {xs : List CacheEntry}
    (hfind : findEntry k xs = some v) (hnd : NodupKeys xs) :
    (eraseKey k xs).length + 1 = xs.length := by
  induction xs with
  | nil => simp [findEntry] at hfind
  | cons x xs' ih =>
    have hcons := List.pairwise_cons.mp hnd
    simp only [findEntry] at hfind
    simp only [eraseKey]
    by_cases hxk : (x.key == k) = true
    · simp only [hxk, ↓reduceIte]
      have hx_eq : x.key = k := beq_iff_eq.mp hxk
      have h_id := eraseKey_eq_self_of_not_mem k xs'
        (fun z hz heq => hcons.1 z hz (hx_eq.trans heq.symm))
      rw [h_id]
      simp
    · simp only [hxk, Bool.false_eq_true, ↓reduceIte] at hfind ⊢
      have hlen := ih hfind hcons.2
      simp [hlen]

private theorem mem_dropLast {e : CacheEntry} {xs : List CacheEntry}
    (h : e ∈ dropLast xs) : e ∈ xs := by
  induction xs with
  | nil => simp [dropLast] at h
  | cons x xs' ih =>
    cases xs' with
    | nil => simp [dropLast] at h
    | cons y ys =>
      simp only [dropLast, List.mem_cons] at h
      rcases h with rfl | htail
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem x (ih htail)

private theorem dropLast_nodupKeys {xs : List CacheEntry}
    (hnd : NodupKeys xs) : NodupKeys (dropLast xs) := by
  induction xs with
  | nil => simp [NodupKeys, dropLast]
  | cons x xs' ih =>
    cases xs' with
    | nil => simp [NodupKeys, dropLast]
    | cons y ys =>
      have hcons := List.pairwise_cons.mp hnd
      simp only [dropLast]
      refine List.pairwise_cons.mpr ⟨?_, ih hcons.2⟩
      intro z hz
      exact hcons.1 z (mem_dropLast hz)

private theorem dropLast_length {xs : List CacheEntry} :
    (dropLast xs).length = xs.length - 1 := by
  induction xs with
  | nil => rfl
  | cons x xs' ih =>
    cases xs' with
    | nil => rfl
    | cons y ys =>
      simp only [dropLast, List.length_cons] at ih ⊢
      omega

theorem init_invariants (cap : Nat) :
    ([] : List CacheEntry).length ≤ cap ∧ NodupKeys ([] : List CacheEntry) := by
  exact ⟨Nat.zero_le _, List.Pairwise.nil⟩

theorem step_preserves_invariants (cap : Nat) (entries : List CacheEntry) (op : CacheOp)
    (hcap : entries.length ≤ cap) (hnd : NodupKeys entries) :
    (step cap entries op).1.length ≤ cap ∧ NodupKeys (step cap entries op).1 := by
  cases hkind : op.kind
  · simp only [step, hkind]
    cases hfind : findEntry op.key entries with
    | none => exact ⟨hcap, hnd⟩
    | some v =>
      dsimp only
      refine ⟨?_, ?_⟩
      · have hlen := eraseKey_length_of_find_some hfind hnd
        simp only [List.length_cons]
        omega
      · refine List.pairwise_cons.mpr ⟨?_, eraseKey_nodupKeys hnd⟩
        intro y hy
        exact (mem_eraseKey.mp hy).2.symm
  · simp only [step, hkind]
    by_cases hzero : (cap == 0) = true
    · simp only [hzero, ↓reduceIte]
      exact ⟨hcap, hnd⟩
    · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
      have hcap_pos : 0 < cap := by
        cases cap with
        | zero => simp at hzero
        | succ _ => exact Nat.succ_pos _
      cases hfind : findEntry op.key entries with
      | some v =>
        dsimp only
        refine ⟨?_, ?_⟩
        · have hlen := eraseKey_length_of_find_some hfind hnd
          simp only [List.length_cons]
          omega
        · refine List.pairwise_cons.mpr ⟨?_, eraseKey_nodupKeys hnd⟩
          intro y hy
          exact (mem_eraseKey.mp hy).2.symm
      | none =>
        dsimp only
        have hnot_mem := findEntry_none_not_mem hfind
        by_cases hlt : entries.length < cap
        · simp only [hlt, ↓reduceIte]
          refine ⟨by simp; omega, List.pairwise_cons.mpr ⟨?_, hnd⟩⟩
          intro y hy
          exact (hnot_mem y hy).symm
        · simp only [hlt, ↓reduceIte]
          refine ⟨?_, List.pairwise_cons.mpr ⟨?_, dropLast_nodupKeys hnd⟩⟩
          · simp only [List.length_cons, dropLast_length]
            omega
          · intro y hy
            exact (hnot_mem y (mem_dropLast hy)).symm

theorem get_hit_moves_to_mru (cap : Nat) (entries : List CacheEntry) (op : CacheOp) (v : Nat)
    (hkind : op.kind = CacheOpKind.get) (hfind : findEntry op.key entries = some v)
    (hnd : NodupKeys entries) :
    (step cap entries op).2.outcome = StepOutcome.hit ∧
      (step cap entries op).2.foundValue = some v ∧
      (step cap entries op).1.head? = some { key := op.key, value := v } ∧
      (step cap entries op).1.length = entries.length := by
  simp only [step, hkind, hfind]
  refine ⟨trivial, trivial, rfl, ?_⟩
  have hlen := eraseKey_length_of_find_some hfind hnd
  simp only [List.length_cons]
  exact hlen

theorem get_miss_preserves_state (cap : Nat) (entries : List CacheEntry) (op : CacheOp)
    (hkind : op.kind = CacheOpKind.get) (hfind : findEntry op.key entries = none) :
    (step cap entries op).2.outcome = StepOutcome.miss ∧
      (step cap entries op).2.foundValue = none ∧
      (step cap entries op).1 = entries := by
  simp only [step, hkind, hfind]
  exact ⟨trivial, trivial, trivial⟩

theorem put_full_evicts_lru (cap : Nat) (entries : List CacheEntry) (k v : Nat)
    (hpos : 0 < cap) (hfull : entries.length = cap) (hfind : findEntry k entries = none) :
    let op : CacheOp := { kind := CacheOpKind.put, key := k, value := v }
    (step cap entries op).2.outcome = StepOutcome.evicted ∧
      (step cap entries op).2.evictedKey = lastKey? entries ∧
      (step cap entries op).1.head? = some { key := k, value := v } ∧
      (step cap entries op).1.length = cap := by
  have hzero : (cap == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
  have hnlt : ¬entries.length < cap := by omega
  simp only [step, hzero, Bool.false_eq_true, ↓reduceIte, hfind, hnlt]
  refine ⟨trivial, trivial, rfl, ?_⟩
  simp only [List.length_cons, dropLast_length, hfull]
  omega

theorem put_existing_updates_without_eviction (cap : Nat) (entries : List CacheEntry)
    (k v oldV : Nat) (hpos : 0 < cap) (hfind : findEntry k entries = some oldV)
    (hnd : NodupKeys entries) :
    let op : CacheOp := { kind := CacheOpKind.put, key := k, value := v }
    (step cap entries op).2.outcome = StepOutcome.updated ∧
      (step cap entries op).2.evictedKey = none ∧
      (step cap entries op).1.head? = some { key := k, value := v } ∧
      (step cap entries op).1.length = entries.length := by
  have hzero : (cap == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
  simp only [step, hzero, Bool.false_eq_true, ↓reduceIte, hfind]
  refine ⟨trivial, trivial, rfl, ?_⟩
  have hlen := eraseKey_length_of_find_some hfind hnd
  simp only [List.length_cons]
  exact hlen

private theorem countGet_eq_hits_plus_misses (cap : Nat) (entries : List CacheEntry)
    (ops : List CacheOp) :
    countOutcome StepOutcome.hit (runSteps cap entries ops).2 +
        countOutcome StepOutcome.miss (runSteps cap entries ops).2 =
      (ops.filter (fun o => decide (o.kind = CacheOpKind.get))).length := by
  induction ops generalizing entries with
  | nil => rfl
  | cons op rest ih =>
    simp only [runSteps]
    have hrec := ih (step cap entries op).1
    cases hkind : op.kind
    · simp only [step, hkind] at hrec ⊢
      cases hfind : findEntry op.key entries with
      | some v =>
        simp [hfind, hkind, countOutcome] at hrec ⊢
        omega
      | none =>
        simp [hfind, hkind, countOutcome] at hrec ⊢
        omega
    · simp only [step, hkind] at hrec ⊢
      by_cases hzero : (cap == 0) = true
      · simp [hzero, hkind, countOutcome] at hrec ⊢
        exact hrec
      · simp only [hzero, Bool.false_eq_true, ↓reduceIte] at hrec ⊢
        cases hfind : findEntry op.key entries with
        | some v =>
          simp [hfind, hkind, countOutcome] at hrec ⊢
          exact hrec
        | none =>
          simp only [hfind] at hrec ⊢
          by_cases hlt : entries.length < cap
          · simp [hlt, hkind, countOutcome] at hrec ⊢
            exact hrec
          · simp [hlt, hkind, countOutcome] at hrec ⊢
            exact hrec

private theorem countOutcome_le_length (target : StepOutcome) (steps : List CacheStep) :
    countOutcome target steps ≤ steps.length := by
  induction steps with
  | nil => exact Nat.le_refl 0
  | cons s ss ih =>
    simp only [countOutcome, List.filter] at ih ⊢
    split <;> simp <;> omega

theorem evaluate_invariants_and_accounting (input : SpecInput) :
    let out := evaluate input
    out.entries.length ≤ input.capacity ∧
      NodupKeys out.entries ∧
      out.steps.length = input.ops.length ∧
      out.hitCount + out.missCount =
        (input.ops.filter (fun o => decide (o.kind = CacheOpKind.get))).length ∧
      out.evictionCount ≤ input.ops.length ∧
      out.orderKeys = keysOf out.entries := by
  have hinv_run : ∀ entries ops, entries.length ≤ input.capacity → NodupKeys entries →
      (runSteps input.capacity entries ops).1.length ≤ input.capacity ∧
        NodupKeys (runSteps input.capacity entries ops).1 := by
    intro entries ops
    induction ops generalizing entries with
    | nil =>
      intro hcap hnd
      exact ⟨hcap, hnd⟩
    | cons op rest ih =>
      intro hcap hnd
      have hstep := step_preserves_invariants input.capacity entries op hcap hnd
      exact ih (step input.capacity entries op).1 hstep.1 hstep.2
  have hlen : ∀ entries ops, (runSteps input.capacity entries ops).2.length = ops.length := by
    intro entries ops
    induction ops generalizing entries with
    | nil => rfl
    | cons _ _ ih => simp [runSteps, ih]
  have hinv := hinv_run [] input.ops (Nat.zero_le _) List.Pairwise.nil
  have hev : countOutcome StepOutcome.evicted (runSteps input.capacity [] input.ops).2 ≤
      input.ops.length := by
    calc countOutcome StepOutcome.evicted (runSteps input.capacity [] input.ops).2
      _ ≤ (runSteps input.capacity [] input.ops).2.length := countOutcome_le_length _ _
      _ = input.ops.length := hlen [] input.ops
  refine ⟨hinv.1, hinv.2, hlen [] input.ops, countGet_eq_hits_plus_misses input.capacity [] input.ops, hev, rfl⟩

end Specs.LruCache
