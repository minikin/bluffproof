import Lean.Data.Json
import Specs.OracleWire

namespace Specs.LfuCache

open Lean (FromJson ToJson)

inductive OpKind where
  | get
  | put
  deriving Repr, DecidableEq, FromJson, ToJson

structure CacheOp where
  kind : OpKind
  key : Nat
  value : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure CacheEntry where
  key : Nat
  value : Nat
  freq : Nat
  seq : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

inductive OpOutcome where
  | hit
  | missed
  | updated
  | inserted
  | evictedAndInserted
  | ignored
  deriving Repr, DecidableEq, FromJson, ToJson

structure StepResult where
  kind : OpKind
  key : Nat
  outcome : OpOutcome
  foundValue : Option Nat
  evictedKey : Option Nat
  cacheLen : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  capacity : Nat
  ops : List CacheOp
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  finalEntries : List CacheEntry
  finalLen : Nat
  steps : List StepResult
  hitCount : Nat
  missCount : Nat
  evictionCount : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure CacheState where
  entries : List CacheEntry
  seq : Nat
  deriving Repr, DecidableEq

def initState : CacheState :=
  { entries := [], seq := 0 }

def evictBetter (cand cur : CacheEntry) : Bool :=
  cand.freq < cur.freq || (cand.freq == cur.freq && cand.seq < cur.seq)

def minEntryAux (best : CacheEntry) : List CacheEntry → CacheEntry
  | [] => best
  | e :: es => minEntryAux (if evictBetter e best then e else best) es

def findEntry (k : Nat) : List CacheEntry → Option CacheEntry
  | [] => none
  | e :: es => if e.key == k then some e else findEntry k es

def updateEntry (k : Nat) (f : CacheEntry → CacheEntry) : List CacheEntry → List CacheEntry
  | [] => []
  | e :: es => if e.key == k then f e :: es else e :: updateEntry k f es

def removeKey (k : Nat) : List CacheEntry → List CacheEntry
  | [] => []
  | e :: es => if e.key == k then removeKey k es else e :: removeKey k es

def step (cap : Nat) (st : CacheState) (op : CacheOp) : CacheState × StepResult :=
  match op.kind with
  | OpKind.get =>
      match findEntry op.key st.entries with
      | some entry =>
          let nextSeq := st.seq + 1
          let nextEntries :=
            updateEntry op.key (fun cur => { cur with freq := cur.freq + 1, seq := nextSeq }) st.entries
          let nextSt : CacheState := { entries := nextEntries, seq := nextSeq }
          ( nextSt
          , { kind := OpKind.get
              key := op.key
              outcome := OpOutcome.hit
              foundValue := some entry.value
              evictedKey := none
              cacheLen := nextEntries.length } )
      | none =>
          ( st
          , { kind := OpKind.get
              key := op.key
              outcome := OpOutcome.missed
              foundValue := none
              evictedKey := none
              cacheLen := st.entries.length } )
  | OpKind.put =>
      if cap == 0 then
        ( st
        , { kind := OpKind.put
            key := op.key
            outcome := OpOutcome.ignored
            foundValue := none
            evictedKey := none
            cacheLen := st.entries.length } )
      else
        let nextSeq := st.seq + 1
        match findEntry op.key st.entries with
        | some _ =>
            let nextEntries :=
              updateEntry op.key
                (fun cur => { cur with value := op.value, freq := cur.freq + 1, seq := nextSeq })
                st.entries
            let nextSt : CacheState := { entries := nextEntries, seq := nextSeq }
            ( nextSt
            , { kind := OpKind.put
                key := op.key
                outcome := OpOutcome.updated
                foundValue := none
                evictedKey := none
                cacheLen := nextEntries.length } )
        | none =>
            let newEntry : CacheEntry := { key := op.key, value := op.value, freq := 1, seq := nextSeq }
            if st.entries.length < cap then
              let nextEntries := st.entries ++ [newEntry]
              let nextSt : CacheState := { entries := nextEntries, seq := nextSeq }
              ( nextSt
              , { kind := OpKind.put
                  key := op.key
                  outcome := OpOutcome.inserted
                  foundValue := none
                  evictedKey := none
                  cacheLen := nextEntries.length } )
            else
              match st.entries with
              | [] =>
                  ( st
                  , { kind := OpKind.put
                      key := op.key
                      outcome := OpOutcome.ignored
                      foundValue := none
                      evictedKey := none
                      cacheLen := 0 } )
              | e0 :: rest =>
                  let victim := minEntryAux e0 rest
                  let nextEntries := removeKey victim.key st.entries ++ [newEntry]
                  let nextSt : CacheState := { entries := nextEntries, seq := nextSeq }
                  ( nextSt
                  , { kind := OpKind.put
                      key := op.key
                      outcome := OpOutcome.evictedAndInserted
                      foundValue := none
                      evictedKey := some victim.key
                      cacheLen := nextEntries.length } )

def runOps (cap : Nat) (st : CacheState) : List CacheOp → CacheState × List StepResult
  | [] => (st, [])
  | op :: rest =>
      let (st', res) := step cap st op
      let (finalSt, tail) := runOps cap st' rest
      (finalSt, res :: tail)

def countOutcome (target : OpOutcome) (steps : List StepResult) : Nat :=
  (steps.filter (fun s => decide (s.outcome = target))).length

def evaluate (input : SpecInput) : SpecOutput :=
  let (finalSt, steps) := runOps input.capacity initState input.ops
  { finalEntries := finalSt.entries
    finalLen := finalSt.entries.length
    steps := steps
    hitCount := countOutcome OpOutcome.hit steps
    missCount := countOutcome OpOutcome.missed steps
    evictionCount := countOutcome OpOutcome.evictedAndInserted steps }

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
    let _ ← Lean.fromJson? (α := OpKind) kindJson
    checkSafeNatField ctx "key" item
    checkSafeNatField ctx "value" item
  let input ← Lean.fromJson? (α := SpecInput) j
  pure (Lean.toJson (evaluate input))

example :
    evaluate { capacity := 3, ops := [] } =
      { finalEntries := []
        finalLen := 0
        steps := []
        hitCount := 0
        missCount := 0
        evictionCount := 0 } := by
  decide

example :
    evaluate
      { capacity := 2
        ops :=
          [ { kind := OpKind.put, key := 1, value := 10 }
          , { kind := OpKind.put, key := 2, value := 20 }
          , { kind := OpKind.get, key := 1, value := 0 }
          , { kind := OpKind.put, key := 3, value := 30 }
          , { kind := OpKind.get, key := 2, value := 0 }
          , { kind := OpKind.put, key := 3, value := 35 }
          , { kind := OpKind.put, key := 4, value := 40 } ] } =
      { finalEntries :=
          [ { key := 3, value := 35, freq := 2, seq := 5 }
          , { key := 4, value := 40, freq := 1, seq := 6 } ]
        finalLen := 2
        steps :=
          [ { kind := OpKind.put, key := 1, outcome := OpOutcome.inserted, foundValue := none, evictedKey := none, cacheLen := 1 }
          , { kind := OpKind.put, key := 2, outcome := OpOutcome.inserted, foundValue := none, evictedKey := none, cacheLen := 2 }
          , { kind := OpKind.get, key := 1, outcome := OpOutcome.hit, foundValue := some 10, evictedKey := none, cacheLen := 2 }
          , { kind := OpKind.put, key := 3, outcome := OpOutcome.evictedAndInserted, foundValue := none, evictedKey := some 2, cacheLen := 2 }
          , { kind := OpKind.get, key := 2, outcome := OpOutcome.missed, foundValue := none, evictedKey := none, cacheLen := 2 }
          , { kind := OpKind.put, key := 3, outcome := OpOutcome.updated, foundValue := none, evictedKey := none, cacheLen := 2 }
          , { kind := OpKind.put, key := 4, outcome := OpOutcome.evictedAndInserted, foundValue := none, evictedKey := some 1, cacheLen := 2 } ]
        hitCount := 1
        missCount := 1
        evictionCount := 2 } := by
  decide

example :
    evaluate
      { capacity := 0
        ops :=
          [ { kind := OpKind.put, key := 7, value := 99 }
          , { kind := OpKind.get, key := 7, value := 0 } ] } =
      { finalEntries := []
        finalLen := 0
        steps :=
          [ { kind := OpKind.put, key := 7, outcome := OpOutcome.ignored, foundValue := none, evictedKey := none, cacheLen := 0 }
          , { kind := OpKind.get, key := 7, outcome := OpOutcome.missed, foundValue := none, evictedKey := none, cacheLen := 0 } ]
        hitCount := 0
        missCount := 1
        evictionCount := 0 } := by
  decide

example :
    evaluate
      { capacity := 1
        ops :=
          [ { kind := OpKind.put, key := 9007199254740991, value := 9007199254740990 }
          , { kind := OpKind.get, key := 9007199254740991, value := 0 }
          , { kind := OpKind.put, key := 5, value := 12 } ] } =
      { finalEntries := [ { key := 5, value := 12, freq := 1, seq := 3 } ]
        finalLen := 1
        steps :=
          [ { kind := OpKind.put, key := 9007199254740991, outcome := OpOutcome.inserted, foundValue := none, evictedKey := none, cacheLen := 1 }
          , { kind := OpKind.get, key := 9007199254740991, outcome := OpOutcome.hit, foundValue := some 9007199254740990, evictedKey := none, cacheLen := 1 }
          , { kind := OpKind.put, key := 5, outcome := OpOutcome.evictedAndInserted, foundValue := none, evictedKey := some 9007199254740991, cacheLen := 1 } ]
        hitCount := 1
        missCount := 0
        evictionCount := 1 } := by
  decide

private def KeysUnique (xs : List CacheEntry) : Prop :=
  (xs.map (·.key)).Nodup

private def CacheWF (cap : Nat) (st : CacheState) : Prop :=
  st.entries.length ≤ cap ∧ KeysUnique st.entries

private def EvictLe (a b : CacheEntry) : Prop :=
  a.freq < b.freq ∨ (a.freq = b.freq ∧ a.seq ≤ b.seq)

private theorem evictLe_refl (a : CacheEntry) : EvictLe a a :=
  Or.inr ⟨rfl, Nat.le_refl _⟩

private theorem evictLe_trans {a b c : CacheEntry} (hab : EvictLe a b) (hbc : EvictLe b c) :
    EvictLe a c := by
  rcases hab with h1 | ⟨hf1, hs1⟩ <;> rcases hbc with h2 | ⟨hf2, hs2⟩
  · exact Or.inl (Nat.lt_trans h1 h2)
  · exact Or.inl (hf2 ▸ h1)
  · exact Or.inl (hf1.symm ▸ h2)
  · exact Or.inr ⟨hf1.trans hf2, Nat.le_trans hs1 hs2⟩

private theorem evictBetter_true_iff (a b : CacheEntry) :
    evictBetter a b = true ↔ a.freq < b.freq ∨ (a.freq = b.freq ∧ a.seq < b.seq) := by
  simp [evictBetter, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]

private theorem evictBetter_false_le {a b : CacheEntry} (h : evictBetter a b = false) :
    EvictLe b a := by
  have hnot : ¬ (a.freq < b.freq ∨ (a.freq = b.freq ∧ a.seq < b.seq)) := by
    rw [← evictBetter_true_iff]
    simp [h]
  by_cases hlt : b.freq < a.freq
  · exact Or.inl hlt
  · by_cases heq : b.freq = a.freq
    · right
      refine ⟨heq, ?_⟩
      have hnotlt : ¬ a.seq < b.seq := fun hlt2 => hnot (Or.inr ⟨heq.symm, hlt2⟩)
      exact Nat.le_of_not_lt hnotlt
    · exfalso
      apply hnot
      left
      omega

private theorem minEntryAux_mem (best : CacheEntry) (xs : List CacheEntry) :
    minEntryAux best xs = best ∨ minEntryAux best xs ∈ xs := by
  induction xs generalizing best with
  | nil => exact Or.inl rfl
  | cons x rest ih =>
      simp only [minEntryAux]
      rcases ih (if evictBetter x best then x else best) with h | h
      · rw [h]
        split
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem x h)

private theorem minEntryAux_le (best : CacheEntry) (xs : List CacheEntry) :
    EvictLe (minEntryAux best xs) best ∧ ∀ e ∈ xs, EvictLe (minEntryAux best xs) e := by
  induction xs generalizing best with
  | nil =>
      exact ⟨evictLe_refl best, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons x rest ih =>
      simp only [minEntryAux]
      by_cases hb : evictBetter x best
      · simp only [hb, ↓reduceIte]
        have hih := ih x
        have hxb : EvictLe x best := by
          rw [evictBetter_true_iff] at hb
          rcases hb with hlt | ⟨hf, hs⟩
          · exact Or.inl hlt
          · exact Or.inr ⟨hf, Nat.le_of_lt hs⟩
        refine ⟨evictLe_trans hih.1 hxb, ?_⟩
        intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | hrest
        · exact hih.1
        · exact hih.2 e hrest
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        have hih := ih best
        have hbx : EvictLe best x := evictBetter_false_le (Bool.eq_false_iff.mpr hb)
        refine ⟨hih.1, ?_⟩
        intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | hrest
        · exact evictLe_trans hih.1 hbx
        · exact hih.2 e hrest

private theorem findEntry_none_not_mem (k : Nat) (xs : List CacheEntry)
    (h : findEntry k xs = none) : ∀ e ∈ xs, e.key ≠ k := by
  induction xs with
  | nil => intro _ he; exact False.elim (List.not_mem_nil he)
  | cons x rest ih =>
      simp only [findEntry] at h
      split at h
      · cases h
      · rename_i hne
        intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | hrest
        · exact fun heq => hne (beq_iff_eq.mpr heq)
        · exact ih h e hrest

private theorem findEntry_some_mem (k : Nat) (xs : List CacheEntry) (e : CacheEntry)
    (h : findEntry k xs = some e) : e ∈ xs ∧ e.key = k := by
  induction xs with
  | nil => simp [findEntry] at h
  | cons x rest ih =>
      simp only [findEntry] at h
      split at h
      · rename_i heq
        cases h
        exact ⟨List.mem_cons_self .., beq_iff_eq.mp heq⟩
      · have hrest := ih h
        exact ⟨List.mem_cons_of_mem x hrest.1, hrest.2⟩

private theorem updateEntry_length (k : Nat) (f : CacheEntry → CacheEntry) (xs : List CacheEntry) :
    (updateEntry k f xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [updateEntry]
      split <;> simp [ih]

private theorem updateEntry_map_key (k : Nat) (f : CacheEntry → CacheEntry) (xs : List CacheEntry)
    (hf : ∀ e, (f e).key = e.key) :
    (updateEntry k f xs).map (·.key) = xs.map (·.key) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [updateEntry]
      split
      · simp [hf x]
      · simp [ih]

private theorem updateEntry_keysUnique (k : Nat) (f : CacheEntry → CacheEntry) (xs : List CacheEntry)
    (hf : ∀ e, (f e).key = e.key) (hu : KeysUnique xs) :
    KeysUnique (updateEntry k f xs) := by
  unfold KeysUnique at *
  rw [updateEntry_map_key k f xs hf]
  exact hu

private theorem updateEntry_spec (k : Nat) (f : CacheEntry → CacheEntry) (xs : List CacheEntry)
    (e : CacheEntry) (hfind : findEntry k xs = some e) :
    ∃ x, findEntry k xs = some x ∧ f x ∈ updateEntry k f xs := by
  induction xs with
  | nil => simp [findEntry] at hfind
  | cons y rest ih =>
      simp only [findEntry] at hfind
      split at hfind
      · rename_i heq
        cases hfind
        refine ⟨e, ?_, ?_⟩
        · simp [findEntry, heq]
        · simp [updateEntry, heq]
      · rename_i hne
        obtain ⟨x, hx, hmem⟩ := ih hfind
        refine ⟨x, ?_, ?_⟩
        · simp [findEntry, hne, hx]
        · simp [updateEntry, hne, hmem]

private theorem removeKey_length_lt (k : Nat) (xs : List CacheEntry) (e : CacheEntry)
    (hmem : e ∈ xs) (hkey : e.key = k) :
    (removeKey k xs).length < xs.length := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil hmem)
  | cons x rest ih =>
      simp only [removeKey]
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · simp only [hkey, beq_self_eq_true, ↓reduceIte, List.length_cons]
        have hle : (removeKey k rest).length ≤ rest.length := by
          clear hkey ih
          induction rest with
          | nil => simp [removeKey]
          | cons y ys ihy =>
              simp only [removeKey]
              split <;> simp <;> omega
        omega
      · have hlt := ih hrest
        split <;> simp <;> omega

private theorem removeKey_mem (k : Nat) (xs : List CacheEntry) (e : CacheEntry)
    (he : e ∈ removeKey k xs) : e ∈ xs ∧ e.key ≠ k := by
  induction xs with
  | nil => simp [removeKey] at he
  | cons x rest ih =>
      simp only [removeKey] at he
      split at he
      · have h := ih he
        exact ⟨List.mem_cons_of_mem x h.1, h.2⟩
      · rename_i hne
        simp only [List.mem_cons] at he
        rcases he with rfl | hrest
        · exact ⟨List.mem_cons_self .., fun h => hne (beq_iff_eq.mpr h)⟩
        · have h := ih hrest
          exact ⟨List.mem_cons_of_mem x h.1, h.2⟩

private theorem keysUnique_removeKey (k : Nat) (xs : List CacheEntry) (hu : KeysUnique xs) :
    KeysUnique (removeKey k xs) := by
  induction xs with
  | nil => exact hu
  | cons x rest ih =>
      unfold KeysUnique at hu ⊢
      simp only [List.map_cons, List.nodup_cons] at hu
      simp only [removeKey]
      split
      · exact ih hu.2
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hu.2⟩
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨e, he, heq⟩
        have hre := (removeKey_mem k rest e he).1
        apply hu.1
        exact List.mem_map.mpr ⟨e, hre, heq⟩

private theorem keysUnique_append_fresh (xs : List CacheEntry) (newEntry : CacheEntry)
    (hu : KeysUnique xs) (hfresh : ∀ e ∈ xs, e.key ≠ newEntry.key) :
    KeysUnique (xs ++ [newEntry]) := by
  unfold KeysUnique at *
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [List.nodup_append]
  refine ⟨hu, by simp, ?_⟩
  intro a ha b hb
  simp only [List.mem_map] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases ha with ⟨e, he, rfl⟩
  subst hb
  exact hfresh e he

private theorem step_preserves_wf (cap : Nat) (st : CacheState) (op : CacheOp)
    (hwf : CacheWF cap st) :
    CacheWF cap (step cap st op).1 ∧ (step cap st op).2.cacheLen = (step cap st op).1.entries.length := by
  rcases hwf with ⟨hlen, hu⟩
  unfold step
  cases hop : op.kind
  · dsimp only
    cases hfind : findEntry op.key st.entries with
    | none =>
        exact ⟨⟨hlen, hu⟩, rfl⟩
    | some e =>
        dsimp only
        refine ⟨⟨?_, ?_⟩, rfl⟩
        · simpa [updateEntry_length] using hlen
        · exact updateEntry_keysUnique op.key _ st.entries (fun _ => rfl) hu
  · dsimp only
    by_cases hcap0 : cap = 0
    · subst hcap0
      simp only [beq_self_eq_true, ↓reduceIte]
      exact ⟨⟨hlen, hu⟩, trivial⟩
    · have hcap_pos : 0 < cap := Nat.pos_of_ne_zero hcap0
      have hbeq0 : (cap == 0) = false := beq_false_of_ne hcap0
      simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
      cases hfind : findEntry op.key st.entries with
      | some e =>
          dsimp only
          refine ⟨⟨?_, ?_⟩, rfl⟩
          · simpa [updateEntry_length] using hlen
          · exact updateEntry_keysUnique op.key _ st.entries (fun _ => rfl) hu
      | none =>
          dsimp only
          have hfresh := findEntry_none_not_mem op.key st.entries hfind
          by_cases hlt : st.entries.length < cap
          · simp only [hlt, ↓reduceIte]
            refine ⟨⟨?_, ?_⟩, trivial⟩
            · simp [List.length_append]
              omega
            · exact keysUnique_append_fresh st.entries _ hu hfresh
          · simp only [hlt, ↓reduceIte]
            cases hent : st.entries with
            | nil =>
                rw [hent] at hlt
                simp at hlt
                omega
            | cons e0 rest =>
                dsimp only
                rw [hent] at hlen hu hfresh
                have hvm : minEntryAux e0 rest ∈ e0 :: rest := by
                  rcases minEntryAux_mem e0 rest with heq | hmem
                  · rw [heq]; exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem e0 hmem
                have hlen_lt :
                    (removeKey (minEntryAux e0 rest).key (e0 :: rest)).length < (e0 :: rest).length :=
                  removeKey_length_lt (minEntryAux e0 rest).key (e0 :: rest)
                    (minEntryAux e0 rest) hvm rfl
                refine ⟨⟨?_, ?_⟩, rfl⟩
                · simp only [List.length_append, List.length_singleton]
                  omega
                · apply keysUnique_append_fresh
                  · exact keysUnique_removeKey (minEntryAux e0 rest).key (e0 :: rest) hu
                  · intro e he
                    exact hfresh e (removeKey_mem (minEntryAux e0 rest).key (e0 :: rest) e he).1

private theorem runOps_preserves_wf (cap : Nat) (st : CacheState) (ops : List CacheOp)
    (hwf : CacheWF cap st) :
    CacheWF cap (runOps cap st ops).1 ∧
      (runOps cap st ops).2.length = ops.length ∧
      (∀ s ∈ (runOps cap st ops).2, s.cacheLen ≤ cap) := by
  induction ops generalizing st with
  | nil =>
      exact ⟨hwf, rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons op rest ih =>
      have hstep := step_preserves_wf cap st op hwf
      have hrest := ih (step cap st op).1 hstep.1
      simp only [runOps]
      refine ⟨hrest.1, by simp [hrest.2.1], ?_⟩
      intro s hs
      simp only [List.mem_cons] at hs
      rcases hs with rfl | htail
      · rw [hstep.2]
        exact hstep.1.1
      · exact hrest.2.2 s htail

private theorem countOutcome_get_bound (steps : List StepResult) :
    countOutcome OpOutcome.hit steps + countOutcome OpOutcome.missed steps ≤ steps.length ∧
      countOutcome OpOutcome.evictedAndInserted steps ≤ steps.length := by
  induction steps with
  | nil => simp [countOutcome]
  | cons s rest ih =>
      cases h : s.outcome <;> simp [countOutcome, h] at ih ⊢ <;> omega

theorem evaluate_empty_ops (cap : Nat) :
    evaluate { capacity := cap, ops := [] } =
      { finalEntries := []
        finalLen := 0
        steps := []
        hitCount := 0
        missCount := 0
        evictionCount := 0 } := by
  rfl

theorem evaluate_zero_capacity (ops : List CacheOp) :
    (evaluate { capacity := 0, ops := ops }).finalEntries = [] ∧
      (evaluate { capacity := 0, ops := ops }).finalLen = 0 := by
  have hwf_init : CacheWF 0 initState := ⟨Nat.le_refl 0, List.nodup_nil⟩
  have hrun := runOps_preserves_wf 0 initState ops hwf_init
  have hlen0 : (runOps 0 initState ops).1.entries.length = 0 := Nat.eq_zero_of_le_zero hrun.1.1
  have hent0 : (runOps 0 initState ops).1.entries = [] := List.eq_nil_of_length_eq_zero hlen0
  simp [evaluate, hent0]

theorem step_get_hit_updates (cap : Nat) (st : CacheState) (op : CacheOp) (e : CacheEntry)
    (hkind : op.kind = OpKind.get)
    (hfind : findEntry op.key st.entries = some e) :
    (step cap st op).2.outcome = OpOutcome.hit ∧
      (step cap st op).2.foundValue = some e.value ∧
      (step cap st op).2.evictedKey = none ∧
      (step cap st op).1.seq = st.seq + 1 ∧
      (step cap st op).1.entries.length = st.entries.length ∧
      { e with freq := e.freq + 1, seq := st.seq + 1 } ∈ (step cap st op).1.entries := by
  obtain ⟨x, hx, hmem⟩ :=
    updateEntry_spec op.key (fun cur => { cur with freq := cur.freq + 1, seq := st.seq + 1 })
      st.entries e hfind
  rw [hfind] at hx
  cases hx
  simp only [step, hkind, hfind]
  exact ⟨trivial, trivial, trivial, trivial, updateEntry_length _ _ _, hmem⟩

theorem step_put_full_evicts_min (cap : Nat) (st : CacheState) (op : CacheOp)
    (hcap : 0 < cap)
    (hfull : st.entries.length = cap)
    (hkind : op.kind = OpKind.put)
    (hmiss : findEntry op.key st.entries = none) :
    ∃ victim,
      victim ∈ st.entries ∧
      (step cap st op).2.outcome = OpOutcome.evictedAndInserted ∧
      (step cap st op).2.evictedKey = some victim.key ∧
      ∀ e ∈ st.entries, victim.freq < e.freq ∨ (victim.freq = e.freq ∧ victim.seq ≤ e.seq) := by
  have hne : cap ≠ 0 := Nat.ne_of_gt hcap
  have hbeq0 : (cap == 0) = false := beq_false_of_ne hne
  have hnlt : ¬ st.entries.length < cap := by omega
  cases hent : st.entries with
  | nil =>
      rw [hent] at hfull
      simp at hfull
      omega
  | cons e0 rest =>
      have hnlt_len : ¬ rest.length + 1 < cap := by
        rw [hent] at hfull
        simp at hfull
        omega
      have hvm : minEntryAux e0 rest ∈ e0 :: rest := by
        rcases minEntryAux_mem e0 rest with heq | hmem
        · rw [heq]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem e0 hmem
      have hmin := minEntryAux_le e0 rest
      have hstep :
          (step cap st op).2.outcome = OpOutcome.evictedAndInserted ∧
            (step cap st op).2.evictedKey = some (minEntryAux e0 rest).key := by
        unfold step
        simp only [hkind, hbeq0, Bool.false_eq_true, ↓reduceIte, hmiss]
        simp [hent, hnlt_len]
      refine ⟨minEntryAux e0 rest, hvm, hstep.1, hstep.2, ?_⟩
      intro e he
      rw [List.mem_cons] at he
      rcases he with rfl | hrest
      · exact hmin.1
      · exact hmin.2 e hrest

theorem evaluate_preserves_capacity_and_unique_keys (input : SpecInput) :
    (evaluate input).finalEntries.length ≤ input.capacity ∧
      (evaluate input).finalLen = (evaluate input).finalEntries.length ∧
      ((evaluate input).finalEntries.map (·.key)).Nodup := by
  have hwf_init : CacheWF input.capacity initState := ⟨Nat.zero_le _, List.nodup_nil⟩
  have hrun := runOps_preserves_wf input.capacity initState input.ops hwf_init
  exact ⟨hrun.1.1, rfl, hrun.1.2⟩

theorem evaluate_trace_accounting (input : SpecInput) :
    (evaluate input).steps.length = input.ops.length ∧
      (evaluate input).hitCount + (evaluate input).missCount ≤ input.ops.length ∧
      (evaluate input).evictionCount ≤ input.ops.length ∧
      ∀ s ∈ (evaluate input).steps, s.cacheLen ≤ input.capacity := by
  have hwf_init : CacheWF input.capacity initState := ⟨Nat.zero_le _, List.nodup_nil⟩
  have hrun := runOps_preserves_wf input.capacity initState input.ops hwf_init
  have hcnt := countOutcome_get_bound (runOps input.capacity initState input.ops).2
  refine ⟨hrun.2.1, ?_, ?_, hrun.2.2⟩
  · simpa [evaluate, hrun.2.1] using hcnt.1
  · simpa [evaluate, hrun.2.1] using hcnt.2

end Specs.LfuCache
