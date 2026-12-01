import Lean.Data.Json
import Specs.OracleWire

namespace Specs.ConsistentHash

open Lean (FromJson Json ToJson)

structure VNode where
  hash : Nat
  nodeId : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  vnodes : List VNode
  keyHash : Nat
  replicationFactor : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  replicas : List Nat
  distinctNodeCount : Nat
  returnedCount : Nat
  startIndex : Nat
  wrappedStart : Bool
  deriving Repr, DecidableEq, FromJson, ToJson

def insertByHash (x : VNode) : List VNode → List VNode
  | [] => [x]
  | y :: ys =>
      if x.hash ≤ y.hash then
        x :: y :: ys
      else
        y :: insertByHash x ys

def sortVNodes (xs : List VNode) : List VNode :=
  xs.foldr insertByHash []

def findStartAux (keyHash idx : Nat) : List VNode → Nat × Bool
  | [] => (0, true)
  | v :: rest =>
      if keyHash ≤ v.hash then
        (idx, false)
      else
        findStartAux keyHash (idx + 1) rest

def findStart (keyHash : Nat) : List VNode → Nat × Bool
  | [] => (0, false)
  | ring => findStartAux keyHash 0 ring

def distinctNodesAux (seen : List Nat) : List VNode → List Nat
  | [] => []
  | v :: rest =>
      if seen.contains v.nodeId then
        distinctNodesAux seen rest
      else
        v.nodeId :: distinctNodesAux (v.nodeId :: seen) rest

def collectDistinctAux (seen : List Nat) : Nat → List VNode → List Nat
  | 0, _ => []
  | _, [] => []
  | r + 1, v :: rest =>
      if seen.contains v.nodeId then
        collectDistinctAux seen (r + 1) rest
      else
        v.nodeId :: collectDistinctAux (v.nodeId :: seen) r rest

def evaluate (input : SpecInput) : SpecOutput :=
  let ring := sortVNodes input.vnodes
  let (startIdx, wrapped) := findStart input.keyHash ring
  let rotated := ring.drop startIdx ++ ring.take startIdx
  let replicas := collectDistinctAux [] input.replicationFactor rotated
  let distinctCount := (distinctNodesAux [] ring).length
  { replicas := replicas
    distinctNodeCount := distinctCount
    returnedCount := replicas.length
    startIndex := startIdx
    wrappedStart := wrapped }

private def checkSafeNatField (ctx field : String) (j : Json) : Except String Unit := do
  let val ← OracleWire.getObjField ctx field j
  let n ← Lean.fromJson? (α := Nat) val
  OracleWire.checkSafeNat s!"{ctx}.{field}" n

def evalWireJson (j : Json) : Except String Json := do
  OracleWire.checkExactKeys "payload" ["vnodes", "keyHash", "replicationFactor"] j
  let vnodesJson ← OracleWire.getObjField "payload" "vnodes" j
  let vnodeElems ← OracleWire.getArrElems "vnodes" vnodesJson
  for (item, idx) in vnodeElems.zipIdx do
    let ctx := s!"vnodes[{idx}]"
    OracleWire.checkExactKeys ctx ["hash", "nodeId"] item
    checkSafeNatField ctx "hash" item
    checkSafeNatField ctx "nodeId" item
  checkSafeNatField "payload" "keyHash" j
  checkSafeNatField "payload" "replicationFactor" j
  let input ← Lean.fromJson? (α := SpecInput) j
  pure (Lean.toJson (evaluate input))

example :
    evaluate
      { vnodes :=
          [ { hash := 10, nodeId := 2 }
          , { hash := 25, nodeId := 1 }
          , { hash := 40, nodeId := 2 }
          , { hash := 70, nodeId := 3 } ]
        keyHash := 30
        replicationFactor := 3 } =
      { replicas := [2, 3, 1]
        distinctNodeCount := 3
        returnedCount := 3
        startIndex := 2
        wrappedStart := false } := by
  decide

example :
    evaluate
      { vnodes :=
          [ { hash := 5, nodeId := 10 }
          , { hash := 15, nodeId := 10 }
          , { hash := 30, nodeId := 20 } ]
        keyHash := 99
        replicationFactor := 5 } =
      { replicas := [10, 20]
        distinctNodeCount := 2
        returnedCount := 2
        startIndex := 0
        wrappedStart := true } := by
  decide

example :
    evaluate
      { vnodes := []
        keyHash := 42
        replicationFactor := 3 } =
      { replicas := []
        distinctNodeCount := 0
        returnedCount := 0
        startIndex := 0
        wrappedStart := false } := by
  decide

example :
    evaluate
      { vnodes :=
          [ { hash := 100, nodeId := 7 }
          , { hash := 9007199254740991, nodeId := 9 } ]
        keyHash := 9007199254740991
        replicationFactor := 0 } =
      { replicas := []
        distinctNodeCount := 2
        returnedCount := 0
        startIndex := 1
        wrappedStart := false } := by
  decide

example :
    evaluate
      { vnodes :=
          [ { hash := 20, nodeId := 1 }
          , { hash := 20, nodeId := 2 }
          , { hash := 50, nodeId := 3 } ]
        keyHash := 10
        replicationFactor := 2 } =
      { replicas := [1, 2]
        distinctNodeCount := 3
        returnedCount := 2
        startIndex := 0
        wrappedStart := false } := by
  decide

private theorem insertByHash_len (x : VNode) (xs : List VNode) :
    (insertByHash x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    unfold insertByHash
    split <;> simp [ih]

private theorem sortVNodes_len (xs : List VNode) :
    (sortVNodes xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold sortVNodes at ih ⊢
    simp only [List.foldr_cons, insertByHash_len, List.length_cons]
    omega

private theorem mem_insertByHash (x v : VNode) (xs : List VNode) :
    v ∈ insertByHash x xs ↔ v = x ∨ v ∈ xs := by
  induction xs with
  | nil => simp [insertByHash]
  | cons y ys ih =>
    unfold insertByHash
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]
      exact ⟨fun h => h.elim (fun h1 => Or.inr (Or.inl h1)) (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3))),
             fun h => h.elim (fun h1 => Or.inr (Or.inl h1)) (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3)))⟩

private theorem mem_sortVNodes (v : VNode) (xs : List VNode) :
    v ∈ sortVNodes xs ↔ v ∈ xs := by
  induction xs with
  | nil => simp [sortVNodes]
  | cons x xs ih =>
    simp only [sortVNodes, List.foldr_cons, mem_insertByHash, List.mem_cons]
    exact ⟨fun h => h.elim Or.inl (fun h2 => Or.inr (ih.mp h2)),
           fun h => h.elim Or.inl (fun h2 => Or.inr (ih.mpr h2))⟩

private theorem findStartAux_bound (keyHash idx : Nat) (xs : List VNode)
    (hxs : xs ≠ []) :
    (findStartAux keyHash idx xs).1 < idx + xs.length ∨ (findStartAux keyHash idx xs).1 = 0 := by
  induction xs generalizing idx with
  | nil => contradiction
  | cons v rest ih =>
    unfold findStartAux
    split
    · left
      simp
    · cases rest with
      | nil =>
        right
        rfl
      | cons w ws =>
        have hrec := ih (idx + 1) (by simp)
        rcases hrec with hlt | hzero
        · left
          simp at hlt ⊢
          omega
        · right
          exact hzero

private theorem findStart_bound (keyHash : Nat) (ring : List VNode)
    (hr : ring ≠ []) :
    (findStart keyHash ring).1 < ring.length := by
  cases ring with
  | nil => contradiction
  | cons v rest =>
    unfold findStart
    rcases findStartAux_bound keyHash 0 (v :: rest) (by simp) with hlt | hzero
    · simpa using hlt
    · rw [hzero]
      simp

private theorem collectDistinctAux_zero (seen : List Nat) (xs : List VNode) :
    collectDistinctAux seen 0 xs = [] := by
  cases xs <;> rfl

private theorem collectDistinctAux_mem (seen : List Nat) (rem : Nat) (xs : List VNode)
    {nid : Nat} (hnid : nid ∈ collectDistinctAux seen rem xs) :
    nid ∉ seen ∧ ∃ v ∈ xs, v.nodeId = nid := by
  induction xs generalizing seen rem with
  | nil =>
    cases rem <;> simp [collectDistinctAux] at hnid
  | cons v rest ih =>
    cases rem with
    | zero =>
      simp [collectDistinctAux] at hnid
    | succ r =>
      unfold collectDistinctAux at hnid
      split at hnid
      · rename_i hcontains
        have hrec := ih seen (r + 1) hnid
        exact ⟨hrec.1, let ⟨w, hw, heq⟩ := hrec.2; ⟨w, List.mem_cons_of_mem v hw, heq⟩⟩
      · rename_i hnot
        simp only [List.mem_cons] at hnid
        rcases hnid with rfl | htail
        · refine ⟨?_, v, List.mem_cons_self .., rfl⟩
          intro hmem
          have : seen.contains v.nodeId = true := List.contains_iff_mem.mpr hmem
          contradiction
        · have hrec := ih (v.nodeId :: seen) r htail
          refine ⟨fun hmem => hrec.1 (List.mem_cons_of_mem v.nodeId hmem), ?_⟩
          rcases hrec.2 with ⟨w, hw, heq⟩
          exact ⟨w, List.mem_cons_of_mem v hw, heq⟩

private theorem collectDistinctAux_nodup (seen : List Nat) (rem : Nat) (xs : List VNode) :
    (collectDistinctAux seen rem xs).Nodup := by
  induction xs generalizing seen rem with
  | nil =>
    cases rem <;> simp [collectDistinctAux]
  | cons v rest ih =>
    cases rem with
    | zero =>
      simp [collectDistinctAux]
    | succ r =>
      unfold collectDistinctAux
      split
      · exact ih seen (r + 1)
      · rw [List.nodup_cons]
        refine ⟨?_, ih (v.nodeId :: seen) r⟩
        intro hmem
        have hsub := (collectDistinctAux_mem (v.nodeId :: seen) r rest hmem).1
        exact hsub (List.mem_cons_self ..)

private theorem distinctNodesAux_mem_iff (seen : List Nat) (xs : List VNode) (nid : Nat) :
    nid ∈ distinctNodesAux seen xs ↔ nid ∉ seen ∧ ∃ v ∈ xs, v.nodeId = nid := by
  induction xs generalizing seen with
  | nil =>
    simp [distinctNodesAux]
  | cons v rest ih =>
    unfold distinctNodesAux
    split
    · rename_i hcontains
      have hvin : v.nodeId ∈ seen := List.contains_iff_mem.mp hcontains
      rw [ih seen]
      constructor
      · rintro ⟨hnot, w, hw, heq⟩
        exact ⟨hnot, w, List.mem_cons_of_mem v hw, heq⟩
      · rintro ⟨hnot, w, hw, heq⟩
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hrest
        · rw [← heq] at hnot
          contradiction
        · exact ⟨hnot, w, hrest, heq⟩
    · rename_i hnotcontains
      have hvnot : v.nodeId ∉ seen := fun h => by
        have := List.contains_iff_mem.mpr h
        contradiction
      rw [List.mem_cons, ih (v.nodeId :: seen)]
      constructor
      · intro h
        rcases h with rfl | ⟨hnot, w, hw, heq⟩
        · exact ⟨hvnot, v, List.mem_cons_self .., rfl⟩
        · exact ⟨fun hs => hnot (List.mem_cons_of_mem v.nodeId hs), w, List.mem_cons_of_mem v hw, heq⟩
      · rintro ⟨hnot, w, hw, heq⟩
        rcases List.mem_cons.mp hw with rfl | hrest
        · left
          exact heq.symm
        · by_cases hveq : nid = v.nodeId
          · left
            exact hveq
          · right
            refine ⟨fun hs => ?_, w, hrest, heq⟩
            rcases List.mem_cons.mp hs with h1 | h2
            · exact hveq h1
            · exact hnot h2

private theorem distinctNodesAux_nodup (seen : List Nat) (xs : List VNode) :
    (distinctNodesAux seen xs).Nodup := by
  induction xs generalizing seen with
  | nil => simp [distinctNodesAux]
  | cons v rest ih =>
    unfold distinctNodesAux
    split
    · exact ih seen
    · rw [List.nodup_cons]
      refine ⟨?_, ih (v.nodeId :: seen)⟩
      intro hmem
      have h := (distinctNodesAux_mem_iff (v.nodeId :: seen) rest v.nodeId).mp hmem
      exact h.1 (List.mem_cons_self ..)

private theorem distinctNodesAux_length_le (seen : List Nat) (xs : List VNode) :
    (distinctNodesAux seen xs).length ≤ xs.length := by
  induction xs generalizing seen with
  | nil => simp [distinctNodesAux]
  | cons v rest ih =>
    unfold distinctNodesAux
    split
    · exact Nat.le_trans (ih seen) (Nat.le_succ _)
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (ih (v.nodeId :: seen))

private theorem collectDistinctAux_length_eq (seen : List Nat) (rem : Nat) (xs : List VNode) :
    (collectDistinctAux seen rem xs).length = Nat.min rem (distinctNodesAux seen xs).length := by
  induction xs generalizing seen rem with
  | nil =>
    cases rem <;> simp [collectDistinctAux, distinctNodesAux]
  | cons v rest ih =>
    cases rem with
    | zero =>
      simp [collectDistinctAux]
    | succ r =>
      unfold collectDistinctAux distinctNodesAux
      split
      · exact ih seen (r + 1)
      · simp only [List.length_cons]
        rw [ih (v.nodeId :: seen) r]
        simp only [Nat.min_def]
        split <;> split <;> omega

private theorem mem_erase_of_nodup {α : Type} [DecidableEq α] (a : α) :
    ∀ l : List α, l.Nodup → a ∈ l →
      (l.erase a).Nodup ∧ (l.erase a).length + 1 = l.length ∧
      (∀ x, x ∈ l.erase a ↔ x ∈ l ∧ x ≠ a)
  | [], _, ha => by contradiction
  | b :: bs, hnd, ha => by
    rw [List.nodup_cons] at hnd
    by_cases hba : b = a
    · subst hba
      simp only [List.erase_cons_head]
      refine ⟨hnd.2, rfl, fun x => ⟨fun hx => ⟨List.mem_cons_of_mem _ hx, fun h => hnd.1 (h ▸ hx)⟩, ?_⟩⟩
      rintro ⟨hx, hne⟩
      rcases List.mem_cons.mp hx with rfl | hbs
      · contradiction
      · exact hbs
    · have hne : (b == a) = false := beq_false_of_ne hba
      have ha_bs : a ∈ bs := by
        rcases List.mem_cons.mp ha with rfl | hbs
        · contradiction
        · exact hbs
      have hrec := mem_erase_of_nodup a bs hnd.2 ha_bs
      have herase : (b :: bs).erase a = b :: bs.erase a := by
        simp [List.erase, hne]
      rw [herase]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.nodup_cons]
        exact ⟨fun hb => hnd.1 ((hrec.2.2 b).mp hb).1, hrec.1⟩
      · simp [hrec.2.1]
      · intro x
        simp only [List.mem_cons, hrec.2.2 x]
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨Or.inl rfl, hba⟩
          · exact ⟨Or.inr h1, h2⟩
        · rintro ⟨rfl | h1, h2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h1, h2⟩

private theorem nodup_length_eq_of_mem_iff {α : Type} [DecidableEq α] :
    ∀ l₁ l₂ : List α, l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁.length = l₂.length
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hmem => by
    have : b ∈ ([] : List α) := (hmem b).mpr (List.mem_cons_self ..)
    contradiction
  | a :: as, l₂, hnd1, hnd2, hmem => by
    rw [List.nodup_cons] at hnd1
    have ha2 : a ∈ l₂ := (hmem a).mp (List.mem_cons_self ..)
    have her := mem_erase_of_nodup a l₂ hnd2 ha2
    have hmem_sub : ∀ x, x ∈ as ↔ x ∈ l₂.erase a := by
      intro x
      rw [her.2.2 x]
      constructor
      · intro hx
        exact ⟨(hmem x).mp (List.mem_cons_of_mem a hx), fun h => hnd1.1 (h ▸ hx)⟩
      · rintro ⟨hx, _⟩
        rcases List.mem_cons.mp ((hmem x).mpr hx) with rfl | has
        · contradiction
        · exact has
    have hlen := nodup_length_eq_of_mem_iff as (l₂.erase a) hnd1.2 her.1 hmem_sub
    simp only [List.length_cons]
    omega

private theorem mem_drop_append_take (k : Nat) (xs : List VNode) (v : VNode) :
    v ∈ xs.drop k ++ xs.take k ↔ v ∈ xs := by
  rw [List.mem_append, or_comm, ← List.mem_append, List.take_append_drop]

theorem evaluate_empty_ring (keyHash replicationFactor : Nat) :
    evaluate { vnodes := [], keyHash := keyHash, replicationFactor := replicationFactor } =
      { replicas := []
        distinctNodeCount := 0
        returnedCount := 0
        startIndex := 0
        wrappedStart := false } := by
  cases replicationFactor <;> rfl

theorem evaluate_zero_replication (vnodes : List VNode) (keyHash : Nat) :
    (evaluate { vnodes := vnodes, keyHash := keyHash, replicationFactor := 0 }).replicas = [] ∧
      (evaluate { vnodes := vnodes, keyHash := keyHash, replicationFactor := 0 }).returnedCount = 0 := by
  simp [evaluate, collectDistinctAux_zero]

theorem evaluate_replicas_nodup (input : SpecInput) :
    (evaluate input).replicas.Nodup := by
  unfold evaluate
  exact collectDistinctAux_nodup [] input.replicationFactor _

theorem evaluate_replicas_subset (input : SpecInput) :
    ∀ nid ∈ (evaluate input).replicas, ∃ v ∈ input.vnodes, v.nodeId = nid := by
  unfold evaluate
  intro nid hnid
  have hmem := (collectDistinctAux_mem [] input.replicationFactor _ hnid).2
  rcases hmem with ⟨v, hv, heq⟩
  have hrot := (mem_drop_append_take (findStart input.keyHash (sortVNodes input.vnodes)).1 (sortVNodes input.vnodes) v).mp hv
  exact ⟨v, (mem_sortVNodes v input.vnodes).mp hrot, heq⟩

theorem evaluate_returned_count_eq_min (input : SpecInput) :
    (evaluate input).returnedCount = (evaluate input).replicas.length ∧
      (evaluate input).replicas.length = Nat.min input.replicationFactor (evaluate input).distinctNodeCount := by
  unfold evaluate
  dsimp only
  refine ⟨rfl, ?_⟩
  let ring := sortVNodes input.vnodes
  let startIdx := (findStart input.keyHash ring).1
  let rotated := ring.drop startIdx ++ ring.take startIdx
  change (collectDistinctAux [] input.replicationFactor rotated).length =
    Nat.min input.replicationFactor (distinctNodesAux [] ring).length
  rw [collectDistinctAux_length_eq [] input.replicationFactor rotated]
  have hlen : (distinctNodesAux [] rotated).length = (distinctNodesAux [] ring).length := by
    apply nodup_length_eq_of_mem_iff
    · exact distinctNodesAux_nodup [] rotated
    · exact distinctNodesAux_nodup [] ring
    · intro x
      rw [distinctNodesAux_mem_iff, distinctNodesAux_mem_iff]
      simp only [List.not_mem_nil, not_false_eq_true, true_and]
      constructor
      · rintro ⟨v, hv, heq⟩
        exact ⟨v, (mem_drop_append_take startIdx ring v).mp hv, heq⟩
      · rintro ⟨v, hv, heq⟩
        exact ⟨v, (mem_drop_append_take startIdx ring v).mpr hv, heq⟩
  rw [hlen]

theorem evaluate_distinct_node_count_le (input : SpecInput) :
    (evaluate input).distinctNodeCount ≤ input.vnodes.length := by
  unfold evaluate
  dsimp only
  have h1 := distinctNodesAux_length_le [] (sortVNodes input.vnodes)
  rw [sortVNodes_len] at h1
  exact h1

theorem evaluate_start_index_bound (input : SpecInput) (hne : input.vnodes ≠ []) :
    (evaluate input).startIndex < input.vnodes.length := by
  unfold evaluate
  dsimp only
  have hring : sortVNodes input.vnodes ≠ [] := by
    intro h
    have hlen := sortVNodes_len input.vnodes
    rw [h, List.length_nil] at hlen
    exact hne (List.eq_nil_of_length_eq_zero hlen.symm)
  have hbound := findStart_bound input.keyHash (sortVNodes input.vnodes) hring
  rwa [sortVNodes_len] at hbound

theorem insertByHash_eq_hash_head (a b : VNode) (ys : List VNode) (heq : a.hash = b.hash) :
    insertByHash a (b :: ys) = a :: b :: ys := by
  simp [insertByHash, heq]

theorem evaluate_equal_hash_tie_order (h id1 id2 keyHash : Nat) (hne : id1 ≠ id2) :
    (evaluate
      { vnodes := [{ hash := h, nodeId := id1 }, { hash := h, nodeId := id2 }]
        keyHash := keyHash
        replicationFactor := 2 }).replicas = [id1, id2] := by
  have h1 : insertByHash { hash := h, nodeId := id1 } (insertByHash { hash := h, nodeId := id2 } []) =
      [{ hash := h, nodeId := id1 }, { hash := h, nodeId := id2 }] :=
    insertByHash_eq_hash_head _ _ [] rfl
  have hstart :
      (findStart keyHash [{ hash := h, nodeId := id1 }, { hash := h, nodeId := id2 }]).1 = 0 := by
    by_cases hle : keyHash ≤ h
    · simp [findStart, findStartAux, hle]
    · simp [findStart, findStartAux, hle]
  simp only [evaluate, sortVNodes, List.foldr_cons, List.foldr_nil, h1, hstart,
    List.drop_zero, List.take_zero, List.append_nil]
  simp [collectDistinctAux, hne.symm]

end Specs.ConsistentHash
