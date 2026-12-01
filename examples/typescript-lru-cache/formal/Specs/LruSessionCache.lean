import Lean.Data.Json
import Specs.OracleWire

namespace Specs.LruSessionCache

open Lean (FromJson Json ToJson)

inductive OpKind where
  | set
  | get
  | peek
  | delete
  deriving Repr, DecidableEq

instance : ToJson OpKind where
  toJson
    | .set => Json.str "set"
    | .get => Json.str "get"
    | .peek => Json.str "peek"
    | .delete => Json.str "delete"

instance : FromJson OpKind where
  fromJson?
    | .str "set" => .ok .set
    | .str "get" => .ok .get
    | .str "peek" => .ok .peek
    | .str "delete" => .ok .delete
    | .str other => .error s!"unknown op kind '{other}'"
    | _ => .error "expected string for op kind"

structure CacheOp where
  kind : OpKind
  key : Nat
  value : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure CacheEntry where
  key : Nat
  value : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure StepResult where
  found : Option Nat
  deleted : Bool
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  capacity : Nat
  ops : List CacheOp
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  steps : List StepResult
  entries : List CacheEntry
  deriving Repr, DecidableEq, FromJson, ToJson

def findEntry (k : Nat) : List CacheEntry → Option Nat
  | [] => none
  | e :: rest => if e.key == k then some e.value else findEntry k rest

def eraseKey (k : Nat) : List CacheEntry → List CacheEntry
  | [] => []
  | e :: rest => if e.key == k then eraseKey k rest else e :: eraseKey k rest

def step (cap : Nat) (entries : List CacheEntry) (op : CacheOp) :
    List CacheEntry × StepResult :=
  match op.kind with
  | .set =>
      let next := ({ key := op.key, value := op.value } :: eraseKey op.key entries).take cap
      (next, { found := none, deleted := false })
  | .get =>
      match findEntry op.key entries with
      | some v =>
          let next := { key := op.key, value := v } :: eraseKey op.key entries
          (next, { found := some v, deleted := false })
      | none =>
          (entries, { found := none, deleted := false })
  | .peek =>
      (entries, { found := findEntry op.key entries, deleted := false })
  | .delete =>
      match findEntry op.key entries with
      | some _ => (eraseKey op.key entries, { found := none, deleted := true })
      | none => (entries, { found := none, deleted := false })

def runOps (cap : Nat) (entries : List CacheEntry) :
    List CacheOp → List StepResult × List CacheEntry
  | [] => ([], entries)
  | op :: rest =>
      let (entries', res) := step cap entries op
      let (restSteps, finalEntries) := runOps cap entries' rest
      (res :: restSteps, finalEntries)

def evaluate (input : SpecInput) : SpecOutput :=
  let (steps, entries) := runOps input.capacity [] input.ops
  { steps := steps, entries := entries }

def evalWireJson (j : Json) : Except String Json := do
  OracleWire.checkExactKeys "payload" ["capacity", "ops"] j
  let opsJson ← OracleWire.getObjField "payload" "ops" j
  let opElems ← OracleWire.getArrElems "payload.ops" opsJson
  for opJson in opElems do
    OracleWire.checkExactKeys "op" ["kind", "key", "value"] opJson
    OracleWire.requireStrField "op" "kind" opJson
  let input ← Lean.fromJson? (α := SpecInput) j
  if input.capacity == 0 then
    throw "capacity must be at least 1"
  OracleWire.checkSafeNat "payload.capacity" input.capacity
  for op in input.ops do
    OracleWire.checkSafeNat "op.key" op.key
    OracleWire.checkSafeNat "op.value" op.value
  pure (Lean.toJson (evaluate input))

example :
    evaluate
      { capacity := 2
        ops :=
          [ { kind := .set, key := 1, value := 10 }
          , { kind := .set, key := 2, value := 20 }
          , { kind := .set, key := 3, value := 30 }
          ] } =
      { steps :=
          [ { found := none, deleted := false }
          , { found := none, deleted := false }
          , { found := none, deleted := false }
          ]
        entries :=
          [ { key := 3, value := 30 }
          , { key := 2, value := 20 }
          ] } := by
  decide

example :
    evaluate
      { capacity := 2
        ops :=
          [ { kind := .set, key := 1, value := 10 }
          , { kind := .set, key := 2, value := 20 }
          , { kind := .peek, key := 1, value := 0 }
          , { kind := .get, key := 1, value := 0 }
          , { kind := .set, key := 3, value := 30 }
          ] } =
      { steps :=
          [ { found := none, deleted := false }
          , { found := none, deleted := false }
          , { found := some 10, deleted := false }
          , { found := some 10, deleted := false }
          , { found := none, deleted := false }
          ]
        entries :=
          [ { key := 3, value := 30 }
          , { key := 1, value := 10 }
          ] } := by
  decide

example :
    evaluate
      { capacity := 2
        ops :=
          [ { kind := .set, key := 1, value := 10 }
          , { kind := .set, key := 2, value := 20 }
          , { kind := .delete, key := 1, value := 0 }
          , { kind := .delete, key := 1, value := 0 }
          , { kind := .get, key := 1, value := 0 }
          ] } =
      { steps :=
          [ { found := none, deleted := false }
          , { found := none, deleted := false }
          , { found := none, deleted := true }
          , { found := none, deleted := false }
          , { found := none, deleted := false }
          ]
        entries :=
          [ { key := 2, value := 20 }
          ] } := by
  decide

theorem set_length_le_cap (cap : Nat) (entries : List CacheEntry) (k v : Nat) :
    (step cap entries { kind := .set, key := k, value := v }).1.length ≤ cap := by
  simp [step, List.length_take]
  exact Nat.min_le_left _ _

theorem peek_preserves_entries (cap : Nat) (entries : List CacheEntry) (k v : Nat) :
    (step cap entries { kind := .peek, key := k, value := v }).1 = entries := by
  rfl

theorem set_then_get_hit (cap : Nat) (hcap : 0 < cap) (entries : List CacheEntry)
    (k v v' : Nat) :
    let afterSet := (step cap entries { kind := .set, key := k, value := v }).1
    (step cap afterSet { kind := .get, key := k, value := v' }).2 =
      { found := some v, deleted := false } := by
  cases cap with
  | zero => contradiction
  | succ n =>
      simp [step, List.take_succ_cons, findEntry]

theorem trace_length_le_cap (input : SpecInput) :
    (evaluate input).entries.length ≤ input.capacity := by
  have eraseKey_length_le :
      ∀ (k : Nat) (xs : List CacheEntry), (eraseKey k xs).length ≤ xs.length := by
    intro k xs
    induction xs with
    | nil => simp [eraseKey]
    | cons e rest ih =>
        by_cases h : e.key == k
        · simp [eraseKey, h]
          exact Nat.le_trans ih (Nat.le_succ _)
        · simp [eraseKey, h]
          exact ih
  have findEntry_some_eraseKey_length :
      ∀ (k : Nat) (xs : List CacheEntry) (v : Nat),
        findEntry k xs = some v → (eraseKey k xs).length < xs.length := by
    intro k xs v hfind
    induction xs with
    | nil => simp [findEntry] at hfind
    | cons e rest ih =>
        by_cases h : e.key == k
        · simp [eraseKey, h]
          exact Nat.lt_succ_of_le (eraseKey_length_le k rest)
        · simp [findEntry, h] at hfind
          simp [eraseKey, h]
          exact ih hfind
  have step_length_le_cap :
      ∀ (cap : Nat) (xs : List CacheEntry) (op : CacheOp),
        xs.length ≤ cap → (step cap xs op).1.length ≤ cap := by
    intro cap xs op hlen
    cases hkind : op.kind with
    | set =>
        simp [step, hkind, List.length_take]
        exact Nat.min_le_left _ _
    | get =>
        simp only [step, hkind]
        cases hfind : findEntry op.key xs with
        | none => exact hlen
        | some v =>
            have hlt := findEntry_some_eraseKey_length op.key xs v hfind
            have hle : ({ key := op.key, value := v } :: eraseKey op.key xs).length ≤ xs.length :=
              hlt
            exact Nat.le_trans hle hlen
    | peek =>
        simp [step, hkind]
        exact hlen
    | delete =>
        simp only [step, hkind]
        cases hfind : findEntry op.key xs with
        | none => exact hlen
        | some _ =>
            exact Nat.le_trans (eraseKey_length_le op.key xs) hlen
  have runOps_length_le_cap :
      ∀ (ops : List CacheOp) (xs : List CacheEntry),
        xs.length ≤ input.capacity → (runOps input.capacity xs ops).2.length ≤ input.capacity := by
    intro ops
    induction ops with
    | nil =>
        intro xs hlen
        exact hlen
    | cons op rest ih =>
        intro xs hlen
        simp only [runOps]
        exact ih (step input.capacity xs op).1 (step_length_le_cap input.capacity xs op hlen)
  exact runOps_length_le_cap input.ops [] (Nat.zero_le _)

end Specs.LruSessionCache
