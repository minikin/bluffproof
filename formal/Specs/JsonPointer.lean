import Lean.Data.Json
import Specs.OracleWire

namespace Specs.JsonPointer

open Lean (FromJson ToJson)

inductive ValueKind where
  | null
  | bool
  | uint
  | str
  | arr
  | obj
  deriving Repr, DecidableEq, FromJson, ToJson

structure ObjEntry where
  key : String
  nodeIdx : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure AstNode where
  kind : ValueKind
  boolVal : Bool
  uintVal : Nat
  strVal : String
  arrElems : List Nat
  objEntries : List ObjEntry
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  nodes : List AstNode
  rootIdx : Nat
  pointer : String
  rawTokens : List String
  deriving Repr, DecidableEq, FromJson, ToJson

inductive LookupError where
  | invalidPointer
  | invalidEscape
  | danglingRef
  | notFound
  | invalidIndex
  | outOfBounds
  | typeMismatch
  deriving Repr, DecidableEq

inductive LookupStatus where
  | ok
  | invalidPointer
  | invalidEscape
  | danglingRef
  | notFound
  | invalidIndex
  | outOfBounds
  | typeMismatch
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  status : LookupStatus
  found : Bool
  matchedNodeIdx : Nat
  matchedKind : ValueKind
  matchedBoolVal : Bool
  matchedUintVal : Nat
  matchedStrVal : String
  parsedTokens : List String
  escapedPointer : String
  roundTripOk : Bool
  deriving Repr, DecidableEq, FromJson, ToJson

def errorToStatus : LookupError → LookupStatus
  | .invalidPointer => .invalidPointer
  | .invalidEscape => .invalidEscape
  | .danglingRef => .danglingRef
  | .notFound => .notFound
  | .invalidIndex => .invalidIndex
  | .outOfBounds => .outOfBounds
  | .typeMismatch => .typeMismatch

def escapeChars : List Char → List Char
  | [] => []
  | '~' :: rest => '~' :: '0' :: escapeChars rest
  | '/' :: rest => '~' :: '1' :: escapeChars rest
  | c :: rest => c :: escapeChars rest

def escapeToken (token : String) : String :=
  String.ofList (escapeChars token.toList)

def formatPointer : List String → String
  | [] => ""
  | tok :: rest => "/" ++ escapeToken tok ++ formatPointer rest

def unescapeChars : List Char → Except LookupError (List Char)
  | [] => Except.ok []
  | '~' :: '0' :: rest =>
      match unescapeChars rest with
      | Except.error err => Except.error err
      | Except.ok tail => Except.ok ('~' :: tail)
  | '~' :: '1' :: rest =>
      match unescapeChars rest with
      | Except.error err => Except.error err
      | Except.ok tail => Except.ok ('/' :: tail)
  | '~' :: _ => Except.error LookupError.invalidEscape
  | c :: rest =>
      match unescapeChars rest with
      | Except.error err => Except.error err
      | Except.ok tail => Except.ok (c :: tail)

def unescapeToken (raw : String) : Except LookupError String :=
  match unescapeChars raw.toList with
  | Except.error err => Except.error err
  | Except.ok chars => Except.ok (String.ofList chars)

def unescapeTokens : List String → Except LookupError (List String)
  | [] => Except.ok []
  | tok :: rest =>
      match unescapeToken tok with
      | Except.error err => Except.error err
      | Except.ok u =>
          match unescapeTokens rest with
          | Except.error err => Except.error err
          | Except.ok us => Except.ok (u :: us)

def splitSlashGo (acc : List Char) : List Char → List String
  | [] => [String.ofList acc.reverse]
  | '/' :: rest => String.ofList acc.reverse :: splitSlashGo [] rest
  | c :: rest => splitSlashGo (c :: acc) rest

def splitSlash (chars : List Char) : List String :=
  splitSlashGo [] chars

def parsePointer (pointer : String) : Except LookupError (List String) :=
  match pointer.toList with
  | [] => Except.ok []
  | '/' :: rest => unescapeTokens (splitSlash rest)
  | _ => Except.error LookupError.invalidPointer

def parseDigits (acc : Nat) : List Char → Except LookupError Nat
  | [] => Except.ok acc
  | d :: rest =>
      if '0' ≤ d ∧ d ≤ '9' then
        parseDigits (acc * 10 + (d.toNat - '0'.toNat)) rest
      else
        Except.error LookupError.invalidIndex

def parseArrayIndex (token : String) : Except LookupError Nat :=
  if token == "-" then
    Except.error LookupError.notFound
  else
    match token.toList with
    | ['0'] => Except.ok 0
    | c :: rest =>
        if '1' ≤ c ∧ c ≤ '9' then
          parseDigits (c.toNat - '0'.toNat) rest
        else
          Except.error LookupError.invalidIndex
    | [] => Except.error LookupError.invalidIndex

def lookupTokens (nodes : List AstNode) (nodeIdx : Nat) :
    List String → Except LookupError (Nat × AstNode)
  | [] =>
      match nodes[nodeIdx]? with
      | none => Except.error LookupError.danglingRef
      | some node => Except.ok (nodeIdx, node)
  | tok :: rest =>
      match nodes[nodeIdx]? with
      | none => Except.error LookupError.danglingRef
      | some node =>
          match node.kind with
          | .obj =>
              match node.objEntries.find? (fun e => e.key == tok) with
              | none => Except.error LookupError.notFound
              | some entry => lookupTokens nodes entry.nodeIdx rest
          | .arr =>
              match parseArrayIndex tok with
              | Except.error err => Except.error err
              | Except.ok arrIdx =>
                  match node.arrElems[arrIdx]? with
                  | none => Except.error LookupError.outOfBounds
                  | some childIdx => lookupTokens nodes childIdx rest
          | .null | .bool | .uint | .str =>
              Except.error LookupError.typeMismatch

def projectSuccess (nodeIdx : Nat) (node : AstNode) (tokens : List String)
    (escaped : String) (roundTrip : Bool) : SpecOutput :=
  { status := LookupStatus.ok
    found := true
    matchedNodeIdx := nodeIdx
    matchedKind := node.kind
    matchedBoolVal := if node.kind == ValueKind.bool then node.boolVal else false
    matchedUintVal := if node.kind == ValueKind.uint then node.uintVal else 0
    matchedStrVal := if node.kind == ValueKind.str then node.strVal else ""
    parsedTokens := tokens
    escapedPointer := escaped
    roundTripOk := roundTrip }

def projectFailure (err : LookupError) (tokens : List String)
    (escaped : String) (roundTrip : Bool) : SpecOutput :=
  { status := errorToStatus err
    found := false
    matchedNodeIdx := 0
    matchedKind := ValueKind.null
    matchedBoolVal := false
    matchedUintVal := 0
    matchedStrVal := ""
    parsedTokens := tokens
    escapedPointer := escaped
    roundTripOk := roundTrip }

def evaluate (input : SpecInput) : SpecOutput :=
  let escaped := formatPointer input.rawTokens
  let roundTrip :=
    match parsePointer escaped with
    | Except.ok rt => rt == input.rawTokens
    | Except.error _ => false
  match parsePointer input.pointer with
  | Except.error err => projectFailure err [] escaped roundTrip
  | Except.ok tokens =>
      match lookupTokens input.nodes input.rootIdx tokens with
      | Except.error err => projectFailure err tokens escaped roundTrip
      | Except.ok (nodeIdx, node) => projectSuccess nodeIdx node tokens escaped roundTrip

private def validateNodeJson (idx : Nat) (j : Lean.Json) : Except String Unit := do
  let ctx := s!"nodes[{idx}]"
  OracleWire.checkExactKeys ctx
    ["kind", "boolVal", "uintVal", "strVal", "arrElems", "objEntries"] j
  OracleWire.requireStrField ctx "kind" j
  let uintJson ← OracleWire.getObjField ctx "uintVal" j
  let uintVal ← Lean.fromJson? (α := Nat) uintJson
  OracleWire.checkSafeNat s!"{ctx}.uintVal" uintVal
  let arrJson ← OracleWire.getObjField ctx "arrElems" j
  let arrItems ← OracleWire.getArrElems s!"{ctx}.arrElems" arrJson
  for (elemJson, elemIdx) in arrItems.zipIdx do
    let elemVal ← Lean.fromJson? (α := Nat) elemJson
    OracleWire.checkSafeNat s!"{ctx}.arrElems[{elemIdx}]" elemVal
  let objJson ← OracleWire.getObjField ctx "objEntries" j
  let objItems ← OracleWire.getArrElems s!"{ctx}.objEntries" objJson
  for (entryJson, entryIdx) in objItems.zipIdx do
    let entryCtx := s!"{ctx}.objEntries[{entryIdx}]"
    OracleWire.checkExactKeys entryCtx ["key", "nodeIdx"] entryJson
    let nodeIdxJson ← OracleWire.getObjField entryCtx "nodeIdx" entryJson
    let nodeIdx ← Lean.fromJson? (α := Nat) nodeIdxJson
    OracleWire.checkSafeNat s!"{entryCtx}.nodeIdx" nodeIdx

def evalWireJson (j : Lean.Json) : Except String Lean.Json := do
  OracleWire.checkExactKeys "payload" ["nodes", "rootIdx", "pointer", "rawTokens"] j
  let rootIdxJson ← OracleWire.getObjField "payload" "rootIdx" j
  let rootIdx ← Lean.fromJson? (α := Nat) rootIdxJson
  OracleWire.checkSafeNat "payload.rootIdx" rootIdx
  let nodesJson ← OracleWire.getObjField "payload" "nodes" j
  let nodeElems ← OracleWire.getArrElems "payload.nodes" nodesJson
  for (nodeJson, idx) in nodeElems.zipIdx do
    validateNodeJson idx nodeJson
  let rawTokensJson ← OracleWire.getObjField "payload" "rawTokens" j
  let _ ← OracleWire.getArrElems "payload.rawTokens" rawTokensJson
  let input ← Lean.fromJson? (α := SpecInput) j
  pure (Lean.toJson (evaluate input))

private def mkBool (b : Bool) : AstNode :=
  { kind := .bool, boolVal := b, uintVal := 0, strVal := "", arrElems := [], objEntries := [] }

private def mkUint (v : Nat) : AstNode :=
  { kind := .uint, boolVal := false, uintVal := v, strVal := "", arrElems := [], objEntries := [] }

private def mkStr (s : String) : AstNode :=
  { kind := .str, boolVal := false, uintVal := 0, strVal := s, arrElems := [], objEntries := [] }

private def mkArr (elems : List Nat) : AstNode :=
  { kind := .arr, boolVal := false, uintVal := 0, strVal := "", arrElems := elems, objEntries := [] }

private def mkObj (entries : List ObjEntry) : AstNode :=
  { kind := .obj, boolVal := false, uintVal := 0, strVal := "", arrElems := [], objEntries := entries }

example :
    evaluate
      { nodes :=
          [ mkObj [{ key := "a/b", nodeIdx := 1 }, { key := "m~n", nodeIdx := 2 }]
          , mkArr [3]
          , mkStr "tilde"
          , mkUint 42 ]
        rootIdx := 0
        pointer := "/a~1b/0"
        rawTokens := ["a/b", "m~n", "~1"] } =
      { status := LookupStatus.ok
        found := true
        matchedNodeIdx := 3
        matchedKind := ValueKind.uint
        matchedBoolVal := false
        matchedUintVal := 42
        matchedStrVal := ""
        parsedTokens := ["a/b", "0"]
        escapedPointer := "/a~1b/m~0n/~01"
        roundTripOk := true } := by
  decide

example :
    evaluate
      { nodes :=
          [ mkObj [{ key := "~1", nodeIdx := 1 }, { key := "", nodeIdx := 2 }]
          , mkBool true
          , mkStr "empty" ]
        rootIdx := 0
        pointer := "/~01"
        rawTokens := [""] } =
      { status := LookupStatus.ok
        found := true
        matchedNodeIdx := 1
        matchedKind := ValueKind.bool
        matchedBoolVal := true
        matchedUintVal := 0
        matchedStrVal := ""
        parsedTokens := ["~1"]
        escapedPointer := "/"
        roundTripOk := true } := by
  decide

example :
    evaluate
      { nodes := [mkArr [1], mkStr "item"]
        rootIdx := 0
        pointer := "/01"
        rawTokens := [] } =
      { status := LookupStatus.invalidIndex
        found := false
        matchedNodeIdx := 0
        matchedKind := ValueKind.null
        matchedBoolVal := false
        matchedUintVal := 0
        matchedStrVal := ""
        parsedTokens := ["01"]
        escapedPointer := ""
        roundTripOk := true } := by
  decide

example :
    evaluate
      { nodes := [mkArr [1], mkStr "item"]
        rootIdx := 0
        pointer := "/bad~2"
        rawTokens := ["x"] } =
      { status := LookupStatus.invalidEscape
        found := false
        matchedNodeIdx := 0
        matchedKind := ValueKind.null
        matchedBoolVal := false
        matchedUintVal := 0
        matchedStrVal := ""
        parsedTokens := []
        escapedPointer := "/x"
        roundTripOk := true } := by
  decide

private theorem unescapeChars_escapeChars (cs : List Char) :
    unescapeChars (escapeChars cs) = Except.ok cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
      by_cases h1 : c = '~'
      · subst h1
        simp [escapeChars, unescapeChars, ih]
      · by_cases h2 : c = '/'
        · subst h2
          simp [escapeChars, unescapeChars, ih]
        · simp [escapeChars, unescapeChars, h1, ih]

private theorem escapeChars_no_slash (cs : List Char) : '/' ∉ escapeChars cs := by
  induction cs with
  | nil => simp [escapeChars]
  | cons c rest ih =>
      by_cases h1 : c = '~'
      · subst h1
        simp [escapeChars, ih]
      · by_cases h2 : c = '/'
        · subst h2
          simp [escapeChars, ih]
        · simp [escapeChars, Ne.symm h2, ih]

private theorem splitSlashGo_append_no_slash (acc xs ys : List Char) (hno : '/' ∉ xs) :
    splitSlashGo acc (xs ++ ys) = splitSlashGo (xs.reverse ++ acc) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs' ih =>
      have hx : x ≠ '/' := fun h => hno (h ▸ List.mem_cons_self)
      have hxs : '/' ∉ xs' := fun h => hno (List.mem_cons_of_mem x h)
      simp [splitSlashGo, ih (x :: acc) hxs]

private theorem formatPointer_toList_cons (tok : String) (rest : List String) :
    (formatPointer (tok :: rest)).toList =
      '/' :: (escapeChars tok.toList ++ (formatPointer rest).toList) := by
  simp [formatPointer, escapeToken, String.toList_append, String.toList_ofList]

theorem escapeToken_unescapeToken_roundtrip (s : String) :
    unescapeToken (escapeToken s) = Except.ok s := by
  simp [unescapeToken, escapeToken, String.toList_ofList, unescapeChars_escapeChars, String.ofList_toList]

theorem formatPointer_parsePointer_roundtrip (tokens : List String) :
    parsePointer (formatPointer tokens) = Except.ok tokens := by
  induction tokens with
  | nil => rfl
  | cons tok rest ih =>
      rw [parsePointer, formatPointer_toList_cons]
      have htok : unescapeToken (String.ofList (escapeChars tok.toList)) = Except.ok tok := by
        simpa [escapeToken] using escapeToken_unescapeToken_roundtrip tok
      cases rest with
      | nil =>
          simp only [formatPointer, String.toList_empty, splitSlash]
          rw [splitSlashGo_append_no_slash [] (escapeChars tok.toList) [] (escapeChars_no_slash tok.toList)]
          simp [splitSlashGo, unescapeTokens, htok]
      | cons tok2 rest2 =>
          rw [formatPointer_toList_cons]
          simp only [splitSlash]
          rw [splitSlashGo_append_no_slash [] (escapeChars tok.toList) _ (escapeChars_no_slash tok.toList)]
          simp only [splitSlashGo, List.append_nil, List.reverse_reverse, unescapeTokens, htok]
          rw [parsePointer, formatPointer_toList_cons] at ih
          have ih' : unescapeTokens (splitSlash (escapeChars tok2.toList ++ (formatPointer rest2).toList)) =
              Except.ok (tok2 :: rest2) := ih
          change (match unescapeTokens (splitSlash (escapeChars tok2.toList ++ (formatPointer rest2).toList)) with
            | Except.error err => Except.error err
            | Except.ok us => Except.ok (tok :: us)) = Except.ok (tok :: tok2 :: rest2)
          rw [ih']

theorem evaluate_roundTripOk (input : SpecInput) :
    (evaluate input).roundTripOk = true := by
  dsimp only [evaluate]
  rw [formatPointer_parsePointer_roundtrip]
  have hbeq : (input.rawTokens == input.rawTokens) = true := beq_self_eq_true input.rawTokens
  simp only [hbeq]
  split
  · rfl
  · split <;> rfl

theorem parsePointer_empty :
    parsePointer "" = Except.ok [] := by
  rfl

theorem parsePointer_non_slash (c : Char) (cs : List Char) (hc : c ≠ '/') :
    parsePointer (String.ofList (c :: cs)) = Except.error LookupError.invalidPointer := by
  simp [parsePointer, String.toList_ofList, hc]

theorem unescapeToken_tilde_zero_one :
    unescapeToken "~01" = Except.ok "~1" := by
  rfl

theorem evaluate_empty_pointer_root (nodes : List AstNode) (rootIdx : Nat)
    (rawTokens : List String) (node : AstNode) (hget : nodes[rootIdx]? = some node) :
    let out := evaluate { nodes := nodes, rootIdx := rootIdx, pointer := "", rawTokens := rawTokens }
    out.status = LookupStatus.ok ∧
      out.found = true ∧
      out.matchedNodeIdx = rootIdx ∧
      out.matchedKind = node.kind ∧
      out.parsedTokens = [] := by
  simp [evaluate, parsePointer_empty, lookupTokens, hget, projectSuccess]

theorem evaluate_status_found_iff (input : SpecInput) :
    (evaluate input).found = true ↔ (evaluate input).status = LookupStatus.ok := by
  dsimp only [evaluate]
  cases parsePointer input.pointer with
  | error err => cases err <;> simp [projectFailure, errorToStatus]
  | ok tokens =>
      dsimp only
      cases lookupTokens input.nodes input.rootIdx tokens with
      | error err => cases err <;> simp [projectFailure, errorToStatus]
      | ok res => simp [projectSuccess]

theorem lookupTokens_scalar_mismatch (nodes : List AstNode) (idx : Nat) (node : AstNode)
    (tok : String) (rest : List String) (hget : nodes[idx]? = some node)
    (hscalar : node.kind = ValueKind.null ∨ node.kind = ValueKind.bool ∨
      node.kind = ValueKind.uint ∨ node.kind = ValueKind.str) :
    lookupTokens nodes idx (tok :: rest) = Except.error LookupError.typeMismatch := by
  rcases hscalar with h | h | h | h <;> simp [lookupTokens, hget, h]

/-- A readable pointer into a document whose start node does not exist is a dangling reference. -/
theorem evaluate_missing_root (input : SpecInput) (tokens : List String)
    (hparse : parsePointer input.pointer = Except.ok tokens)
    (hroot : input.nodes.length ≤ input.rootIdx) :
    (evaluate input).status = LookupStatus.danglingRef := by
  have hnone : input.nodes[input.rootIdx]? = none := List.getElem?_eq_none hroot
  cases tokens <;> simp [evaluate, hparse, lookupTokens, hnone, projectFailure, errorToStatus]

/-- Only the value field that belongs to the matched kind can hold something. -/
theorem evaluate_other_values_empty (input : SpecInput) :
    ((evaluate input).matchedKind ≠ ValueKind.bool → (evaluate input).matchedBoolVal = false) ∧
      ((evaluate input).matchedKind ≠ ValueKind.uint → (evaluate input).matchedUintVal = 0) ∧
      ((evaluate input).matchedKind ≠ ValueKind.str → (evaluate input).matchedStrVal = "") := by
  dsimp only [evaluate]
  cases parsePointer input.pointer with
  | error err => simp [projectFailure]
  | ok tokens =>
      dsimp only
      cases lookupTokens input.nodes input.rootIdx tokens with
      | error err => simp [projectFailure]
      | ok res => simp +contextual [projectSuccess]

/-- An index after the last element of an array is out of bounds. -/
theorem evaluate_index_after_the_end (input : SpecInput) (token : String) (node : AstNode)
    (index : Nat) (hparse : parsePointer input.pointer = Except.ok [token])
    (hroot : input.nodes[input.rootIdx]? = some node) (harr : node.kind = ValueKind.arr)
    (hindex : parseArrayIndex token = Except.ok index) (hend : node.arrElems.length ≤ index) :
    (evaluate input).status = LookupStatus.outOfBounds := by
  have hnone : node.arrElems[index]? = none := List.getElem?_eq_none hend
  simp [evaluate, hparse, lookupTokens, hroot, harr, hindex, hnone, projectFailure, errorToStatus]

private theorem lookupTokens_node (nodes : List AstNode) (idx : Nat) (tokens : List String)
    (res : Nat × AstNode) (h : lookupTokens nodes idx tokens = Except.ok res) :
    nodes[res.1]? = some res.2 := by
  induction tokens generalizing idx with
  | nil =>
      simp only [lookupTokens] at h
      split at h
      · simp at h
      · rename_i node hnode
        simp only [Except.ok.injEq] at h
        subst h
        exact hnode
  | cons tok rest ih =>
      simp only [lookupTokens] at h
      repeat' split at h
      all_goals first
        | exact ih _ h
        | simp at h

/-- A lookup that finds a node shows its kind, and the value that belongs to this kind. -/
theorem evaluate_found_value (input : SpecInput) (node : AstNode)
    (hfound : (evaluate input).found = true)
    (hnode : input.nodes[(evaluate input).matchedNodeIdx]? = some node) :
    (evaluate input).matchedKind = node.kind ∧
      (node.kind = ValueKind.bool → (evaluate input).matchedBoolVal = node.boolVal) ∧
      (node.kind = ValueKind.uint → (evaluate input).matchedUintVal = node.uintVal) ∧
      (node.kind = ValueKind.str → (evaluate input).matchedStrVal = node.strVal) := by
  dsimp only [evaluate] at hfound hnode ⊢
  cases hp : parsePointer input.pointer with
  | error err => simp [hp, projectFailure] at hfound
  | ok tokens =>
      cases hl : lookupTokens input.nodes input.rootIdx tokens with
      | error err => simp [hp, hl, projectFailure] at hfound
      | ok res =>
          have hres := lookupTokens_node _ _ _ _ hl
          simp only [hp, hl, projectSuccess] at hnode ⊢
          rw [hres, Option.some.injEq] at hnode
          subst hnode
          simp +contextual

end Specs.JsonPointer
