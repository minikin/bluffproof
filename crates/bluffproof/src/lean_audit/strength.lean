/-! The strength score. It gives the model one fault at a time and finds out whether the inputs that
the suites compared would notice it: whether the model with the fault gives another answer to one of
them. An implementation with that mistake would then have failed its suite.

It runs in a process of its own after every check of `verify` has passed. Loading the extensions of a
module can run code of that module, so `refuseCode` first looks for an entry that the main audit
would have refused.

The program copies the definitions between the decoder and the change, lets the kernel check their
types, compiles the copies and runs them. The limits count steps and calls, not time, so the same
inputs give the same score. A loop that no step counter sees, a full stack or a full memory ends or
stalls the process. The caller then starts it again behind that fault. So each record is printed as
soon as it is known. -/

open Lean Meta

namespace Strength

/-! ## The input -/

structure Compared where
  input : Json
  /-- The answer of the oracle, as Lean prints it. -/
  answer : String
  /-- The suites that compared the input, one bit for each. -/
  suites : Nat
  /-- Whether every run compares it, and not only this one. -/
  everyRun : Bool

structure Spec where
  /-- Its position in the caller's list. -/
  id : Nat
  module : Name
  suites : Nat
  /-- Whether `compared` holds every input there is. -/
  complete : Bool
  /-- Where to go on after a restart: the fault, and the entry of `numberLimits`. -/
  nextFault : Nat
  nextLimit : Nat
  /-- The shortest inputs first, because they explain a fault best. -/
  compared : Array Compared

private def readCompared (json : Json) : Except String Compared := return {
  input := ← json.getObjVal? "input"
  answer := (← json.getObjVal? "answer").compress
  suites := ← (← json.getObjVal? "suites").getNat?
  everyRun := ← (← json.getObjVal? "everyRun").getBool? }

private def readSpec (json : Json) : Except String Spec := do
  let nat (field : String) := do (← json.getObjVal? field).getNat?
  return {
    id := ← nat "id"
    module := (← (← json.getObjVal? "module").getStr?).toName
    suites := ← nat "suites"
    complete := ← (← json.getObjVal? "complete").getBool?
    nextFault := ← nat "nextFault"
    nextLimit := ← nat "nextLimit"
    compared := ← (← (← json.getObjVal? "compared").getArr?).mapM readCompared }

/-! ## Limits -/

/-- More faults than this are thinned out evenly. -/
private def maxFaults : Nat := 100
/-- Steps of recursive functions in one call of the model. Memory it asks for counts too. -/
private def maxSteps : Nat := 100000
/-- Tries to find an input that notices a fault: shared by all faults, and for one condition. -/
private def maxVariations : Nat := 400
private def maxSearch : Nat := 400
/-- Each call that runs out of steps keeps its thread and memory until the process ends. -/
private def maxStopped : Nat := 12
/-- The largest number to try. The first that the model itself can handle counts. -/
private def numberLimits : Array Nat := #[9007199254740991, 2 ^ 32, 2 ^ 20, 2 ^ 14, 2 ^ 10, 2 ^ 7]

/-! ## Code of the project -/

/-- Fails when a module of the project holds an extension entry that is not plain data, such as an
initializer. `modules` are read as data, before anything loads them. -/
private partial def refuseCode (toolchainLib : System.FilePath) (modules : Array Name) : IO Unit := do
  let plain := [``Lean.Elab.Term.elabAsElim, ``Lean.Compiler.implementedByAttr]
  let mut pending := modules
  let mut seen : NameSet := {}
  while let some module := pending.back? do
    pending := pending.pop
    if seen.contains module then continue
    seen := seen.insert module
    if (← SearchPath.findModuleWithExt [toolchainLib] "olean" module).isSome then continue
    let (data, _) ← readModuleData (← findOLean module)
    for (extension, entries) in data.entries do
      if entries.size > 0 && !plain.contains extension && !dataExtensions.contains (toString extension) then
        throw <| IO.userError s!"the compiled module {module} holds an entry for {extension}, which can run code"
    pending := pending ++ data.imports.map (·.module)

/-! ## Copies of the definitions -/

/-- The definition that the compiler runs for `name`, and its body. Lean compiles a recursive
definition from `name._unsafe_rec`. -/
private def bodyOf (env : Environment) (name : Name) : Option (ConstantInfo × Expr) := do
  let info ← env.find? (Compiler.mkUnsafeRecName name) <|> env.find? name
  match info with
  | .defnInfo definition => return (info, definition.value)
  | .opaqueInfo definition => return (info, definition.value)
  | _ => none

private def sourceName (name : Name) : Name := (Compiler.isUnsafeRecName? name).getD name

/-- What the decoder runs of the project. -/
structure Model where
  wire : Name
  evaluate : Name
  /-- The definitions that `evaluate` reaches, itself included. -/
  definitions : Array Name
  /-- `definitions`, and those between the decoder and `evaluate`. -/
  copied : Array Name
  calls : Std.HashMap Name (Array Name)

private def readModel (env : Environment) (isProject : Name → Bool) (module : Name) : MetaM Model := do
  let isCopied (name : Name) : MetaM Bool := do
    unless isProject name && (env.find? name matches some (.defnInfo _)) do return false
    return !isInstanceCore env name && !env.isProjectionFn name && !isMatcherCore env name
      && !(privateToUserName name).isInternalDetail
  let reach (root : Name) (calls : Std.HashMap Name (Array Name)) := do
    let mut calls := calls
    let mut pending := #[root]
    let mut found := #[]
    while let some name := pending.back? do
      pending := pending.pop
      if found.contains name then continue
      let some (_, body) := bodyOf env name | continue
      found := found.push name
      let used ← (body.getUsedConstants.map sourceName).filterM isCopied
      calls := calls.insert name used
      pending := pending ++ used
    return (found, calls)
  let wire := module ++ `evalWireJson
  let evaluate := module ++ `evaluate
  for name in [wire, evaluate] do
    unless env.contains name do throwError "{name} does not exist"
  let decoder ← mkArrow (mkConst ``Json) (mkApp2 (mkConst ``Except [0, 0]) (mkConst ``String) (mkConst ``Json))
  unless ← isDefEq (← inferType (mkConst wire)) decoder do throwError "{wire} has another type than expected"
  let (definitions, calls) ← reach evaluate {}
  let (all, calls) ← reach wire calls
  unless all.contains evaluate do throwError "{wire} does not call {evaluate} in a way that can be followed"
  return { wire, evaluate, definitions, copied := all, calls }

/-- The copied definitions through which a call of `root` reaches `site`. -/
private def Model.pathTo (model : Model) (site : Name) : Array Name := Id.run do
  let mut path := #[site]
  repeat
    let more := model.copied.filter fun name =>
      !path.contains name && (model.calls.getD name #[]).any path.contains
    if more.isEmpty then return path
    path := path ++ more
  return path

private def stepName : Name := `Strength.step
private def copyName (tag : String) (name : Name) : Name :=
  .str (.str `Strength tag) ("_".intercalate (name.components.map toString))

/-- Every copy of a recursive function calls this first. After `maxSteps` it raises a flag and stops
its thread, so that a loop neither runs on nor fills the stack. The flag is in the one mutable place
of the toolchain that this program and the code it compiles both see. The model cannot reach it,
because it is a pure function. -/
private def stepSource := s!"
@[noinline, never_extract] unsafe def {stepName} \{α : Type} (x : α) : Nat := unsafeBaseIO do
  IO.addHeartbeats 1000
  if (← IO.getNumHeartbeats) > {maxSteps * 1000} then
    IO.stdGenRef.set ⟨424242, 1⟩
    repeat IO.sleep 4000000
  return 0
"

private def outOfSteps : BaseIO Bool := return (← IO.stdGenRef.get).s1 == 424242

private def withSteps (env : Environment) : IO Environment := do
  let context := Parser.mkInputContext stepSource "<strength>"
  let state ← Elab.IO.processCommands context {} (Elab.Command.mkState env {} {})
  if state.commandState.messages.hasErrors then throw <| IO.userError "the step counter does not compile"
  return state.commandState.env

/-- `body` that counts a step for each call: `fun xs => if step x = 0 then body else self xs`. -/
private def countSteps (self body : Expr) : MetaM Expr :=
  lambdaTelescope body fun params result => do
    for param in params do
      let type ← inferType param
      if ← isProp type <||> isTypeFormerType type then continue
      unless (← whnf (← inferType type)) == .sort .one do continue
      let counted ← mkEq (mkApp2 (mkConst stepName) type param) (mkNatLit 0)
      let result ← mkAppOptM ``ite #[← inferType result, counted, none, result, mkAppN self params]
      return ← mkLambdaFVars params result
    return body

/-- Groups definitions that call each other. One declaration must hold the whole group, and no more
than that, because all its parts share their universe parameters. -/
private def recursiveGroups (definitions : Array DefinitionVal) : Array (Array DefinitionVal) := Id.run do
  let calls := definitions.map fun definition =>
    let used := definition.value.getUsedConstants
    (Array.range definitions.size).filter fun index => used.contains definitions[index]!.name
  let reach (start : Nat) : Array Nat := Id.run do
    let mut seen := #[]
    let mut pending := calls[start]!
    while let some next := pending.back? do
      pending := pending.pop
      if seen.contains next then continue
      seen := seen.push next
      pending := pending ++ calls[next]!
    return seen
  let reached := (Array.range definitions.size).map reach
  let mut groups : Array (Array Nat) := #[]
  for index in [0:definitions.size] do
    let sameGroup (other : Nat) := other == index || (reached[index]!.contains other && reached[other]!.contains index)
    unless groups.any (·.contains index) do
      groups := groups.push ((Array.range definitions.size).filter sameGroup)
  -- A definition comes after those it calls, which reach fewer than it does.
  let order := groups.qsort fun a b =>
    let size (group : Array Nat) := (reached[group[0]!]!.filter (!group.contains ·)).size
    size a < size b || (size a == size b && a[0]! < b[0]!)
  return order.map (·.map (definitions[·]!))

/-- Adds and compiles copies of `names`. `change?` gives one of them another body. A call of a
definition outside `names` goes to its copy in `base`. -/
private def addCopies (source : Environment) (tag : String) (names base : Array Name)
    (change? : Option (Name × Expr)) : MetaM Unit := do
  let toCopies (term : Expr) := term.replace fun
    | .const name levels =>
      let name := sourceName name
      if names.contains name then some (.const (copyName tag name) levels)
      else if base.contains name then some (.const (copyName "base" name) levels)
      else none
    | _ => none
  let definitions ← names.mapM fun name => do
    let some (info, body) := bodyOf source name | throwError "{name} has no body"
    let body := match change? with
      | some (site, changed) => if site == name then changed else body
      | none => body
    let isRecursive := source.contains (Compiler.mkUnsafeRecName name)
    let self := .const name (info.levelParams.map .param)
    let body ← if isRecursive then countSteps self body else pure body
    return { name := copyName tag name, levelParams := info.levelParams, type := toCopies info.type,
             value := toCopies body, hints := .opaque, safety := .unsafe : DefinitionVal }
  for group in recursiveGroups definitions do
    let all := (group.map (·.name)).toList
    addDecl (.mutualDefnDecl (group.toList.map ({ · with all })))
  compileDecls (names.map (copyName tag))

/-! ## Running a copy -/

/-- Stands for a value of any type. Lean stores both cases of this one as it stores all values. -/
private abbrev Value := Option Nat
private abbrev Wire := Json → Except String Json
private abbrev Decoder := (Value → Value) → Wire

private structure Runnable where
  run : Wire
  /-- The decoder and the copy of `evaluate`, when the decoder takes one. -/
  parts? : Option (Decoder × (Value → Value))

private def isRejection (answer : String) : Bool := answer.startsWith "{\"error\":"

/-- The answer of a copy. The step counter starts again with each call. -/
@[noinline] private def answer (run : Wire) (input : Json) : BaseIO String := do
  IO.setNumHeartbeats 0
  return match run input with
    | .ok output => output.compress
    | .error message => (Json.mkObj [("error", toJson message)]).compress

/-- An input with the model's answer. -/
private structure Probe where
  input : Json
  expected : String
  /-- The value that the decoder gave to `evaluate`, and what `evaluate` returned. -/
  call? : Option (Value × Value)

/-- Runs the unchanged model and notes the call of `evaluate`. -/
private unsafe def probe (model : Runnable) (input : Json) : BaseIO Probe := do
  let some (decoder, evaluate) := model.parts?
    | return { input, expected := ← answer model.run input, call? := none }
  let calls ← IO.mkRef #[]
  let noted (value : Value) : Value := unsafeBaseIO do
    let result := evaluate value
    calls.modify (·.push (value, result))
    return result
  let expected ← answer (decoder noted) input
  let calls ← calls.get
  return { input, expected, call? := if calls.size == 1 then calls[0]? else none }

/-- Whether two values are the same in memory. Sharing gives equal parts one address, so `true` is
certain. `false` is not, for example for functions. -/
private unsafe def isSame (a b : Value) : Bool :=
  let (a, b) := ShareCommon.shareCommon' (a, b)
  ptrAddrUnsafe a == ptrAddrUnsafe b

@[noinline] private unsafe def returnsSame (evaluate : Value → Value) (argument result : Value) : BaseIO Bool := do
  IO.setNumHeartbeats 0
  return isSame (evaluate argument) result

/-- The answer of a changed model when it differs. The decoder takes most of the time. It is a pure
function, so it gives the same answer when `evaluate` returns the same value. -/
private unsafe def otherAnswer? (changed : Runnable) (probe : Probe) : BaseIO (Option String) := do
  if let (some (argument, result), some (_, evaluate)) := (probe.call?, changed.parts?) then
    if ← returnsSame evaluate argument result then return none
  let actual ← answer changed.run probe.input
  return if actual == probe.expected then none else some actual

/-- Runs `action` in a thread of its own, which can be left behind. `none` when it ran out of
steps. -/
private def withinSteps (action : IO α) : IO (Option α) := do
  IO.stdGenRef.set ⟨1, 1⟩
  let task ← IO.asTask (prio := .dedicated) action
  let mut polls := 0
  while !(← IO.hasFinished task) do
    if ← outOfSteps then return none
    polls := polls + 1
    if polls > 200 then IO.sleep 1
  return some (← IO.ofExcept (← IO.wait task))

/-- Everything that is the same for all faults of a spec. -/
private structure Prepared where
  /-- The project and the step counter. -/
  source : Environment
  /-- `source` with the decoder and the unchanged copies. -/
  env : Environment
  model : Model
  /-- Whether the decoder takes the model as an argument, so that a fault needs no copy of it. -/
  decoder? : Option Name

private def inEnvironment (env : Environment) (action : MetaM α) : IO (Except String (α × Environment)) := do
  let context : Core.Context := {
    fileName := "<strength>", fileMap := default, maxRecDepth := 4000
    maxHeartbeats := 20000 * 1000, initHeartbeats := ← IO.getNumHeartbeats }
  match ← (action.run'.run context { env }).toBaseIO with
  | .ok (result, state) => return .ok (result, state.env)
  | .error error => return .error (← error.toMessageData.toString)

/-- The decoder with `evaluate` as its argument. -/
private def addDecoder (source : Environment) (model : Model) : MetaM Name := do
  let some (info, body) := bodyOf source model.wire | throwError "{model.wire} has no body"
  let some evaluate := source.find? model.evaluate | throwError "{model.evaluate} does not exist"
  unless body.getUsedConstants.contains model.evaluate && evaluate.levelParams.isEmpty do
    throwError "{model.wire} does not call {model.evaluate} itself"
  let value ← withLocalDeclD `evaluate evaluate.type fun param =>
    mkLambdaFVars #[param] <| body.replace fun term =>
      if term.isConstOf model.evaluate then some param else none
  let name := `Strength.decoder
  addDecl <| .defnDecl { name, levelParams := [], type := .forallE `evaluate evaluate.type info.type .default,
                         value, hints := .opaque, safety := .unsafe }
  compileDecls #[name]
  return name

private def Prepared.names (prepared : Prepared) (site? : Option Name) : Array Name :=
  let names := match site? with
    | some site => prepared.model.pathTo site
    | none => prepared.model.copied
  if prepared.decoder?.isSome then names.filter prepared.model.definitions.contains else names

/-- Compiles the model with a change, or without one. -/
private unsafe def Prepared.compile (prepared : Prepared) (tag : String) (change? : Option (Name × Expr)) :
    IO (Except String (Runnable × Environment)) := do
  let { source, env, model, decoder? } := prepared
  let names := prepared.names (change?.map (·.1))
  let base := if change?.isSome then prepared.names none else #[]
  match ← inEnvironment env (addCopies source tag names base change?) with
  | .error error => return .error error
  | .ok (_, env) => return do
    match decoder? with
    | none => return ({ run := ← env.evalConst Wire {} (copyName tag model.wire), parts? := none }, env)
    | some decoder =>
      let decoder ← env.evalConst Decoder {} decoder
      let evaluate ← env.evalConst (Value → Value) {} (copyName tag model.evaluate)
      return ({ run := decoder evaluate, parts? := some (decoder, evaluate) }, env)

private def prepare (env : Environment) (isProject : Name → Bool) (module : Name) :
    IO (Except String Prepared) := do
  match ← inEnvironment env (readModel env isProject module) with
  | .error error => return .error error
  | .ok (model, _) => match ← inEnvironment env (addDecoder env model) with
    | .ok (decoder, withDecoder) => return .ok { source := env, env := withDecoder, model, decoder? := some decoder }
    | .error _ => return .ok { source := env, env, model, decoder? := none }

/-! ## Inputs to try -/

private abbrev Path := List (String ⊕ Nat)

/-- Every value in `json` with its path. -/
private partial def places (json : Json) : List (Path × Json) :=
  let inside := match json with
    | .obj fields => fields.toList.flatMap fun (key, value) => (places value).map fun (path, value) => (.inl key :: path, value)
    | .arr values => values.toList.zipIdx.flatMap fun (value, index) => (places value).map fun (path, value) => (.inr index :: path, value)
    | _ => []
  ([], json) :: inside

private partial def replaceAt (json : Json) (path : Path) (value : Json) : Json :=
  match path, json with
  | [], _ => value
  | .inl key :: path, .obj fields => .obj (fields.insert key (replaceAt (fields.getD key .null) path value))
  | .inr index :: path, .arr values => .arr (values.modify index (replaceAt · path value))
  | _, json => json

/-- The same for each element of an array. -/
private def Path.field (path : Path) : String :=
  "/".intercalate (path.map fun | .inl key => key | .inr _ => "*")

private def number? : Json → Option Int
  | .num ⟨value, 0⟩ => some value
  | _ => none

/-- The numbers and texts in the compiled model and its decoder. -/
private def literals (model : Model) (env : Environment) : Array Int × Array String := Id.run do
  let mut numbers := #[]
  let mut texts := #[]
  for name in model.copied do
    let some (_, body) := bodyOf env name | continue
    let mut pending := #[body]
    while let some term := pending.back? do
      pending := pending.pop
      match term with
      | .lit (.natVal value) => numbers := numbers.push (Int.ofNat value)
      | .lit (.strVal text) => texts := texts.push text
      | .app function arg => pending := pending ++ #[arg, function]
      | .lam _ _ body _ | .mdata _ body | .proj _ _ body => pending := pending.push body
      | .letE _ _ value body _ => pending := pending ++ #[body, value]
      | _ => pure ()
  return (numbers.toList.eraseDups.toArray.extract 0 16, texts.toList.eraseDups.toArray.extract 0 24)

private structure Pool where
  numbers : Array Int
  texts : Array String
  /-- Some of the values that each field has in the compared inputs. -/
  seen : Std.HashMap String (Array Json)
  limit : Nat

private def Pool.add (pool : Pool) (input : Json) : Pool :=
  { pool with seen := (places input).foldl (init := pool.seen) fun seen (path, value) =>
      let known := seen.getD path.field #[]
      if known.size < 8 && !known.contains value then seen.insert path.field (known.push value) else seen }

/-- Other values for the place `path` of `input`, the likely ones first. -/
private def Pool.values (pool : Pool) (input : Json) (path : Path) (value : Json) : List Json :=
  let seen := (pool.seen.getD path.field #[]).toList
  let other : List Json := match value with
    | .num _ =>
      let here := (places input).filterMap fun (_, value) => number? value
      let near : List Int := (here ++ pool.numbers.toList).flatMap fun n => [n, n + 1, n - 1]
      ((near ++ [0, 1]).filter fun (n : Int) => n.natAbs ≤ pool.limit).map (toJson ·)
    | .bool value => [.bool !value]
    | .str text => ("" :: (text ++ "x") :: pool.texts.toList).map .str
    | .arr values =>
      let elements := (pool.seen.getD (path.field ++ (if path.isEmpty then "*" else "/*")) #[]).toList.take 3
      [.arr #[], .arr values.pop, .arr (values.extract 1), .arr values.reverse]
        ++ (elements ++ values.back?.toList).map (.arr <| values.push ·)
    | _ => []
  (seen ++ other).eraseDups.filter (· != value)

/-- Changes of single values in the compared inputs, with the model's answers. All faults share
them. They come from many inputs, so that one with many fields does not use up the limit. -/
private unsafe def findVariations (model : Runnable) (pool : Pool) (inputs : Array Json) : IO (Array Probe) := do
  let mut found := #[]
  let mut calls := 0
  let mut seen : Std.HashSet String := .ofArray (inputs.map (·.compress))
  for input in inputs.extract 0 40 do
    let changes := (places input).flatMap fun (path, value) =>
      ((pool.values input path value).take 24).map (replaceAt input path)
    -- Every place gets its turn before the limit for one input.
    let stride := changes.length / 80 + 1
    for (changed, index) in changes.zipIdx do
      if index % stride != 0 then continue
      if found.size ≥ maxVariations || calls ≥ 4 * maxVariations then return found
      let text := changed.compress
      if seen.contains text then continue
      seen := seen.insert text
      calls := calls + 1
      let probe ← probe model changed
      unless isRejection probe.expected do found := found.push probe
  return found

/-- An input that notices a fault, with both answers. -/
private structure Witness where
  input : Json
  expected : String
  actual : String

private def tryInput (model changed : Json → BaseIO String) (input : Json) : BaseIO (Option Witness) := do
  let expected ← model input
  if isRejection expected then return none
  let actual ← changed input
  return if actual == expected then none else some { input, expected, actual }

/-- Looks for the value of a number at which a condition starts to hold, and tries the values on both
sides. `forced` is the model with the condition always true: where it gives the same answer as the
model, the condition may hold. This finds a limit through any arithmetic that keeps the order. -/
private def searchLimit (model changed forced : Json → BaseIO String) (limit : Nat) (inputs : Array Json) :
    IO (Option Witness) := do
  let mut calls := 0
  for input in inputs.extract 0 8 do
    for (path, value) in places input do
      let some value := number? value | continue
      if calls > maxSearch then return none
      let put (n : Int) := replaceAt input path (toJson n)
      let holds (n : Int) : BaseIO Bool := return (← forced (put n)) == (← model (put n))
      let signed := !isRejection (← model (put (-1)))
      let points : Array Int := (if signed then #[-Int.ofNat limit] else #[]) ++ #[0, value, max value limit]
      let points := points.qsort (· < ·)
      for index in [1:points.size] do
        let mut low := points[index - 1]!
        let mut high := points[index]!
        let first ← holds low
        if first == (← holds high) then continue
        while high - low > 1 do
          let middle := (low + high) / 2
          calls := calls + 2
          if (← holds middle) == first then low := middle else high := middle
        for n in [low, high] do
          if let some witness ← tryInput model changed (put n) then return some witness
  return none

/-! ## The score -/

private inductive Status where
  /-- The kernel rejects the change, so nobody can make this mistake. -/
  | impossible
  /-- The suites that notice the fault, those that do so in every run, whether every run finds an
  input that shows it, and such an input. -/
  | found (noticed everyRun : Nat) (repeatable : Bool) (witness : Witness)
  /-- The fault is not one: no input that exists changes the answer. -/
  | harmless
  | undecided (reason : String)

private def print (kind : String) (fields : List (String × Json)) : IO Unit := do
  emit kind fields
  (← IO.getStdout).flush

/-- `term` as in the source: without the names of copies and what Lean puts around a condition. -/
private def shown (term : Expr) : MetaM String := do
  let term := term.replace fun
    | .const name levels => (Compiler.isUnsafeRecName? name).map (.const · levels)
    | _ => none
  let term := Expr.replace (e := term) fun term => match term.getAppFnArgs with
    | (``Eq, #[_, value, .const ``Bool.true _]) => some value
    | (``Decidable.decide, #[condition, _]) => some condition
    | _ => none
  -- A dagger marks a name that the source does not have.
  return ((← ppExpr term).pretty (width := 1000000)).replace "✝" ""

/-- The texts that describe a fault, with names as in `space`. -/
private def describe (space : Name) (fault : Fault) : MetaM (List (String × Json)) :=
  withTheReader Core.Context ({ · with currNamespace := space }) <| withLCtx fault.lctx fault.insts do
    let mut before ← shown fault.before
    let mut after ← shown fault.after
    if let some (wholeBefore, wholeAfter) := fault.around? then
      let (wholeBefore, wholeAfter) := (← shown wholeBefore, ← shown wholeAfter)
      if [wholeBefore, wholeAfter].all fun text => text.length ≤ 80 && !text.contains '\n' then
        (before, after) := (wholeBefore, wholeAfter)
    let change := match fault.kind with
      | .replaced => "replaced"
      | .alwaysTrue => "alwaysTrue"
      | .alwaysFalse => "alwaysFalse"
      | .noUpdate => "noUpdate"
      | .wrongCase .. => "wrongCase"
    let cases := match fault.kind with
      | .wrongCase number count => [("case", toJson number), ("cases", toJson count)]
      | _ => []
    let subject ← fault.subject?.mapM shown
    return [("change", .str change), ("before", .str before), ("after", .str after),
      ("subject", toJson (subject.getD fault.field))] ++ cases

private unsafe structure Scoring where
  spec : Spec
  prepared : Prepared
  model : Runnable
  /-- The compared inputs that every run has, or all of them when nobody knows which those are. -/
  fixed : Array (Compared × Probe)
  rest : Array (Compared × Probe)
  /-- The inputs of `fixed`. -/
  inputs : Array Json
  limit : Nat
  variations : IO.Ref (Option (Array Probe))

private unsafe def Scoring.sharedVariations (scoring : Scoring) : IO (Array Probe) := do
  if let some found ← scoring.variations.get then return found
  let (numbers, texts) := literals scoring.prepared.model scoring.prepared.source
  let pool := scoring.inputs.foldl Pool.add { numbers, texts, seen := {}, limit := scoring.limit }
  let found ← findVariations scoring.model pool scoring.inputs
  scoring.variations.set (some found)
  return found

/-- The suites whose inputs notice the fault, and the first input that does. `noticed` are those that
are known already. -/
private unsafe def scan (all noticed : Nat) (changed : Runnable) (inputs : Array (Compared × Probe)) :
    BaseIO (Nat × Option Witness) := do
  let mut noticed := noticed
  let mut witness? := none
  for (compared, probe) in inputs do
    if noticed == all then break
    if compared.suites &&& noticed == compared.suites then continue
    let some actual ← otherAnswer? changed probe | continue
    noticed := noticed ||| compared.suites
    if witness?.isNone then witness? := some { input := probe.input, expected := probe.expected, actual }
  return (noticed, witness?)

/-- Looks for an input that no suite compared. -/
private unsafe def Scoring.search (scoring : Scoring) (changed : Runnable) (forced? : Option Runnable) :
    IO (Option Witness) := do
  for probe in ← scoring.sharedVariations do
    if let some actual ← otherAnswer? changed probe then
      return some { input := probe.input, expected := probe.expected, actual }
  let some forced := forced? | return none
  searchLimit (answer scoring.model.run) (answer changed.run) (answer forced.run) scoring.limit scoring.inputs

/-- Runs the model with a fault on the compared inputs, and looks for another input. What every run
does comes first, so that the inputs of this run alone cannot change its result. `partly` gets that
result before the others are tried. -/
private unsafe def Scoring.judge (scoring : Scoring) (changed : Runnable) (forced? : Option Runnable)
    (partly : Status → IO Unit) : IO Status := do
  let all := 2 ^ scoring.spec.suites - 1
  let undecided := Status.undecided "didNotFinish"
  let first ← withinSteps do
    let (noticed, witness?) ← scan all 0 changed scoring.fixed
    if let some witness := witness? then return Status.found noticed noticed true witness
    if scoring.spec.complete then return .harmless
    let some witness ← scoring.search changed forced? | return .undecided "noInput"
    return .found 0 0 true witness
  let some first := first | return undecided
  if scoring.rest.isEmpty then return first
  let (noticed, repeatable, witness?) := match first with
    | .found noticed _ _ witness => (noticed, true, some witness)
    | _ => (0, false, none)
  if noticed == all then return first
  if repeatable then partly first
  let some (other, found?) ← withinSteps <| scan all noticed changed scoring.rest
    | return if repeatable then first else undecided
  match witness? <|> found? with
  | some witness => return .found other noticed repeatable witness
  | none => return first

/-- The largest number that the model handles for one of the shortest inputs. The caller goes on with
the next one when a number stalls the process. -/
private unsafe def findLimit (spec : Spec) (model : Runnable) (inputs : Array Json) : IO (Option Nat) := do
  for index in [spec.nextLimit:numberLimits.size] do
    let limit := numberLimits[index]!
    print "limit" [("spec", spec.id), ("index", index)]
    let handled ← withinSteps do
      for input in inputs.extract 0 3 do
        for (path, value) in places input do
          if (number? value).isSome then discard <| answer model.run (replaceAt input path (toJson limit))
    if handled.isSome then return some limit
  return none

/-- Says which fault comes next, so that the caller can name it if it ends the process. -/
private def printFault (spec : Spec) (env : Environment) (index : Nat) (site : Name) (fault : Fault) : IO Unit := do
  let texts := match ← inEnvironment env (describe spec.module fault) with
    | .ok (texts, _) => texts
    | .error _ => []
  let range? := (declRangeExt.find? (level := .server) env site).map (·.range)
  let lines := range?.map fun range => #[range.pos.line, range.endPos.line]
  let module := (env.getModuleIdxFor? site).map fun index => env.header.moduleNames[index.toNat]!
  print "fault" <| [("spec", toJson spec.id), ("index", toJson index), ("module", jsonName (module.getD spec.module)),
    ("definition", jsonName (privateToUserName site)), ("lines", toJson lines)] ++ texts

private def printStatus (kind : String) (spec : Spec) (index : Nat) (status : Status) : IO Unit := do
  let parsed (text : String) := (Json.parse text).toOption.getD (.str text)
  let status := match status with
    | .impossible => [("status", .str "impossible")]
    | .harmless => [("status", .str "harmless")]
    | .undecided reason => [("status", .str "undecided"), ("reason", .str reason)]
    | .found noticed everyRun repeatable witness => [("status", .str "found"), ("noticed", toJson noticed),
      ("everyRun", toJson everyRun), ("repeatable", toJson repeatable), ("input", witness.input),
      ("model", parsed witness.expected), ("fault", parsed witness.actual)]
  print kind <| [("spec", toJson spec.id), ("index", toJson index)] ++ status

/-- The faults of the model, without those that change nothing and those that say the same. -/
private def listFaults (prepared : Prepared) : IO (Except String (Array (Name × Fault × Expr))) := do
  let { source, model, .. } := prepared
  let mut found := #[]
  for site in model.definitions do
    let some (_, body) := bodyOf source site | continue
    match ← inEnvironment source (faultsIn body) with
    | .error error => return .error s!"cannot read {site}: {error}"
    | .ok (faults, _) =>
      let mut seen : Std.HashSet Expr := .ofArray #[body]
      for (fault, term) in faults do
        if seen.contains term then continue
        seen := seen.insert term
        found := found.push (site, fault, term)
  return .ok found

private def isIllTyped (error : String) : Bool := (error.splitOn "(kernel)").length > 1

/-- Checks that the copies compute what the oracle does. Without that a score would mean nothing. -/
private unsafe def checkCopies (spec : Spec) (model : Runnable) : IO (Except String (Array Probe)) := do
  let checked ← withinSteps do
    let mut probes := #[]
    for compared in spec.compared do
      let probe ← probe model compared.input
      -- One number can be printed in several ways.
      let same := probe.expected == compared.answer ||
        (Json.parse probe.expected).toOption.any (·.compress == compared.answer)
      unless same do
        return .error s!"a copy of the model and the oracle answer the input {compared.input.compress} differently"
      probes := probes.push probe
    return .ok probes
  return checked.getD (.error "the model takes too many steps for one of the compared inputs")

/-- Scores one spec. Returns how many calls ran out of steps. -/
private unsafe def score (env : Environment) (isProject : Name → Bool) (spec : Spec) (stopped : Nat) : IO Nat := do
  print "start" [("spec", spec.id)]
  let unavailable (reason : String) := do
    print "unavailable" [("spec", spec.id), ("reason", .str reason)]
    return stopped
  let prepared ← match ← prepare env isProject spec.module with
    | .ok prepared => pure prepared
    | .error error => return ← unavailable error
  let (model, base) ← match ← prepared.compile "base" none with
    | .ok compiled => pure compiled
    | .error error => return ← unavailable s!"a copy of the model does not compile: {error}"
  let prepared := { prepared with env := base }
  let probes ← match ← checkCopies spec model with
    | .ok probes => pure probes
    | .error reason => return ← unavailable reason
  let faults ← match ← listFaults prepared with
    | .ok faults => pure faults
    | .error error => return ← unavailable error
  let kept := if faults.size ≤ maxFaults then faults else
    (Array.range maxFaults).map fun index => faults[index * faults.size / maxFaults]!
  print "spec" [("spec", spec.id), ("found", faults.size), ("kept", kept.size)]
  let (fixed, rest) := (spec.compared.zip probes).partition (·.1.everyRun)
  let inputs := fixed.map (·.2.input)
  let some limit ← findLimit spec model inputs
    | return ← unavailable "the model takes too many steps for small numbers"
  let scoring := { spec, prepared, model, fixed, rest, inputs, limit, variations := ← IO.mkRef none : Scoring }
  let mut stopped := stopped
  for index in [spec.nextFault:kept.size] do
    if stopped ≥ maxStopped then
      print "restart" [("spec", spec.id), ("index", index)]
      IO.Process.exit 0
    let (site, fault, term) := kept[index]!
    printFault spec env index site fault
    let status ← match ← prepared.compile s!"fault{index}" (some (site, term)) with
      | .error error => pure (if isIllTyped error then .impossible else .undecided "notBuilt")
      | .ok (changed, _) =>
        let forced? ← match fault.forced? with
          | none => pure none
          | some forced => pure <| (← prepared.compile s!"forced{index}" (some (site, forced))).toOption.map (·.1)
        let status ← scoring.judge changed forced? (printStatus "partly" spec index)
        if ← outOfSteps then stopped := stopped + 1
        pure status
    printStatus "result" spec index status
  print "done" [("spec", spec.id)]
  return stopped

unsafe def run (args : List String) : IO UInt32 := do
  let [path] := args | throw <| IO.userError "expected one input file"
  -- The first line names all specs. Each other line holds one, and is read when its turn comes.
  let file ← IO.FS.Handle.mk path .read
  let json ← IO.ofExcept (Json.parse (← file.getLine))
  let (toolchainLib, projectLibs, modules) ← IO.ofExcept do
    let texts (field : String) : Except String (Array String) := do
      (← (← json.getObjVal? field).getArr?).mapM (·.getStr?)
    return (System.FilePath.mk (← (← json.getObjVal? "toolchainLib").getStr?),
      (← texts "projectLibs").map System.FilePath.mk, (← texts "modules").map (·.toName))
  searchPathRef.set (toolchainLib :: projectLibs.toList)
  refuseCode toolchainLib modules
  enableInitializersExecution
  let env ← importModules (modules.map fun module => { module }) {} (loadExts := true)
  let ofProject ← env.header.moduleNames.mapM fun module =>
    return module != `Specs.OracleWire && !(← SearchPath.findModuleWithExt [toolchainLib] "olean" module).isSome
  let isProject (name : Name) := (env.getModuleIdxFor? name).any fun index => ofProject[index.toNat]!
  let env ← withSteps env
  let mut stopped := 0
  for _ in modules do
    let spec ← IO.ofExcept (Json.parse (← file.getLine) >>= readSpec)
    stopped ← score env isProject spec stopped
  print "complete" []
  -- Threads that ran out of steps never end.
  IO.Process.exit 0

end Strength
