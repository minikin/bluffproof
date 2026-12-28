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
soon as it is known.

Inputs that only this run compares come last everywhere. Whatever goes wrong with one of them leaves
alone what every run finds out. -/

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
  /-- Definitions that `compile` writes. A mistake in them is none that an implementation can have. -/
  generated : Array Name
  /-- Whether `compared` holds every input there is. -/
  complete : Bool
  /-- Whether `everyRun` is known. If not, it is true for all inputs. -/
  known : Bool
  /-- Where to go on after a restart: the fault, and the entry of `numberLimits`. -/
  nextFault : Nat
  nextLimit : Nat
  /-- The conditions whose search ended the process. -/
  skip : Array Nat
  /-- The shortest inputs first, because they explain a fault best. -/
  compared : Array Compared
  /-- The text of the module, for the check of its rules. -/
  source : String
  /-- The faults that an earlier process showed, each with its input. -/
  shown : Array (Nat × Json)
  /-- Whether to look for the theorems about a fault that all of them accept. -/
  names : Bool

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
    generated := ← (← (← json.getObjVal? "generated").getArr?).mapM fun name => return (← name.getStr?).toName
    complete := ← (← json.getObjVal? "complete").getBool?
    known := ← (← json.getObjVal? "known").getBool?
    nextFault := ← nat "nextFault"
    nextLimit := ← nat "nextLimit"
    skip := ← (← (← json.getObjVal? "skip").getArr?).mapM (·.getNat?)
    compared := ← (← (← json.getObjVal? "compared").getArr?).mapM readCompared
    source := ← (← json.getObjVal? "source").getStr?
    names := ← (← json.getObjVal? "names").getBool?
    shown := ← (← (← json.getObjVal? "shown").getArr?).mapM fun fault => do
      return (← (← fault.getObjVal? "index").getNat?, ← fault.getObjVal? "input") }

/-! ## Limits -/

/-- More faults than this are thinned out evenly. -/
private def maxFaults : Nat := 300
/-- How many faults more to try for a part that has one which does not fit. -/
private def maxTests : Nat := 3
/-- Steps of recursive functions in one call of the model. Memory it asks for counts too. -/
private def maxSteps : Nat := 100000
/-- A changed model gets this many times the steps of the model for the same input, and at least
`minSteps`. -/
private def stepFactor : Nat := 20
private def minSteps : Nat := 5000
/-- What the calls that ran out of steps may take together for one fault. -/
private def maxWasted : Nat := 300000
/-- Tries to find an input that notices a fault: shared by all faults, and for one condition. -/
private def maxVariations : Nat := 400
private def maxSearch : Nat := 3000
/-- How many limits to look for in one number of an input. -/
private def maxEdges : Nat := 6
/-- Each call that waits after its last step keeps its thread and memory until the process ends. -/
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
    requireModuleName module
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

/-- Whether Lean made the definition together with a type, as `Kind.ctorIdx`. It has no place in the
source. -/
private def isOfType (env : Environment) (name : Name) : Bool :=
  (declRangeExt.find? (level := .server) env name).isNone &&
    Id.run do
      let mut type := name.getPrefix
      while !type.isAnonymous do
        if env.find? type matches some (.inductInfo _) then return true
        type := type.getPrefix
      return false

/-- Whether Lean made the definition for its own use, as `f._unary`. A definition in the source can
have such a name, too. -/
private def isAuxiliary (env : Environment) (name : Name) : Bool :=
  (privateToUserName name).isInternalDetail && (declRangeExt.find? (level := .server) env name).isNone

/-- Whether a `deriving` clause wrote `name`: an instance, or a part of one. Its place is inside the
declaration of the type, where nobody can write a definition by hand. In every other case somebody
may have written it, whatever its name is. -/
private partial def isDerived (env : Environment) (name : Name) : Bool :=
  let range? (name : Name) := (declRangeExt.find? (level := .server) env name).map (·.range)
  let isInside (own type : DeclarationRange) := !own.pos.lt type.pos && !type.endPos.lt own.endPos
  let ofType := isInstanceCore env name && (env.find? name).any fun info =>
    info.type.getUsedConstants.any fun type => (env.find? type matches some (.inductInfo _)) &&
      env.getModuleIdxFor? type == env.getModuleIdxFor? name &&
      (range? name).any fun own => (range? type).any (isInside own)
  let isPart := name matches .str (.str ..) _ && isDerived env name.getPrefix
  ofType || (isPart && (range? name).all fun own => (range? name.getPrefix).any (isInside own))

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
    let isDefinition := env.find? name matches some (.defnInfo _) | some (.opaqueInfo _)
    unless isProject name && isDefinition do return false
    return !env.isProjectionFn name && !isOfType env name && !isMatcherCore env name && !isAuxiliary env name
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
  -- What `deriving` wrote is copied only where it leads to code that somebody wrote.
  let mut followed := all.filter (!isDerived env ·)
  repeat
    let more := all.filter fun name => !followed.contains name && (calls.getD name #[]).any followed.contains
    if more.isEmpty then break
    followed := followed ++ more
  return { wire, evaluate, definitions := definitions.filter followed.contains, copied := all.filter followed.contains, calls }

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
private def waitName : Name := `Strength.wait
/-- The lengths keep `a.b` and `a_b` apart. -/
private def copyName (tag : String) (name : Name) : Name :=
  .str (.str `Strength tag) <| "_".intercalate <| name.components.map fun part =>
    let text := toString part
    s!"{text.length}_{text}"

/-- Every copy of a recursive function calls `step` first. After the last step it raises a flag and
returns 1, and the function returns at once with any value. So a loop neither runs on nor fills the
stack, and the caller throws the answer away. Where no value is known, `wait` stops the thread instead.
The flag is in the one mutable place of the toolchain that this program and the code it compiles both
see. The model cannot reach it, because it is a pure function.

`fail` raises another flag: the changed model relied on something that no longer holds. -/
private def stepSource := s!"
@[noinline, never_extract] unsafe def {stepName} \{α : Type} (x : α) : Nat := unsafeBaseIO do
  IO.addHeartbeats 1000
  if (← IO.getNumHeartbeats) > {maxSteps * 1000} then
    if (← IO.stdGenRef.get).s1 != 636363 then IO.stdGenRef.set ⟨424242, 1⟩
    return 1
  return 0
@[noinline, never_extract] unsafe def {failName} \{α : Type} (x : α) : α := unsafeBaseIO do
  if (← IO.stdGenRef.get).s1 == 1 then IO.stdGenRef.set ⟨636363, 1⟩
  return x
@[noinline, never_extract] unsafe def {waitName} \{α : Type} (x : α) : Nat := unsafeBaseIO do
  IO.addHeartbeats 1000
  if (← IO.getNumHeartbeats) > {maxSteps * 1000} then
    IO.stdGenRef.set ⟨515151, 1⟩
    repeat IO.sleep 4000000
  return 0
"

private def isWaiting : BaseIO Bool := return (← IO.stdGenRef.get).s1 == 515151

private def withSteps (env : Environment) : IO Environment := do
  let context := Parser.mkInputContext stepSource "<strength>"
  let state ← Elab.IO.processCommands context {} (Elab.Command.mkState env {} {})
  if state.commandState.messages.hasErrors then throw <| IO.userError "the step counter does not compile"
  return state.commandState.env

/-- `body` that counts a step for each call: `fun xs => if step x = 0 then body else any`. With
`waits`, no value takes the place of the result. -/
private def countSteps (self body : Expr) (waits : Bool) : MetaM Expr :=
  lambdaTelescope body fun params result => do
    for param in params do
      let type ← inferType param
      if ← isProp type <||> isTypeFormerType type then continue
      unless (← whnf (← inferType type)) == .sort .one do continue
      let resultType ← inferType result
      let any? ← if waits then pure none else try anyValue? resultType params catch _ => pure none
      let counter := if any?.isSome then stepName else waitName
      let counted ← mkEq (mkApp2 (mkConst counter) type param) (mkNatLit 0)
      let result ← mkAppOptM ``ite #[resultType, counted, none, result, any?.getD (mkAppN self params)]
      return ← mkLambdaFVars params result
    return body

/-! ## Proofs

A change can leave a proof in the model without a reason. The kernel then rejects the model, but an
implementation can have that mistake. So the program puts `lcProof` in the place of all proofs.

The code of Lean relies on proofs to stay inside an array, for example. So wherever the model gives
it a proof, the copy first computes whether the proposition holds. `Fin 3` and `Vector Nat 3` hold
a proof as well, and the copy checks it where it makes the value. If a proposition does not hold, the
copy calls `fail`, and an implementation would have an index out of bounds there. -/

private def guardError : String := "(guard)"

/-- `term` behind a look at the propositions whose proofs it gives to the code of Lean. A model that
holds for sure needs none, so without `strict` a proposition that nothing can decide is no error. -/
private def guarded (isCopied : Name → Bool) (strict : Bool) (term : Expr) : MetaM Expr := do
  let env ← getEnv
  let some name := term.getAppFn.constName? | return term
  if isCopied name || name == ``lcProof || name == failName then return term
  if env.find? name matches some (.ctorInfo _) then
    -- The code of Lean does not know what the proof of a `Subtype` says.
    if !isOfToolchain env name || name == ``Subtype.mk then return term
  -- Nor does it read anything because of the proof in a decision. A look could need that decision.
  if (← whnfR (← inferType term)).isAppOf ``Decidable then return term
  let args := term.getAppArgs
  let mut type ← inferType term.getAppFn
  let mut conditions := #[]
  for arg in args do
    type ← whnf type
    let .forallE _ domain result binder := type | break
    type := result.instantiate1 arg
    let domain := domain.headBeta
    unless !binder.isInstImplicit && (← isProp domain) do continue
    if let some (_, a, b) := domain.eq? then
      if ← isDefEq a b then continue
    if domain.isConstOf ``True then continue
    conditions := conditions.push domain
  type ← whnf type
  let .forallE _ domain _ _ := type | wrap conditions
  if strict && (← isProp domain) then throwError "{guardError} {name} gets its proof elsewhere"
  wrap conditions
where
  wrap (conditions : Array Expr) : MetaM Expr := do
    let some last := conditions.back? | return term
    let type ← inferType term
    if type.isProp || (← isProp type) then return term
    let condition := conditions.pop.foldr mkAnd last
    let some decision ← synthInstance? (mkApp (mkConst ``Decidable) condition)
      | if !strict then return term
        throwError "{guardError} cannot decide {condition}"
    let some any ← anyValue? type (← term.getAppArgs.filterM fun arg => return !(← isProof arg))
      | if !strict then return term
        throwError "{guardError} no value of {type}"
    let failed ← mkAppOptM failName #[type, any]
    mkAppOptM ``ite #[type, condition, decision, term, failed]

/-- `body` without its proofs, and with checks where the code of Lean relies on them. -/
private def withoutProofs (isCopied : Name → Bool) (strict : Bool) (body : Expr) : MetaM Expr :=
  Meta.transform body (pre := eraseProofs.erase) (post := fun term => return .done (← guarded isCopied strict term))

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

/-- How the copies differ from the definitions, for those that cannot be compiled as they are. -/
private structure Style where
  keepsProofs : Bool := true
  /-- See `countSteps`. -/
  waits : Bool := false

/-- Adds and compiles copies of `names`. `change?` gives one of them another body, or is the result of
`several`. A call of a definition outside `names` goes to its copy in `base`. -/
private def addCopies (source : Environment) (style : Style) (tag : String) (names base : Array Name)
    (change? : Option (Name × Expr)) : MetaM Unit := do
  let toCopies (term : Expr) := term.replace fun
    | .const name levels =>
      let name := sourceName name
      if names.contains name then some (.const (copyName tag name) levels)
      else if base.contains name then some (.const (copyName "base" name) levels)
      else none
    | _ => none
  let isCopied (name : Name) := names.contains (sourceName name) || base.contains (sourceName name)
  let changes : Array (Name × Option Expr × Expr) := match change? with
    | some (site, changed) =>
      let several := separate changed
      if several.isEmpty then #[(site, none, changed)] else several.map fun (name, type, body) => (name, some type, body)
    | none => #[]
  let definitions ← names.mapM fun name => do
    let some (info, body) := bodyOf source name | throwError "{name} has no body"
    let change? := changes.find? (·.1 == name)
    let body := change?.elim body (·.2.2)
    let type := (change?.bind (·.2.1)).getD info.type
    let body ← if style.keepsProofs then pure body else withoutProofs isCopied (!changes.isEmpty) body
    let isRecursive := source.contains (Compiler.mkUnsafeRecName name)
    let self := .const name (info.levelParams.map .param)
    let body ← if isRecursive then countSteps self body style.waits else pure body
    return { name := copyName tag name, levelParams := info.levelParams, type := toCopies type,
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

/-- What the decoder returns, with the output as text. An error is its refusal of the input. An
output may have a field `error` of its own. -/
private abbrev Answer := Except String String

private def isSameAnswer : Answer → Answer → Bool
  | .ok a, .ok b | .error a, .error b => a == b
  | _, _ => false

/-- Lets `action` take that many steps. `none` when it ran out of them, because its result then
means nothing. -/
@[specialize] private def counted (steps : Nat) (action : BaseIO α) : BaseIO (Option (α × Nat)) := do
  IO.stdGenRef.set ⟨1, 1⟩
  let start := (maxSteps - min steps maxSteps) * 1000
  IO.setNumHeartbeats start
  let result ← action
  let used := (← IO.getNumHeartbeats) - start
  if (← IO.stdGenRef.get).s1 == 424242 then return none
  return some (result, used / 1000 + 1)

/-- Whether the changed model relied on something that no longer holds. Clears the flag. -/
private def hasFailed : BaseIO Bool := do
  if (← IO.stdGenRef.get).s1 != 636363 then return false
  IO.stdGenRef.set ⟨1, 1⟩
  return true

/-- The answer of an implementation that has an index out of bounds, for example. -/
private def failure : Answer := .error "a value is outside of its bounds"

@[noinline] private def answer (run : Wire) (input : Json) : BaseIO Answer :=
  return (run input).map (·.compress)

/-- An input that the model accepts, with its answer. -/
private structure Probe where
  input : Json
  expected : String
  /-- The value that the decoder gave to `evaluate`, and what `evaluate` returned. -/
  call? : Option (Value × Value)
  /-- The steps that a changed model gets for this input. -/
  steps : Nat

/-- Runs the unchanged model and notes the call of `evaluate`. `none` when it ran out of steps. -/
private unsafe def probe? (model : Runnable) (input : Json) : BaseIO (Option (Except String Probe)) := do
  let calls ← IO.mkRef #[]
  let run := match model.parts? with
    | none => model.run
    | some (decoder, evaluate) => decoder fun value => unsafeBaseIO do
      let result := evaluate value
      calls.modify (·.push (value, result))
      return result
  let some (answer, used) ← counted maxSteps (answer run input) | return none
  let calls ← calls.get
  let call? := if calls.size == 1 then calls[0]? else none
  return some <| answer.map fun expected =>
    { input, expected, call?, steps := min maxSteps (max minSteps (stepFactor * used)) }

/-- Whether two values are the same in memory. Sharing gives equal parts one address, so `true` is
certain. `false` is not, for example for functions. -/
private unsafe def isSame (a b : Value) : Bool :=
  let (a, b) := ShareCommon.shareCommon' (a, b)
  ptrAddrUnsafe a == ptrAddrUnsafe b

@[noinline] private unsafe def returnsSame (evaluate : Value → Value) (argument result : Value) : BaseIO Bool :=
  return isSame (evaluate argument) result

private inductive Reaction where
  | same
  | other (answer : Answer)
  | stopped

/-- What a changed model does with an input. The decoder takes most of the time. It is a pure
function, so it gives the same answer when `evaluate` returns the same value. -/
private unsafe def react (changed : Runnable) (probe : Probe) : BaseIO Reaction := do
  if let (some (argument, result), some (_, evaluate)) := (probe.call?, changed.parts?) then
    let some (same, _) ← counted probe.steps (returnsSame evaluate argument result) | return .stopped
    if ← hasFailed then return .other failure
    if same then return .same
  let some (actual, _) ← counted probe.steps (answer changed.run probe.input) | return .stopped
  if ← hasFailed then return .other failure
  return if isSameAnswer actual (.ok probe.expected) then .same else .other actual

/-- Runs `action` in a thread of its own, which can be left behind. `none` when it waits after its
last step. -/
private def leavable (action : IO α) : IO (Option α) := do
  IO.stdGenRef.set ⟨1, 1⟩
  let task ← IO.asTask (prio := .dedicated) action
  let mut polls := 0
  while !(← IO.hasFinished task) do
    if ← isWaiting then return none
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
  style : Style := {}
  /-- Whether a changed model may run without its proofs. -/
  allowsNoProofs : Bool := false

private def inEnvironment (env : Environment) (action : MetaM α) (heartbeats : Nat := 20000) :
    IO (Except String (α × Environment)) := do
  let context : Core.Context := {
    fileName := "<strength>", fileMap := default, maxRecDepth := 4000
    maxHeartbeats := heartbeats * 1000, initHeartbeats := ← IO.getNumHeartbeats
    -- An expression without variables would run once for all inputs, so that the steps of an input
    -- would depend on the inputs before it.
    options := ({} : Options).setBool `compiler.extract_closed false }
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
private unsafe def Prepared.compileAs (prepared : Prepared) (style : Style) (tag : String)
    (change? : Option (Name × Expr)) : IO (Except String (Runnable × Environment)) := do
  let { source, env, model, decoder?, .. } := prepared
  -- A function that got a proof looks at the size of an array only in a copy without proofs.
  let sameStyle := style.keepsProofs == prepared.style.keepsProofs
  let names := prepared.names (if sameStyle then change?.map (·.1) else none)
  let base := if change?.isSome then prepared.names none else #[]
  match ← inEnvironment env (addCopies source style tag names base change?) with
  | .error error => return .error error
  | .ok (_, env) => return do
    match decoder? with
    | none => return ({ run := ← env.evalConst Wire {} (copyName tag model.wire), parts? := none }, env)
    | some decoder =>
      let decoder ← env.evalConst Decoder {} decoder
      let evaluate ← env.evalConst (Value → Value) {} (copyName tag model.evaluate)
      return ({ run := decoder evaluate, parts? := some (decoder, evaluate) }, env)

/-- Whether a proof is the reason why there is no copy. -/
private def isAboutProof (error : String) : Bool :=
  ["(kernel)", guardError].any fun part => (error.splitOn part).length > 1

/-- Compiles the unchanged model, and finds the style that it needs. -/
private unsafe def Prepared.compileBase (prepared : Prepared) : IO (Except String (Runnable × Prepared)) := do
  let mut first? := none
  for (keepsProofs, waits) in [(true, false), (false, false), (true, true), (false, true)] do
    match ← prepared.compileAs { keepsProofs, waits } "base" none with
    | .ok (model, env) => return .ok (model, { prepared with env, style := { keepsProofs, waits } })
    | .error error => first? := first? <|> some error
  return .error (first?.getD "")

private inductive Compiled where
  /-- `env` holds the copies. -/
  | done (model : Runnable) (env : Environment)
  | rejected
  | failed

/-- Compiles the model with a fault. A model that needs a proof which no longer holds gets compiled
without its proofs, if that is safe. -/
private unsafe def Prepared.compile (prepared : Prepared) (tag : String) (site : Name) (changed : Expr) :
    IO Compiled := do
  let { style, allowsNoProofs, .. } := prepared
  let compileAs (style : Style) := prepared.compileAs style tag (some (site, changed))
  if style.keepsProofs && !changed.getUsedConstants.contains ``lcProof then
    match ← compileAs style with
    | .ok (model, env) => return .done model env
    | .error error => unless isAboutProof error do return .failed
  unless allowsNoProofs do return .rejected
  match ← compileAs { style with keepsProofs := false } with
  | .ok (model, env) => return .done model env
  | .error error => return if isAboutProof error then .rejected else .failed

private def prepare (env : Environment) (isProject : Name → Bool) (module : Name) :
    IO (Except String Prepared) := do
  match ← inEnvironment env (readModel env isProject module) with
  | .error error => return .error error
  | .ok (model, _) => match ← inEnvironment env (addDecoder env model) with
    | .ok (decoder, withDecoder) => return .ok { source := env, env := withDecoder, model, decoder? := some decoder }
    | .error _ => return .ok { source := env, env, model, decoder? := none }

/-- Whether the copies can check everything that the code of Lean relies on. -/
private def Prepared.mayDropProofs (prepared : Prepared) : IO Bool := do
  let names := prepared.names none
  let checked ← inEnvironment prepared.source <| names.forM fun name => do
    if let some (_, body) := bodyOf prepared.source name then
      discard <| withoutProofs (fun name => names.contains (sourceName name)) true body
  return checked.toOption.isSome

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
  /-- Evenly sampled arrays (including longer inputs) for each field. -/
  arrays : Std.HashMap String (Array Json)
  limit : Nat

private def Pool.add (pool : Pool) (input : Json) : Pool :=
  { pool with seen := (places input).foldl (init := pool.seen) fun seen (path, value) =>
      let known := seen.getD path.field #[]
      if known.size < 8 && !known.contains value then seen.insert path.field (known.push value) else seen }

private def Pool.ofInputs (numbers : Array Int) (texts : Array String) (inputs : Array Json) (limit : Nat) : Pool := Id.run do
  let base := inputs.foldl Pool.add { numbers, texts, seen := {}, arrays := {}, limit }
  let stride := max 1 (inputs.size / 16)
  let mut arrays := base.arrays
  for (input, idx) in inputs.zipIdx do
    if idx % stride == 0 || idx + 1 == inputs.size then
      for (path, value) in places input do
        if let .arr values := value then
          if values.size ≥ 3 then
            let known := arrays.getD path.field #[]
            if known.size < 6 && !known.contains value then
              arrays := arrays.insert path.field (known.push value)
  return { base with arrays }

/-- Other values for the place `path` of `input`, the likely ones first. -/
private def Pool.values (pool : Pool) (input : Json) (path : Path) (value : Json) : List Json :=
  let seen := (pool.seen.getD path.field #[]).toList
  let other : List Json := match value with
    | .num _ =>
      let here := (places input).filterMap fun (_, value) => number? value
      let near : List Int := (here ++ pool.numbers.toList).flatMap fun n => [n, n + 1, n - 1]
      ((near ++ [0, 1]).filter fun (n : Int) => n.natAbs ≤ pool.limit).map (toJson ·)
    | .bool value => [.bool !value]
    | .str text => (["", text ++ "x", text ++ "/", text ++ "0", text ++ "~0", text ++ " "] ++ pool.texts.toList).map .str
    | .arr values =>
      let elements := (pool.seen.getD (path.field ++ (if path.isEmpty then "*" else "/*")) #[]).toList.take 3
      let longer := (pool.arrays.getD path.field #[]).toList
      let doubled := values ++ values
      longer ++ [.arr #[], .arr values.pop, .arr (values.extract 1), .arr values.reverse, .arr doubled]
        ++ (if values.size == 3 || values.size == 4 then [.arr (doubled ++ values)] else [])
        ++ (elements ++ values.back?.toList).map (.arr <| values.push ·)
    | _ => []
  (seen ++ other).eraseDups.filter (· != value)

/-- Changes of single values in the compared inputs, with the model's answers. All faults share
them. They come from many inputs, so that one with many fields does not use up the limit. -/
private unsafe def findVariations (model : Runnable) (pool : Pool) (inputs : Array Json) : BaseIO (Array Probe) := do
  let mut found := #[]
  let mut calls := 0
  let mut wasted := 0
  let mut seen : Std.HashSet String := .ofArray (inputs.map (·.compress))
  let head := inputs.extract 0 24
  let tail := inputs.extract 24 inputs.size
  let tailStride := max 1 (tail.size / 16)
  let sampled := head ++ (tail.zipIdx.filterMap fun (x, i) => if i % tailStride == 0 then some x else none).extract 0 16
  for input in sampled do
    let changes := (places input).flatMap fun (path, value) =>
      ((pool.values input path value).take 24).map (replaceAt input path)
    -- Every place gets its turn before the limit for one input.
    let stride := changes.length / 80 + 1
    for (changed, index) in changes.zipIdx do
      if index % stride != 0 then continue
      if found.size ≥ maxVariations || calls ≥ 4 * maxVariations || wasted ≥ maxWasted then return found
      let text := changed.compress
      if seen.contains text then continue
      seen := seen.insert text
      calls := calls + 1
      match ← probe? model changed with
      | some (.ok probe) => found := found.push probe
      | some (.error _) => pure ()
      -- The input is too much for the model itself.
      | none => wasted := wasted + maxSteps
  return found

/-- Whether a condition holds for an input. `alone` is the model with this condition in the place of
the whole one, and `always` with true there: where they agree, it may hold. `none` when that cannot be
said, because the decoder refuses the input or a model ran out of steps. -/
private unsafe def holds? (alone always : Runnable) (input : Json) : BaseIO (Option Bool) := do
  let some (result, _) ← counted maxSteps (compare alone always) | return none
  return result
where
  @[noinline] call (evaluate : Value → Value) (value : Value) : BaseIO Value := return evaluate value
  compare (alone always : Runnable) : BaseIO (Option Bool) := do
    let (some (decoder, alone), some (_, always)) := (alone.parts?, always.parts?)
      | let first ← answer alone.run input
        let failed ← hasFailed
        let second ← answer always.run input
        if ← hasFailed then return some failed
        match first, second with
        | .ok a, .ok b => return some (a == b)
        | _, _ => return none
    let result ← IO.mkRef none
    let noted (value : Value) : Value := unsafeBaseIO do
      let first ← call alone value
      let failed ← hasFailed
      let second ← call always value
      -- With true in the place of a condition that does not hold, the model can fail.
      result.set (some (if ← hasFailed then failed else isSame first second))
      return first
    discard <| answer (decoder noted) input
    result.get

/-- Numbers from 0 to `limit` that lie closer together where they are small, so that no range whose
end is twice its start falls between them, or 5/4 of its start with a `density` of 4. -/
private def grid (limit density : Nat) : Array Int := Id.run do
  let mut found := #[0, Int.ofNat limit]
  let mut next := 1
  while next < limit do
    found := found ++ (Array.range density).map fun part => Int.ofNat (min limit (next + next * part / density))
    next := next * 2
  return found

/-- Looks for the values of a number at which `test` changes, and returns inputs with the values on both
sides. For a condition it tells whether that holds. It finds a limit through any arithmetic that keeps
the order. See `grid` for `density`. -/
private unsafe def findEdges (model : Runnable) (test : Json → BaseIO (Option String)) (pool : Pool)
    (inputs : Array Json) (density : Nat) :
    BaseIO (Array Probe) := do
  let mut found := #[]
  let mut calls := 0
  let mut wasted := 0
  let mut tried : Std.HashSet String := {}
  for input in inputs.extract 0 8 do
    for (path, value) in places input do
      let some value := number? value | continue
      let put (n : Int) := replaceAt input path (toJson n)
      let known := (pool.seen.getD path.field #[]).filterMap number?
      let near := (pool.numbers ++ known.push value).flatMap fun n => #[n - 1, n, n + 1]
      let points := (near ++ grid pool.limit density).filter (·.natAbs ≤ pool.limit)
      -- A range can hold negative numbers without -1.
      let takesNegative := known.any (· < 0) || (← test (put (-1))).isSome
      let points := if takesNegative then points ++ points.map (- ·) else points
      let points := (points.qsort (· < ·)).toList.eraseReps
      let mut last? : Option (Int × String) := none
      let mut edges := 0
      for point in points do
        if calls ≥ maxSearch || wasted ≥ maxWasted then return found
        calls := calls + 1
        let some here ← test (put point)
          | if ← isOutOfSteps then wasted := wasted + maxSteps
            continue
        let previous? := last?
        last? := some (point, here)
        let some (before, there) := previous? | continue
        if here == there || edges ≥ maxEdges then continue
        edges := edges + 1
        let mut low := before
        let mut high := point
        while high - low > 1 do
          let middle := (low + high) / 2
          calls := calls + 1
          let some between ← test (put middle)
            | if ← isOutOfSteps then wasted := wasted + maxSteps
              break
          if between == there then low := middle else high := middle
        for n in [low, high] do
          let input := put n
          if tried.contains input.compress then continue
          tried := tried.insert input.compress
          if let some (.ok probe) ← probe? model input then found := found.push probe
  return found
where
  isOutOfSteps : BaseIO Bool := return (← IO.stdGenRef.get).s1 == 424242

/-- An input that notices a fault, with both answers. -/
private structure Witness where
  input : Json
  expected : String
  actual : Answer

/-! ## The score -/

private inductive Status where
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

/-- Runs `action` where the fault is, with names as in `space`. -/
private def inside (space : Name) (fault : Fault) (action : MetaM α) : MetaM α :=
  withTheReader Core.Context ({ · with currNamespace := space }) <| withLCtx fault.lctx fault.insts action

/-- The texts that describe a fault. -/
private def describe (space : Name) (fault : Fault) : MetaM (List (String × Json)) :=
  inside space fault do
    let mut before ← shown fault.before
    let mut after ← shown fault.after
    if before == after && fault.isChange then
      -- The difference is in a part that Lean does not print.
      let inFull (term : Expr) := withOptions (pp.all.set · true) (shown term)
      (before, after) := (← inFull fault.before, ← inFull fault.after)
    if before == after && fault.isChange then (before, after) := (toString fault.before, toString fault.after)
    if let some (wholeBefore, wholeAfter) := fault.around? then
      let (wholeBefore, wholeAfter) := (← shown wholeBefore, ← shown wholeAfter)
      if wholeBefore != wholeAfter && [wholeBefore, wholeAfter].all fun text => text.length ≤ 80 && !text.contains '\n' then
        (before, after) := (wholeBefore, wholeAfter)
    let change := match fault.kind with
      | .replaced => "replaced"
      | .alwaysTrue => "alwaysTrue"
      | .alwaysFalse => "alwaysFalse"
      | .noUpdate => "noUpdate"
      | .wrongCase .. => "wrongCase"
      | .seen true => "neverTrue"
      | .seen false => "neverFalse"
      | .seenCase .. => "neverTaken"
      | .called => "notChanged"
    let cases := match fault.kind with
      | .wrongCase number count | .seenCase number count => [("case", toJson number), ("cases", toJson count)]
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
  pool : Pool
  variations : IO.Ref (Option (Array Probe))
  /-- The conditions of the model, each with the definition that holds it, and the two bodies of
  `Fault.alone?`. -/
  conditions : Array (Name × Expr × Expr)
  /-- The results of `findEdges` for each condition. -/
  edges : IO.Ref (Std.HashMap (Name × Expr × Expr) (Array Probe))
  /-- The results of `findEdges` for the answers themselves. -/
  steps : IO.Ref (Option (Array Probe))

private unsafe def Scoring.sharedVariations (scoring : Scoring) : IO (Array Probe) := do
  if let some found ← scoring.variations.get then return found
  let found ← findVariations scoring.model scoring.pool scoring.inputs
  scoring.variations.set (some found)
  return found

/-- Inputs next to a step in the answers of the model. Arithmetic alone can have a limit, too, as
`n / 300` does. -/
private unsafe def Scoring.sharedSteps (scoring : Scoring) : IO (Array Probe) := do
  if let some found ← scoring.steps.get then return found
  let index := scoring.conditions.size
  let mut found := #[]
  unless scoring.spec.skip.contains index do
    print "search" [("spec", scoring.spec.id), ("condition", index)]
    let test (input : Json) := do match ← probe? scoring.model input with
      | some (.ok probe) => return some probe.expected
      | _ => return none
    found ← findEdges scoring.model test scoring.pool scoring.inputs 1
    print "searched" [("spec", scoring.spec.id)]
  scoring.steps.set (some found)
  return found

private unsafe def Scoring.sharedEdges (scoring : Scoring) (site : Name) (alone always : Expr) :
    IO (Array Probe) := do
  let edges ← scoring.edges.get
  if let some found := edges[(site, alone, always)]? then return found
  -- Every condition is in the list, because each fault with one put it there.
  let index := (scoring.conditions.findIdx? (· == (site, alone, always))).getD scoring.conditions.size
  if scoring.spec.skip.contains index then return #[]
  print "search" [("spec", scoring.spec.id), ("condition", index)]
  let compile (tag : String) (term : Expr) := do
    -- A condition without parts is the model itself.
    if let some (_, body) := bodyOf scoring.prepared.source site then
      if body == term then return .done scoring.model scoring.prepared.env
    scoring.prepared.compile s!"{tag}{edges.size}" site term
  let found ← match ← compile "alone" alone, ← compile "always" always with
    | .done alone _, .done always _ => do
      let test (input : Json) := return (← holds? alone always input).map toString
      let find := findEdges scoring.model test scoring.pool
      let found ← find scoring.inputs 1
      -- A condition inside another one can matter in a small range only. Two inputs keep this cheap.
      if found.isEmpty then find (scoring.inputs.extract 0 2) 4 else pure found
    | _, _ => pure #[]
  print "searched" [("spec", scoring.spec.id)]
  scoring.edges.modify (·.insert (site, alone, always) found)
  return found

/-- What a changed model did with some inputs. -/
private structure Scan where
  /-- The suites that compared an input which shows the fault. -/
  noticed : Nat
  /-- The first input that shows it. -/
  witness? : Option Witness := none
  /-- The steps of the calls that ran out of them. -/
  wasted : Nat := 0
  /-- Whether it did not get to all inputs. -/
  isCut : Bool := false

/-- Runs the changed model on `inputs`, except those that no other suite than those in `noticed`
compared. -/
private unsafe def scan (all noticed : Nat) (changed : Runnable) (inputs : Array (Compared × Probe)) :
    BaseIO Scan := do
  let mut result : Scan := { noticed }
  for (compared, probe) in inputs do
    if result.noticed == all then break
    if compared.suites &&& result.noticed == compared.suites then continue
    match ← react changed probe with
    | .same => continue
    | .stopped =>
      result := { result with wasted := result.wasted + probe.steps }
      if result.wasted ≥ maxWasted then return { result with isCut := true }
    | .other actual =>
      let witness := { input := probe.input, expected := probe.expected, actual }
      result := { result with noticed := result.noticed ||| compared.suites, witness? := result.witness? <|> some witness }
  return result

private unsafe def tryAll (changed : Runnable) (probes : Array Probe) : BaseIO Scan := do
  scan 1 0 changed (probes.map fun probe =>
    ({ input := probe.input, answer := "", suites := 1, everyRun := true }, probe))

/-- Looks for an input that no suite compared. -/
private unsafe def Scoring.search (scoring : Scoring) (site : Name) (fault : Fault) (changed : Runnable) : IO Scan := do
  let mut result ← tryAll changed (← scoring.sharedVariations)
  -- A change in a function can move the limit of a condition elsewhere.
  let own := fault.alone?.map fun (alone, always) => (site, alone, always)
  let conditions := (own.toArray ++ scoring.conditions).map fun (site, alone, always) => scoring.sharedEdges site alone always
  for find in conditions.push scoring.sharedSteps do
    if result.witness?.isSome || result.isCut then return result
    let next ← tryAll changed (← find)
    result := { next with wasted := result.wasted + next.wasted, isCut := result.wasted + next.wasted ≥ maxWasted }
  return result

/-- What every run finds out about a fault. -/
private unsafe def Scoring.judgeFixed (scoring : Scoring) (site : Name) (fault : Fault) (changed : Runnable) :
    IO Status := do
  let all := 2 ^ scoring.spec.suites - 1
  let compared ← scan all 0 changed scoring.fixed
  if compared.isCut then return .undecided "didNotFinish"
  if let some witness := compared.witness? then return .found compared.noticed compared.noticed true witness
  let isSkipped := fault.alone?.any fun (alone, always) =>
    scoring.spec.skip.any (scoring.conditions[·]?.any (· == (site, alone, always)))
  let nothing (wasted : Nat) (status : Status) := if wasted > 0 then .undecided "didNotFinish" else status
  if scoring.spec.complete then return nothing compared.wasted .harmless
  let other ← scoring.search site fault changed
  if let some witness := other.witness? then return .found 0 0 true witness
  return nothing (compared.wasted + other.wasted) (.undecided (if isSkipped then "crashed" else "noInput"))

/-- Runs the model with a fault on the compared inputs, and looks for another input. What every run
does comes first, so that the inputs of this run alone cannot change its result. `partly` gets that
result before the others are tried. -/
private unsafe def Scoring.judge (scoring : Scoring) (site : Name) (fault : Fault) (changed : Runnable)
    (partly : Status → IO Unit) : IO Status := do
  let all := 2 ^ scoring.spec.suites - 1
  let some first ← leavable (scoring.judgeFixed site fault changed) | return .undecided "didNotFinish"
  let (noticed, witness?) := match first with
    | .found noticed _ _ witness => (noticed, some witness)
    | _ => (0, none)
  if scoring.rest.isEmpty || noticed == all then return first
  partly first
  let some other ← leavable <| scan all noticed changed scoring.rest | return first
  let some witness := witness? <|> other.witness? | return first
  return .found other.noticed noticed witness?.isSome witness

/-- The largest number that the model handles for one of the shortest inputs. The caller goes on with
the next one when a number stalls the process. -/
private unsafe def findLimit (spec : Spec) (model : Runnable) (inputs : Array Json) : IO (Option Nat) := do
  for index in [spec.nextLimit:numberLimits.size] do
    let limit := numberLimits[index]!
    print "limit" [("spec", spec.id), ("index", index)]
    let handled ← leavable <| (inputs.extract 0 3).allM fun input => (places input).allM fun (path, value) => do
      if (number? value).isNone then return true
      return (← counted maxSteps (answer model.run (replaceAt input path (toJson limit)))).isSome
    if handled == some true then return some limit
  return none

/-- Where a definition is. -/
private def place (spec : Spec) (env : Environment) (site : Name) : List (String × Json) :=
  let ranges? := declRangeExt.find? (level := .server) env site
  let lines := ranges?.map fun ranges =>
    #[ranges.range.pos.line, ranges.range.endPos.line, ranges.selectionRange.pos.line]
  let module := (env.getModuleIdxFor? site).map fun index => env.header.moduleNames[index.toNat]!
  [("module", jsonName (module.getD spec.module)), ("definition", jsonName (privateToUserName site)), ("lines", toJson lines)]

/-- Says which fault comes next, so that the caller can name it if it ends the process. -/
private def printFault (spec : Spec) (env : Environment) (index : Nat) (site : Name) (fault : Fault)
    (parts : Array Nat) : IO Unit := do
  let texts := match ← inEnvironment env (describe spec.module fault) with
    | .ok (texts, _) => texts
    | .error _ => []
  print "fault" <| [("spec", toJson spec.id), ("index", toJson index), ("parts", toJson parts)]
    ++ place spec env site ++ texts

private def parsed (text : String) : Json := (Json.parse text).toOption.getD (.str text)

private def Answer.json : Answer → Json
  | .ok answer => parsed answer
  | .error message => Json.mkObj [("error", .str message)]

private def printStatus (kind : String) (spec : Spec) (index : Nat) (status : Status) : IO Unit := do
  let status := match status with
    | .harmless => [("status", .str "harmless")]
    | .undecided reason => [("status", .str "undecided"), ("reason", .str reason)]
    | .found noticed everyRun repeatable witness => [("status", .str "found"), ("noticed", toJson noticed),
      ("everyRun", toJson everyRun), ("repeatable", toJson repeatable), ("input", witness.input),
      ("model", parsed witness.expected), ("fault", witness.actual.json)]
  print kind <| [("spec", toJson spec.id), ("index", toJson index)] ++ status

/-! ## Parts without a test

A threshold is a promise about the whole model, so silence about a part of it would be a false pass.
The rule: **each part that has a fault left out as `doesNotFit` needs a fault of the same part that was
compared**, which some input showed or which ran on all inputs there are. If there is none, the
caller names the part, and a run with a threshold fails.

- A part is any expression that faults change (`Part`): a condition, arithmetic, a case, a constant.
- A fault inside an expression is one of that expression, too (`Fault.parts`).
- A fault that no input showed, that did not run or that does not fit was not compared. It may be in
  code that changes nothing.
- A fault in a function is one of the condition `isFree n`, but not of the argument `n`.
- Two parts that say the same count as one (`isSameElsewhere`). It is again a compared fault that counts.

This program lists the parts and what each fault is a part of. The caller knows which were compared. -/

/-- `term` as a function of the variables around the fault. -/
private def closed (fault : Fault) (term : Expr) : MetaM Expr :=
  withLCtx fault.lctx fault.insts do
    let term ← zetaReduce term
    let used ← ((collectFVars {} term).addDependencies)
    let lctx ← getLCtx
    let fvars := used.fvarIds.qsort fun a b => (lctx.get! a).index < (lctx.get! b).index
    mkLambdaFVars (fvars.map .fvar) term

/-- Whether `other` says the same as `term` about variables of its own, as `x * 3 ≥ 90` and
`input.total * 3 ≥ 90` do. Both are results of `closed`. Without a number or a name of the project,
any two comparisons of variables would be the same. -/
private def isSameElsewhere (term other : Expr) : MetaM Bool := do
  let env ← getEnv
  let isKnown := term.find? fun
    | .lit _ => true
    | .const name _ => !isOfToolchain env name && !env.isProjectionFn name
    | _ => false
  if isKnown.isNone then return false
  if term == other then return true
  lambdaTelescope other fun _ other => do
    let (values, _, term) ← lambdaMetaTelescope term
    unless ← withReducible (isDefEq term other) do return false
    values.allM fun value => return isVariable (← instantiateMVars value)
where
  isVariable : Expr → Bool
    | .fvar _ => true
    | .proj _ _ inner => isVariable inner
    | .app (.const _ _) inner => isVariable inner
    | _ => false

/-- The expression with the change, and the changed one, in one term. -/
private def Fault.asChange (fault : Fault) : Expr :=
  let condition? := (fault.swaps.find? (·.isCondition)).map fun swap => (swap.old, swap.new)
  let (before, after) := condition?.getD (fault.before, fault.after)
  .forallE `before before after .default

/-- Leaves out what the types in a caller repeat of a definition whose own faults are in the list. -/
private def withoutRepeated (faults : Array (Name × Fault × Expr)) : MetaM (Array (Name × Fault × Expr)) := do
  unless faults.any (·.2.1.isImplicit) do return faults
  let own ← (faults.filter (!·.2.1.isImplicit)).mapM fun (_, fault, _) => closed fault fault.asChange
  faults.filterM fun (_, fault, _) => do
    if fault.fits || !fault.isImplicit then return true
    let change ← closed fault fault.asChange
    return !(← own.anyM (isSameElsewhere · change))

/-- The parts of the model with a fault, each once. -/
private structure Parts where
  all : Array (Name × Part) := #[]
  /-- What each part is, and its text. -/
  texts : Array (String × String) := #[]
  /-- For each part that has a fault which does not fit, those that say the same. -/
  same : Array (Array Nat) := #[]

/-- The parts that a fault is one of, its own first. A fault in `isFree` is also one of the condition
`isFree n`. -/
private def Parts.of (parts : Parts) (site : Name) (fault : Fault) : Array Nat :=
  let index? (part : Part) := parts.all.findIdx? (· == (site, part))
  let own := (#[fault.own] ++ fault.parts).filterMap index?
  let isCall (part : Part) := part.position?.isNone && match part.term.getAppFnArgs with
    | (``Eq, #[_, value, .const ``Bool.true _]) => value.getAppFn.constName? == some site
    | _ => false
  let calls := (Array.range parts.all.size).filter fun index => isCall parts.all[index]!.2
  (if fault.fits then own ++ calls else own).toList.eraseDups.toArray

/-- A literal means little without the call around it. -/
private def Part.text (part : Part) (fault : Fault) : MetaM String := do
  let whole ← shown part.term
  if part.position?.isNone || (whole.length ≤ 80 && !whole.contains '\n') then return whole
  shown fault.before

/-- What a person can do about a part without a compared fault depends on this. -/
private def Fault.kindOfPart (fault : Fault) : String :=
  if fault.kind matches .wrongCase .. then "case"
  else if fault.own.position?.isNone && fault.swaps.any (·.isCondition) then "condition"
  else "value"

private def readParts (space : Name) (faults : Array (Name × Fault × Expr)) : MetaM Parts := do
  let mut all := #[]
  let mut texts := #[]
  let mut terms := #[]
  let mut unfit := #[]
  for (site, fault, _) in faults do
    let part := fault.own
    let index ← match all.findIdx? (· == (site, part)) with
      | some index => pure index
      | none => do
        all := all.push (site, part)
        texts := texts.push (fault.kindOfPart, ← inside space fault (part.text fault))
        terms := terms.push (← closed fault part.term)
        pure (all.size - 1)
    unless fault.fits || unfit.contains index do unfit := unfit.push index
  let same ← (Array.range all.size).mapM fun index => do
    unless unfit.contains index do return #[index]
    (Array.range all.size).filterM fun other =>
      if index == other then return true
      else if all[index]!.2.position? != all[other]!.2.position? then return false
      else isSameElsewhere terms[index]! terms[other]!
  return { all, texts, same }

/-! ## Places that no input reaches

A model can refuse after 300 calls, while no tried input has as many. Then no fault around that limit
shows, and they are all undecided, like the faults that change nothing. To tell the two apart, the
unchanged model runs with a flag at each place: where a condition holds, where it does not, and in each
case of a `match` (`Fault.isMark`). If no input raises the flag, no suite has tested what the model
says there. The inputs are those that every run compares and those found from them, so the result
does not depend on what this run drew. -/

/-- What tells one place from another in the same definition: the same for a mark and for the faults that
only an input at this place can show. -/
private def seenKey? (env : Environment) (site : Name) (fault : Fault) : IO (Option (Name × String × Expr × Expr)) := do
  let some kind := (match fault.kind with
    | .seen true | .alwaysFalse => some "holds"
    | .seen false | .alwaysTrue => some "does not hold"
    | .seenCase number _ | .wrongCase number _ => some (toString number)
    | _ => none) | return none
  let terms := return (← closed fault fault.before, ← fault.subject?.elim (pure (mkConst ``True)) (closed fault))
  return (← inEnvironment env terms).toOption.map fun ((before, subject), _) => (site, kind, before, subject)

/-- Whether an input raises the flag of `mark`. `none` when the marked model does not run. -/
private unsafe def Scoring.isReached? (scoring : Scoring) (tag : String) (site : Name) (mark : Fault) (term : Expr) :
    IO (Option Bool) := do
  unless mark.fits do return none
  let .done marked _ ← scoring.prepared.compile tag site term | return none
  leavable do
    if (← scan 1 0 marked (scoring.fixed.map fun (compared, probe) => ({ compared with suites := 1 }, probe))).witness?.isSome then
      return true
    return (← scoring.search site mark marked).witness?.isSome

/-- Whether a longer input can be all that it takes to get to the limit in a place. That is so in a stateful
model, where the state grows with each step, and where `evaluate` itself looks at its input. A limit
of what another function computes can be out of reach, as `length > 8` is for the bytes of any number up to
2 ^ 53, and then no test would help. -/
private def canGrow (spec : Spec) (model : Model) (env : Environment) (key : Name × String × Expr × Expr) : IO Bool := do
  let (site, _, condition, subject) := key
  let isOwn (name : Name) := model.definitions.contains (sourceName name) && !env.isProjectionFn name
  return !spec.generated.isEmpty ||
    (site == model.evaluate && !(condition.getUsedConstants ++ subject.getUsedConstants).any isOwn)

/-- Names each place that no input reaches. `shown` are those that a noticed or missed fault proves. -/
private unsafe def Scoring.reportUnreached (scoring : Scoring) (env : Environment)
    (marks : Array (Name × Fault × Expr)) (shown : Std.HashSet (Name × String × Expr × Expr)) : IO Unit := do
  let mut reached := shown
  let mut open' := #[]
  for ((site, mark, term), index) in marks.zipIdx do
    let some key ← seenKey? env site mark | continue
    if reached.contains key then continue
    -- The caller sees that the program goes on.
    print "searched" [("spec", scoring.spec.id)]
    let isReached? ← scoring.isReached? s!"mark{index}" site mark term
    match isReached? with
    | some true => reached := reached.insert key
    | some false => unless open'.any (·.1 == key) do open' := open'.push (key, mark)
    -- Where a mark does not fit, neither do the faults, and the part of those has no test.
    | none => pure ()
  for (key, mark) in open' do
    if reached.contains key then continue
    let isLimit ← if mark.isLimit then canGrow scoring.spec scoring.prepared.model env key else pure false
    let texts := match ← inEnvironment env (describe scoring.spec.module mark) with
      | .ok (texts, _) => texts
      | .error _ => []
    print "unreached" <| [("spec", toJson scoring.spec.id), ("isLimit", toJson isLimit)] ++ place scoring.spec env key.1 ++ texts

/-! ## Calls that no fault says anything about

The program changes operators, conditions, cases and constants. It does not know what a mistake looks
like in most functions of Lean, such as `Nat.gcd a b`. If no fault inside or around such a call was compared, the
caller names it, so that no part of the model is silent. -/

/-- The calls that have no fault of their own, each with the faults that count for it: those inside of it,
and those that change an expression around it. `inside` names the other calls around it. If the caller
names one of those, that is enough. -/
private def openCalls (spec : Spec) (env : Environment) (calls : Array (Name × Fault × Expr))
    (all : Array (Name × Fault)) (tried : Array (Name × Fault)) : IO (Array Json) := do
  let mut seen : Std.HashSet (Name × Expr) := {}
  let mut found := #[]
  for (site, call, _) in calls do
    if seen.contains (site, call.before) then continue
    seen := seen.insert (site, call.before)
    -- Its own fault is in the counts, whatever became of it.
    unless all.any fun (other, fault) => other == site && fault.before == call.before do
      found := found.push (site, call)
  let positions (test : Name × Fault → Bool) (list : Array (Name × Fault)) :=
    (Array.range list.size).filter fun index => test list[index]!
  found.mapM fun (site, call) => do
    -- `Fault.parts` also goes through the functions that a term holds, unlike a look into the term.
    let isIn (term : Expr) := call.parts.any (·.term == term) || copies call.before term > 0
    let related := positions (fun (other, fault) =>
      other == site && (isIn fault.before || fault.parts.any (·.term == call.before))) tried
    let outer := positions (fun (other, outer) => other == site && outer.before != call.before && isIn outer.before) found
    let function := (call.before.getAppFn.constName?.map toString).getD ""
    let texts := match ← inEnvironment env (describe spec.module call) with
      | .ok (texts, _) => texts
      | .error _ => []
    return Json.mkObj <| [("function", .str function), ("faults", toJson related), ("inside", toJson outer)] ++ place spec env site ++ texts

/-! ## Callers of a definition with another type -/

/-- The parts in which two types of the same shape differ. With a `depth` they are the parts of those. -/
private partial def differences (old new : Expr) (depth : Nat) : Array (Expr × Expr) :=
  if old == new then #[] else
    let isSameShape := old.isApp && new.isApp && old.getAppFn == new.getAppFn && old.getAppNumArgs == new.getAppNumArgs
    if depth == 0 || !isSameShape then #[(old, new)] else
      (old.getAppArgs.zip new.getAppArgs).flatMap fun (old, new) => differences old new (depth - 1)

/-- `term` of a definition that calls some of `changes`, each with its old and its new type. What a type
in `term` repeats of the type of a call changes with it. -/
private def withTypesOfCalls (changes : Array (Name × Expr × Expr)) (depth : Nat) (term : Expr) : MetaM Expr := do
  let known ← IO.mkRef #[]
  Meta.transform term (pre := fun part => do
    let calls ← IO.mkRef #[]
    part.forEach fun call => do
      unless call.isApp || call.isConst do return
      if call.hasLooseBVars then return
      if (call.getAppFn.constName?.any fun name => changes.any (·.1 == name)) then calls.modify (·.push call)
    let mut part := part
    for call in ← calls.get do
      let some (_, old, new) := changes.find? fun change => some change.1 == call.getAppFn.constName? | continue
      -- A call with fewer arguments is inside a whole one.
      let args := call.getAppArgs
      if args.size < old.getForallBinderNames.length || (← known.get).contains call then continue
      known.modify (·.push call)
      let args := args.extract 0 old.getForallBinderNames.length
      for (old, new) in differences (← instantiateForall old args) (← instantiateForall new args) depth do
        part := part.replace fun term => if term == old then some new else none
    return .continue part)

/-- The changed definition `site`, together with what its callers need to keep their types right. `none`
when a caller does not fit. See `differences` for `depth`. -/
private def withCallersAt? (source : Environment) (model : Model) (site : Name) (old type body : Expr)
    (depth : Nat) : MetaM (Option Expr) := do
  let mut found := #[(site, type, body)]
  let mut types := #[(site, old, type)]
  let mut pending := (model.pathTo site).filter (· != site)
  while !pending.isEmpty do
    -- A definition comes after those that it calls.
    let some name := pending.find? fun name =>
        (model.calls.getD name #[]).all fun used => used == name || !pending.contains used
      | return none
    pending := pending.erase name
    let some (info, body) := bodyOf source name | continue
    let changed := types
    unless body.getUsedConstants.any fun used => changed.any (·.1 == sourceName used) do continue
    let type ← withTypesOfCalls changed depth info.type
    let body ← withTypesOfCalls changed depth body
    let isRight ← withLocalDeclsD (changed.map fun (name, _, type) => (name, fun _ => pure type)) fun copies => do
      let toCopies (term : Expr) := term.replace fun
        | .const used _ => (changed.findIdx? (·.1 == used)).map (copies[·]!)
        | _ => none
      fits (toCopies body) (toCopies type)
    unless isRight do return none
    found := found.push (name, type, body)
    if type != info.type then types := types.push (name, info.type, type)
  return some (several found)

/-- `term`, made by `several`, with the callers. -/
private def withCallers? (source : Environment) (model : Model) (term : Expr) : MetaM (Option Expr) := do
  let some (site, type, body) := (separate term)[0]? | return some term
  let some info := source.find? site | return none
  unless info.levelParams.isEmpty do return none
  for depth in [1, 2] do
    let found? ← try withCallersAt? source model site info.type type body depth catch _ => pure none
    if found?.isSome then return found?
  return none

/-- Each of `faults`, with its callers if it needs another type of `site`. -/
private def withCallers (source : Environment) (model : Model) (body : Expr) (faults : Faults) :
    MetaM Faults :=
  faults.mapM fun (fault, term) => do
    let some term ← withCallers? source model term
      | return ({ fault with fits := false, alone? := none }, body)
    let alone? ← fault.alone?.bindM fun (alone, always) => do
      let some alone ← withCallers? source model alone | return none
      return (← withCallers? source model always).map (alone, ·)
    return ({ fault with alone? }, term)

/-- The faults of the model, without those that change nothing and those that say the same. One that
does not fit is in the list, too. `generated` are definitions that `compile` writes and `verify`
compares with their text, so no person can get them wrong. The second list holds the marks and the
calls of Lean's functions. -/
private def listFaults (prepared : Prepared) (generated : Array Name) :
    IO (Except String (Array (Name × Fault × Expr) × Array (Name × Fault × Expr))) := do
  let { source, model, .. } := prepared
  let mut found := #[]
  let mut marks := #[]
  for site in model.definitions do
    if generated.contains site || isDerived source site then continue
    let some (info, body) := bodyOf source site | continue
    -- A type or a proposition is not computed.
    let faults := do
      if ← isTypeFormerType info.type then return #[]
      withCallers source model body (← bodyFaults site info.type body)
    match ← inEnvironment source faults (heartbeats := 400000) with
    | .error error => return .error s!"cannot read {site}: {error}"
    | .ok (faults, _) =>
      let (own, faults) := faults.partition (!·.1.isChange)
      -- What only repeats a type need not run.
      marks := marks ++ (own.filter (!·.1.isImplicit)).map fun (mark, term) => (site, mark, term)
      let mut seen : Std.HashSet Expr := .ofArray #[body]
      for (fault, term) in faults do
        -- An implicit argument repeats what the type of another argument says.
        let isRepeated := fault.isImplicit && faults.any fun (other, _) =>
          !other.isImplicit && other.before == fault.before && other.after == fault.after
        if isRepeated || (fault.fits && seen.contains term) then continue
        seen := seen.insert term
        found := found.push (site, fault, term)
  return (← inEnvironment source (withoutRepeated found) (heartbeats := 400000)).map fun (faults, _) => (faults, marks)

/-- Checks that the copies compute what the oracle does. Without that a score would mean nothing. An
input that the model cannot finish is left out, unless every run compares it. -/
private unsafe def checkCopies (spec : Spec) (model : Runnable) (compared : Array Compared) :
    IO (Except String (Array (Compared × Probe))) := do
  let probes ← IO.mkRef #[]
  let error? ← leavable do
    for one in compared do
      let input := one.input.compress
      match ← probe? model one.input with
      | none => if spec.known && one.everyRun then return some s!"the model takes too many steps for the input {input}"
      | some (.error message) => return some s!"a copy of the model refuses the input {input}: {message}"
      | some (.ok probe) =>
        -- One number can be printed in several ways.
        let same := probe.expected == one.answer || (Json.parse probe.expected).toOption.any (·.compress == one.answer)
        unless same do return some s!"a copy of the model and the oracle answer the input {input} differently"
        probes.modify (·.push (one, probe))
    return none
  let waits := error?.isNone && spec.known && compared.any (·.everyRun)
  if let some error := error?.join <|> if waits then some "the model takes too many steps for one of its inputs" else none then
    return .error error
  let probes ← probes.get
  if probes.isEmpty && !compared.isEmpty && !spec.known then
    return .error "the model takes too many steps for the compared inputs"
  return .ok probes

/-- A fault that every run shows with the same input. -/
private structure Shown where
  index : Nat
  input : Json
  /-- Holds the changed model, unless an earlier process compiled it. -/
  env? : Option Environment

/-- What is left of a score for the check of the rules. -/
private unsafe structure Scored where
  scoring : Scoring
  isProject : Name → Bool
  faults : Array (Name × Fault × Expr)
  shown : Array Shown

/-- Scores one spec. Returns how many calls ran out of steps. `next` runs after the score is
complete, so that nothing it does can change it. -/
private unsafe def score (env : Environment) (isProject : Name → Bool) (spec : Spec) (stopped : Nat)
    (next : Scored → IO Nat) : IO Nat := do
  print "start" [("spec", spec.id)]
  let unavailable (reason : String) := do
    print "unavailable" [("spec", spec.id), ("reason", .str reason)]
    return stopped
  let prepared ← match ← prepare env isProject spec.module with
    | .ok prepared => pure prepared
    | .error error => return ← unavailable error
  let (model, prepared) ← match ← prepared.compileBase with
    | .ok compiled => pure compiled
    | .error error => return ← unavailable s!"a copy of the model does not compile: {error}"
  let prepared := { prepared with allowsNoProofs := ← prepared.mayDropProofs }
  let (everyRun, drawn) := spec.compared.partition (·.everyRun)
  let fixed ← match ← checkCopies spec model everyRun with
    | .ok probes => pure probes
    | .error reason => return ← unavailable reason
  -- The caller leaves these inputs out when the process ends here.
  print "drawn" [("spec", spec.id)]
  let rest ← match ← checkCopies spec model drawn with
    | .ok probes => pure probes
    | .error reason => return ← unavailable reason
  let (faults, others) ← match ← listFaults prepared spec.generated with
    | .ok found => pure found
    | .error error => return ← unavailable error
  let (calls, marks) := others.partition (·.2.1.kind matches .called)
  let parts ← match ← inEnvironment env (readParts spec.module faults) (heartbeats := 400000) with
    | .ok (parts, _) => pure parts
    | .error error => return ← unavailable s!"cannot read the parts of the model: {error}"
  let faults := faults.map fun (site, fault, term) => (site, fault, term, parts.of site fault)
  let unfit := faults.filter (!·.2.1.fits)
  let kept := if faults.size ≤ maxFaults then faults else Id.run do
    let mut chosen := (Array.range maxFaults).map fun index => index * faults.size / maxFaults
    -- Each part with a fault that does not fit gets some that do.
    for part in (unfit.filterMap (·.2.2.2[0]?)).toList.eraseDups do
      let tests := (Array.range faults.size).filter fun index =>
        faults[index]!.2.1.fits && faults[index]!.2.2.2.any (parts.same[part]!.contains ·)
      chosen := chosen ++ tests.extract 0 maxTests
    return (chosen.qsort (· < ·)).toList.eraseReps.toArray.map (faults[·]!)
  print "spec" [("spec", spec.id), ("found", faults.size), ("kept", kept.size),
    ("parts", .arr <| (parts.texts.zip parts.same).map fun ((kind, text), same) =>
      Json.mkObj [("kind", kind), ("text", text), ("same", toJson same)]),
    ("calls", .arr (← openCalls spec env calls (faults.map fun (site, fault, _) => (site, fault)) (kept.map fun (site, fault, _) => (site, fault)))),
    ("unfit", .arr <| unfit.map fun (site, _, _, own) => Json.mkObj <| ("parts", toJson own) :: place spec env site)]
  let inputs := fixed.map (·.2.input)
  let some limit ← findLimit spec model inputs
    | return ← unavailable "the model takes too many steps for small numbers"
  let (numbers, texts) := literals prepared.model prepared.source
  let pool := Pool.ofInputs numbers texts inputs limit
  let mut searched := #[]
  let mut known : Std.HashSet (Name × Expr × Expr) := {}
  for (site, fault, _) in faults do
    let some (alone, always) := fault.alone? | continue
    if known.contains (site, alone, always) then continue
    known := known.insert (site, alone, always)
    searched := searched.push (site, alone, always)
  let scoring := {
    spec, prepared, model, fixed, rest, inputs, pool, conditions := searched
    variations := ← IO.mkRef none, edges := ← IO.mkRef {}, steps := ← IO.mkRef none : Scoring }
  let mut stopped := stopped
  let mut shown := spec.shown.map fun (index, input) => { index, input, env? := none : Shown }
  let mut seen := {}
  for index in [spec.nextFault:kept.size] do
    if stopped ≥ maxStopped then
      print "restart" [("spec", spec.id), ("index", index)]
      IO.Process.exit 0
    let (site, fault, term, own) := kept[index]!
    printFault spec env index site fault own
    if !fault.fits then
      printStatus "result" spec index (.undecided "doesNotFit")
      continue
    let status ← match ← prepared.compile s!"fault{index}" site term with
      | .rejected => pure (.undecided "rejected")
      | .failed => pure (.undecided "notBuilt")
      | .done changed env =>
        let status ← scoring.judge site fault changed (printStatus "partly" spec index)
        if ← isWaiting then stopped := stopped + 1
        if let .found _ _ true witness := status then
          shown := shown.push { index, input := witness.input, env? := some env }
        pure status
    printStatus "result" spec index status
    if status matches .found .. then
      if let some key ← seenKey? env site fault then seen := seen.insert key
  -- With all inputs there are, a place that none reaches does not matter.
  unless spec.complete do scoring.reportUnreached env marks seen
  print "done" [("spec", spec.id)]
  let faults := kept.map fun (site, fault, term, _) => (site, fault, term)
  return stopped + (← next { scoring, isProject, faults, shown })

private unsafe def runWith (next : Scored → IO Nat) (args : List String) : IO UInt32 := do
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
    stopped ← score env isProject spec stopped next
  print "complete" []
  -- Threads that ran out of steps never end.
  IO.Process.exit 0

end Strength
