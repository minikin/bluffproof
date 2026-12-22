import Lean

/-!
Prints the number and String constants that decide what each model does. An Int constant is
printed as its magnitude.

Usage: `lake env lean --run model_constants.lean <packages dir> <module>...`

For each module it reads the elaborated `<module>.evaluate`, every project definition that
`evaluate` reaches, and the statement of every theorem in the module and in the project modules
it imports. Modules of Lean and of downloaded packages are not searched. Closed arithmetic such
as `10 * 60` contributes its value and its literals.
-/

open Lean

namespace Bluffproof.ModelConstants

/-- The largest Nat a neighbour of which still fits the JSON-safe range. -/
def maxNat : Nat := 9007199254740992

structure Found where
  nats : Std.TreeSet Nat := {}
  strings : Std.TreeSet String := {}

structure Search where
  env : Environment
  /-- Whether each imported module belongs to the project. -/
  project : Array Bool

def Search.projectConst? (s : Search) (name : Name) : Option ConstantInfo := do
  let idx ← s.env.getModuleIdxFor? name
  guard (s.project[idx.toNat]?.getD false)
  s.env.find? name

/-- The value of a closed Nat expression built from literals, arithmetic and project
definitions. `fuel` bounds the unfolding, so a recursive definition gives `none`. -/
partial def Search.evalNat (s : Search) (fuel : Nat) (e : Expr) : StateM Nat (Option Nat) := do
  if fuel == 0 || (← get) == 0 then return none
  modify (· - 1)
  let eval := s.evalNat (fuel - 1)
  let binary (op : Nat → Nat → Option Nat) (a b : Expr) : StateM Nat (Option Nat) := do
    let some x ← eval a | return none
    let some y ← eval b | return none
    return op x y
  let small (op : Nat → Nat → Nat) (x y : Nat) := if y ≤ 64 && x ≤ maxNat then some (op x y) else none
  let pure2 (op : Nat → Nat → Nat) (x y : Nat) := some (op x y)
  if let .lit (.natVal n) := e then return some n
  if let .mdata _ inner := e then return ← eval inner
  if let .letE _ _ value body _ := e then return ← eval (body.instantiate1 value)
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[.const ``Nat _, n, _]) => eval n
  | (``Nat.zero, #[]) => return some 0
  | (``Nat.succ, #[a]) => return (← eval a).map (· + 1)
  | (``Nat.pred, #[a]) => return (← eval a).map (· - 1)
  | (``HAdd.hAdd, #[.const ``Nat _, _, _, _, a, b]) | (``Nat.add, #[a, b]) => binary (pure2 (· + ·)) a b
  | (``HSub.hSub, #[.const ``Nat _, _, _, _, a, b]) | (``Nat.sub, #[a, b]) => binary (pure2 (· - ·)) a b
  | (``HMul.hMul, #[.const ``Nat _, _, _, _, a, b]) | (``Nat.mul, #[a, b]) => binary (pure2 (· * ·)) a b
  | (``HDiv.hDiv, #[.const ``Nat _, _, _, _, a, b]) | (``Nat.div, #[a, b]) => binary (pure2 (· / ·)) a b
  | (``HMod.hMod, #[.const ``Nat _, _, _, _, a, b]) | (``Nat.mod, #[a, b]) => binary (pure2 (· % ·)) a b
  | (``HPow.hPow, #[.const ``Nat _, .const ``Nat _, _, _, a, b]) | (``Nat.pow, #[a, b]) => binary (small (· ^ ·)) a b
  | (``HShiftLeft.hShiftLeft, #[.const ``Nat _, _, _, _, a, b]) | (``Nat.shiftLeft, #[a, b]) =>
    binary (small (· <<< ·)) a b
  | (``Min.min, #[.const ``Nat _, _, a, b]) => binary (pure2 min) a b
  | (``Max.max, #[.const ``Nat _, _, a, b]) => binary (pure2 max) a b
  | (name, args) =>
    match s.projectConst? name with
    | some (.defnInfo info) =>
      let .const _ levels := e.getAppFn | return none
      let body := info.value.instantiateLevelParams info.levelParams levels
      let applied := body.beta args
      if applied == e then return none else eval applied
    | _ => return none

/-- `evalNat` for Int, whose casts, negation and signed arithmetic have their own terms. -/
partial def Search.evalInt (s : Search) (fuel : Nat) (e : Expr) : StateM Nat (Option Int) := do
  if fuel == 0 || (← get) == 0 then return none
  modify (· - 1)
  let eval := s.evalInt (fuel - 1)
  let nat (a : Expr) : StateM Nat (Option Int) := do
    return (← s.evalNat (fuel - 1) a).map Int.ofNat
  let binary (op : Int → Int → Int) (a b : Expr) : StateM Nat (Option Int) := do
    let some x ← eval a | return none
    let some y ← eval b | return none
    return some (op x y)
  if let .mdata _ inner := e then return ← eval inner
  if let .letE _ _ value body _ := e then return ← eval (body.instantiate1 value)
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[.const ``Int _, .lit (.natVal n), _]) => return some (Int.ofNat n)
  | (``Int.ofNat, #[a]) | (``Nat.cast, #[.const ``Int _, _, a])
  | (``NatCast.natCast, #[.const ``Int _, _, a]) => nat a
  | (``Int.negSucc, #[a]) => return (← nat a).map (- · - 1)
  | (``Neg.neg, #[.const ``Int _, _, a]) | (``Int.neg, #[a]) => return (← eval a).map (- ·)
  | (``HAdd.hAdd, #[.const ``Int _, _, _, _, a, b]) | (``Int.add, #[a, b]) => binary (· + ·) a b
  | (``HSub.hSub, #[.const ``Int _, _, _, _, a, b]) | (``Int.sub, #[a, b]) => binary (· - ·) a b
  | (``HMul.hMul, #[.const ``Int _, _, _, _, a, b]) | (``Int.mul, #[a, b]) => binary (· * ·) a b
  | (``HDiv.hDiv, #[.const ``Int _, _, _, _, a, b]) => binary (· / ·) a b
  | (``HMod.hMod, #[.const ``Int _, _, _, _, a, b]) => binary (· % ·) a b
  | (``Min.min, #[.const ``Int _, _, a, b]) => binary min a b
  | (``Max.max, #[.const ``Int _, _, a, b]) => binary max a b
  | (``HPow.hPow, #[.const ``Int _, .const ``Nat _, _, _, a, b]) =>
    let some x ← eval a | return none
    let some y ← s.evalNat (fuel - 1) b | return none
    return if y ≤ 64 && x.natAbs ≤ maxNat then some (x ^ y) else none
  | (name, args) =>
    match s.projectConst? name with
    | some (.defnInfo info) =>
      let .const _ levels := e.getAppFn | return none
      let body := info.value.instantiateLevelParams info.levelParams levels
      let applied := body.beta args
      if applied == e then return none else eval applied
    | _ => return none

/-- Adds the literals of `e` and the values of its closed arithmetic to `found`. -/
partial def Search.collect (s : Search) (e : Expr) : StateM (Std.HashSet Expr × Found) Unit := do
  if (← get).1.contains e then return
  modify fun (seen, found) => (seen.insert e, found)
  let addNat (n : Nat) := modify fun (seen, found) =>
    (seen, if n ≤ maxNat then { found with nats := found.nats.insert n } else found)
  let addString (text : String) := modify fun (seen, found) =>
    (seen, { found with strings := found.strings.insert text })
  match e with
  | .lit (.natVal n) => addNat n
  | .lit (.strVal text) => addString text
  | .app (.const ``Char.ofNat _) (.lit (.natVal n)) => addString (Char.ofNat n).toString
  | .app .. | .const .. =>
    if !e.hasLooseBVars then
      if let (some n, _) := (s.evalNat 64 e).run 4096 then addNat n
      else if let (some n, _) := (s.evalInt 64 e).run 4096 then addNat n.natAbs
    if e.isApp then
      s.collect e.getAppFn
      e.getAppArgs.forM s.collect
  | .lam _ type body _ | .forallE _ type body _ => s.collect type; s.collect body
  | .letE _ type value body _ => s.collect type; s.collect value; s.collect body
  | .mdata _ inner | .proj _ _ inner => s.collect inner
  | _ => pure ()

/-- The project modules `root` imports, directly or not, with `root` itself. -/
def Search.closure (s : Search) (root : ModuleIdx) : Array ModuleIdx := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut todo := #[root]
  let mut found := #[]
  while let some idx := todo.back? do
    todo := todo.pop
    if seen.contains idx.toNat || !(s.project[idx.toNat]?.getD false) then continue
    seen := seen.insert idx.toNat
    found := found.push idx
    for imported in s.env.header.moduleData[idx.toNat]!.imports do
      if let some next := s.env.getModuleIdx? imported.module then todo := todo.push next
  return found

def Search.constants (s : Search) (moduleName : Name) : Except String Found := do
  let evaluate := moduleName ++ `evaluate
  let some (.defnInfo _) := s.env.find? evaluate
    | throw s!"{evaluate} is not a definition in the compiled module"
  let some root := s.env.getModuleIdx? moduleName | throw s!"{moduleName} was not imported"
  let mut todo := #[evaluate]
  for idx in s.closure root do
    for name in s.env.header.moduleData[idx.toNat]!.constNames do
      if let some (.thmInfo _) := s.env.find? name then
        unless name.isInternalDetail do todo := todo.push name
  let mut seen : NameSet := {}
  let mut state : Std.HashSet Expr × Found := ({}, {})
  while let some name := todo.back? do
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some info := s.projectConst? name | continue
    -- A proof term holds constants of the proof, not of the rule, so only its statement counts.
    let parts := match info with
      | .defnInfo definition => #[definition.type, definition.value]
      | other => #[other.type]
    for part in parts do
      state := ((s.collect part).run state).2
      todo := todo ++ part.getUsedConstants
  return state.2

def isUnder (dir path : System.FilePath) : Bool :=
  (path.normalize.toString ++ "/").startsWith (dir.normalize.toString ++ "/")

end Bluffproof.ModelConstants

open Bluffproof.ModelConstants in
def main (args : List String) : IO UInt32 := do
  let packages :: modules := args | throw <| IO.userError "expected a packages directory and modules"
  let sysroot ← IO.FS.realPath (← findSysroot)
  let packages ← try IO.FS.realPath packages catch _ => pure packages
  initSearchPath sysroot
  let names := modules.toArray.map String.toName
  let env ← importModules (names.map fun name => { module := name }) {} (loadExts := false)
  let project ← env.header.moduleNames.mapM fun name => do
    let file ← IO.FS.realPath (← findOLean name)
    return !isUnder sysroot file && !isUnder packages file
  let search : Search := { env, project }
  for name in names do
    match search.constants name with
    | .error message => throw <| IO.userError message
    | .ok found =>
      IO.println <| Json.compress <| Json.mkObj [
        ("module", toJson (toString name)),
        ("nats", toJson found.nats.toArray),
        ("strings", toJson found.strings.toArray)]
  return 0
