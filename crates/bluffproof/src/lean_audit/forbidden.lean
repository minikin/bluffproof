
open Lean in
private def isInductiveCtorIdxPair (env : Environment) (idx implementation : Name) : Bool :=
  match idx with
  | .str ind "ctorIdx" =>
    implementation == .str idx "_impl" && match env.find? ind with
    | some (.inductInfo _) => true
    | _ => false
  | _ => false

open Lean in
private def isGeneratedCtorIdxImpl (env : Environment) (name : Name) : Bool :=
  match name with
  | .str idx "_impl" =>
    Compiler.getImplementedBy? env idx == some name && isInductiveCtorIdxPair env idx name
  | _ => false

open Lean Meta in
private def auditForbiddenModules (env : Environment) : MetaM Unit := do
  for (moduleName, moduleData) in env.header.moduleNames.zip env.header.moduleData do
    if (`Init).isPrefixOf moduleName || (`Std).isPrefixOf moduleName || (`Lean).isPrefixOf moduleName then
      continue
    for name in moduleData.constNames do
      let implementedBy := Compiler.getImplementedBy? env name
      if implementedBy.any (fun impl => !isInductiveCtorIdxPair env name impl)
          || isExtern env name
          || isIOUnitRegularInitFn env name || isIOUnitBuiltinInitFn env name
          || (getRegularInitFnNameFor? env name).isSome
          || (getBuiltinInitFnNameFor? env name).isSome
          || (getExportNameFor? env name).isSome || Compiler.hasCSimpAttribute env name then
        IO.println s!"FORBIDDEN_ATTR:{name}"
      match env.find? name with
      | some (.axiomInfo _) => IO.println s!"FORBIDDEN_AXIOM:{name}"
      | some (.opaqueInfo _) => IO.println s!"FORBIDDEN_OPAQUE:{name}"
      | some info =>
        if info.isUnsafe && !isGeneratedCtorIdxImpl env name then
          IO.println s!"FORBIDDEN_UNSAFE:{name}"
      | none => pure ()
