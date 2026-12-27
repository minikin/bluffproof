/-! The source check. It runs before the build and imports only toolchain modules, so nothing in
the project runs here. Every file may hold only the commands on a short list. None of them can
add syntax, so Lean reads each file during the build the same way as this program does. -/

open Lean

private structure SourceFile extends Source.File where
  module? : Option Name
  header : Source.Header

private def readModule? (file : Json) : Except String (Option Name) := do
  match file.getObjValD "module" with
  | .null => pure none
  | value => some <$> readName value

/-- The toolchain modules a file imports, also through other project files. -/
private partial def toolchainImports (files : Array SourceFile) (isToolchain : Name → Bool)
    (file : SourceFile) : NameSet := Id.run do
  let mut found : NameSet := {}
  let mut seen : Std.HashSet String := {}
  let mut pending := #[file]
  while let some file := pending.back? do
    pending := pending.pop
    if seen.contains file.path.toString then continue
    seen := seen.insert file.path.toString
    for { module, .. } in file.header.imports do
      if isToolchain module then found := found.insert module
      else
        pending := pending ++ files.filter fun file => file.module? == some module
  return found

unsafe def main (args : List String) : IO UInt32 := do
  let [path] := args | throw <| IO.userError "expected one input file"
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let toolchainLib : System.FilePath := ← IO.ofExcept do (← json.getObjVal? "toolchainLib").getStr?
  searchPathRef.set [toolchainLib]
  let rawFiles ← IO.ofExcept do (← json.getObjVal? "files").getArr?
  let parsedFiles ← IO.ofExcept (Source.readFiles json)
  let files ← (parsedFiles.zip rawFiles).mapM fun (file, raw) => do
    let module? ← IO.ofExcept (readModule? raw)
    let header ← Source.readHeader file
    return { file with module?, header : SourceFile }
  let mut toolchain : NameSet := {}
  for { module, .. } in files.flatMap (·.header.imports) do
    if isModuleName module && (← SearchPath.findModuleWithExt [toolchainLib] "olean" module).isSome then
      toolchain := toolchain.insert module
  let mut environments : Std.HashMap String Environment := {}
  for file in files, position in [0:files.size] do
    let refuse (line : Nat) (refusal : Source.Refusal) : IO Unit :=
      emit "refused" [("file", position), ("line", line), ("construct", .str refusal.construct),
        ("fix", .str refusal.fix)]
    if file.header.isPrelude then
      refuse 1 { construct := "`prelude`", fix := "Remove it, so that the file starts from Lean's own definitions." }
    for { module, .. } in file.header.imports do
      unless isModuleName module do
        let place := (file.header.«syntax».find? (·.getId == module)).bind (·.getPos?)
        refuse (file.header.input.fileMap.toPosition (place.getD 0)).line
          { construct := s!"import {module}", fix := "Import a module by its name. Through this one, Lean or its checker could read a compiled file that nothing checks." }
    let imports := toolchainImports files toolchain.contains file
    let key := toString (imports.toList.map toString)
    let env ← match environments[key]? with
      | some env => pure env
      | none =>
        -- Lean takes this permission back after each import.
        enableInitializersExecution
        let env ← importModules (imports.toArray.map fun module => { module }) {} (loadExts := true)
        environments := environments.insert key env
        pure env
    let lineAt (stx : Syntax) : Nat :=
      file.header.input.fileMap.toPosition (stx.getPos?.getD 0) |>.line
    let examples ← IO.mkRef 0
    let loops ← IO.mkRef 0
    let error? ← Source.forCommands file.header env {} fun state command => do
      Source.forDeclarations state file.header command fun state command => do
        if command[1].isOfKind ``Parser.Command.theorem then
          let name := Source.fullName state.scopes.head! command[1][1][0].getId
          emit "theorem" [("file", position), ("line", lineAt command[1]), ("name", jsonName name),
            ("private", Source.isPrivate command)]
      examples.modify (· + Source.examples command)
      if file.isEntry && (command.find? (·.isOfKind ``Parser.Command.partial)).isSome then
        loops.modify (· + 1)
      for (stx, refusal) in Source.commandRefusals file.toFile command ++ Source.refusals command do
        refuse (lineAt stx) refusal
    if (← loops.get) > 1 then
      refuse 1 { construct := "a second `partial` definition", fix := "Only the read loop of the oracle may be `partial`." }
    if let some (line, text) := error? then
      emit "unparsed" [("file", position), ("line", line), ("error", .str text)]
    emit "file" [("file", position), ("examples", ← examples.get)]
  emit "complete" [("files", files.size)]
  return 0
