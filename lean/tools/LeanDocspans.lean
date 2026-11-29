/-
The oracle for the comment lexer of `tools/check_citations.py`: Lean's own parsers.

For every file whose path is read from standard input (one per line), the file is parsed with
Lean's parsers for the module header and for commands, driven as `Lean.Elab.Frontend` drives them,
but without elaboration. So that files parse without elaboration, the commands that change what
the parser accepts are interpreted from their syntax alone, by the rules of
`Lean.Elab.BuiltinCommand` and `Lean.Elab.Open`: `namespace` and `section` open a scope, `end`
closes as many scopes as its name has parts, entering a namespace and `open X`, `open scoped X`,
`open X hiding ...` activate the scoped syntax of the namespaces, and `open X (a b)` does not.
A file is a test case exactly when no parser reports an error; files that need elaboration before
they parse (notations defined in the same file, for instance) are skipped. The byte positions are
printed at which Lean's parser finds the opening token of a documentation comment (slash, minus,
minus; or slash, minus, bang):

    D <path> <position>...
    E <path>            (some parser reports an error; the file is not a test case)

Positions refer to the file with line ends normalized to line feeds, as in Lean. The first
argument is the module whose declarations and syntax the parsers are to know: `Mathlib` for the
files of Mathlib, `IntervalNumbers` for the files of this library. Build and run from `lean/`:

    lake build lean_docspans
    lake exe lean_docspans Mathlib < paths.txt

`tools/check_lexer.py` runs this tool and compares its output with the lexer.
-/
import Lean

open Lean

/-- The positions of the atoms that open a documentation comment (slash, minus, minus; or slash,
minus, bang) in a syntax tree. -/
partial def docStarts (stx : Syntax) : Array String.Pos.Raw := Id.run do
  if stx.isAtom then
    let v := stx.getAtomVal
    if v == "/--" || v == "/-!" then
      if let some p := stx.getPos? (canonicalOnly := true) then
        return #[p]
    return #[]
  let mut out := #[]
  for a in stx.getArgs do
    out := out ++ docStarts a
  return out

/-- Run one of Lean's parsers on the input at a position. `none` if it reports an error. -/
def runParser (inputCtx : Parser.InputContext) (pmctx : Parser.ParserModuleContext)
    (tokens : Parser.TokenTable) (p : Parser.ParserFn) (pos : String.Pos.Raw) :
    Option (Parser.ParserState × Syntax) :=
  let s := p.run inputCtx pmctx tokens { cache := Parser.initCacheForInput inputCtx.inputString, pos }
  if s.errorMsg.isSome || !s.recoveredErrors.isEmpty then none
  else if s.stxStack.isEmpty then none
  else some (s, s.stxStack.back)

/-- What the commands before a position let the parser accept: the environment, with the scoped
syntax activated so far, the current namespace and the open declarations. -/
structure Scope where
  env : Environment
  currNamespace : Name := .anonymous
  openDecls : List OpenDecl := []

/-- The identifiers that are direct children of a syntax node. -/
def idents (stx : Syntax) : Array Name :=
  stx.getArgs.filterMap fun a => if a.isIdent then some a.getId else none

/-- Open namespaces, as `Lean.Elab.Open.elabOpenDecl` does: resolve each name to namespaces,
activate their scoped syntax in the environment, and with `addOpenSimple` also open them for
name resolution. -/
def openNamespaces (scope : Scope) (addOpenSimple : Bool) (ids : Array Name) : Scope := Id.run do
  let mut env := scope.env
  let mut openDecls := scope.openDecls
  for id in ids do
    for ns in ResolveName.resolveNamespace env scope.currNamespace openDecls id do
      if addOpenSimple then openDecls := OpenDecl.simple ns [] :: openDecls
      env := Parser.parserExtension.activateScoped env ns
  return { scope with env, openDecls }

/-- What one command changes for the parsing of the commands after it: the current scope and the
scopes that enclose it, outermost first. -/
def updateScope (scope : Scope) (saved : List Scope) (stx : Syntax) : Scope × List Scope :=
  Id.run do
  let kind := stx.getKind
  if kind.toString.endsWith "namespace" then
    -- entering `A.B` activates the scoped syntax of `A` and of `A.B`
    let mut inner := scope
    let mut ns := scope.currNamespace
    for part in ((idents stx)[0]?.getD Name.anonymous).components do
      ns := ns.append part
      inner := openNamespaces inner (addOpenSimple := false) #[ns]
    return ({ inner with currNamespace := ns }, saved ++ [scope])
  if kind.toString.endsWith "ection" then return (scope, saved ++ [scope])
  if kind == `Lean.Parser.Command.«end» then
    -- `end A.B` closes two scopes, `end` one
    let k := match (idents stx)[0]? with | some id => id.getNumParts | none => 1
    let m := saved.length
    let k := min k m
    return (if k == 0 then scope else (saved[m - k]?).getD scope, saved.take (m - k))
  if kind == `Lean.Parser.Command.open then
    let mut inner := scope
    for d in stx.getArgs do
      -- `open ... in cmd` changes nothing for the commands after it
      if d.getArgs.any fun a => a.isAtom && a.getAtomVal == "in" then continue
      if d.isOfKind ``Lean.Parser.Command.openSimple then
        inner := openNamespaces inner (addOpenSimple := true) (idents d[0])
      else if d.isOfKind ``Lean.Parser.Command.openScoped then
        inner := openNamespaces inner (addOpenSimple := false) (idents d[1])
      else if d.isOfKind ``Lean.Parser.Command.openHiding then
        inner := openNamespaces inner (addOpenSimple := false) (idents d[0])
    return (inner, saved)
  return (scope, saved)

/-- Parse a whole module: the header, then the commands one by one. Fails with the position and
the first error message if any of them reports an error or consumes nothing. -/
def parseModule (env : Environment) (inputCtx : Parser.InputContext) :
    Except (String.Pos.Raw × String) (Array Syntax) := Id.run do
  let headerFn := Parser.andthenFn Parser.whitespace Parser.Module.header.fn
  let commandFn :=
    Parser.andthenFn Parser.whitespace (Parser.withPosition Lean.Parser.commandParser).fn
  let base : Parser.ParserModuleContext := { env := env, options := {} }
  let input := inputCtx.inputString
  let s := headerFn.run inputCtx base (Parser.Module.updateTokens (Parser.getTokenTable env))
    (Parser.mkParserState input)
  if s.errorMsg.isSome then
    return .error (0, s!"header: {(s.errorMsg.map toString).getD ""}")
  let some (_, header) := runParser inputCtx base (Parser.Module.updateTokens (Parser.getTokenTable env))
      headerFn 0
    | return .error (0, "header")
  let mut pos := s.pos
  let mut stxs := #[header]
  let mut scope : Scope := { env := env }
  let mut saved : List Scope := []
  while !inputCtx.atEnd pos do
    let pmctx : Parser.ParserModuleContext :=
      { env := scope.env, options := {}, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
    let tokens := Parser.getTokenTable scope.env
    let some (s, stx) := runParser inputCtx pmctx tokens commandFn pos
      | let s := commandFn.run inputCtx pmctx tokens
          { cache := Parser.initCacheForInput input, pos }
        return .error (pos, (s.errorMsg.map toString).getD "no progress")
    if s.pos <= pos then return .error (pos, "no progress")
    pos := s.pos
    stxs := stxs.push stx
    (scope, saved) := updateScope scope saved stx
  return .ok stxs

/-- All of a stream, read in blocks. -/
partial def readAll (h : IO.FS.Stream) : IO String := do
  let b ← h.read (65536 : USize)
  if b.isEmpty then return ""
  return String.fromUTF8! b ++ (← readAll h)

/-- This program imports modules at run time, which requires the initializers of Lean to run;
hence it is `unsafe`, like the front end of Lean itself. -/
unsafe def main (args : List String) : IO UInt32 := do
  let some mod := args[0]? | IO.eprintln "usage: lean_docspans MODULE < paths"; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := mod.toName }] {} (loadExts := true)
  let input ← readAll (← IO.getStdin)
  let mut parsed := 0
  let mut failed := 0
  let mut docs := 0
  for line in input.splitOn "\n" do
    let path := line.trimAscii.toString
    if path.isEmpty then continue
    let contents ← IO.FS.readFile path
    let inputCtx := Parser.mkInputContext contents path
    match parseModule env inputCtx with
    | .error (pos, e) =>
      failed := failed + 1
      IO.println s!"E {path}"
      let p := inputCtx.fileMap.toPosition pos
      IO.eprintln s!"{path}:{p.line}:{p.column}: not parsed: {e}"
    | .ok stxs =>
      let ps := (stxs.flatMap docStarts).qsort (fun a b => a.byteIdx < b.byteIdx)
      parsed := parsed + 1
      docs := docs + ps.size
      IO.println s!"D {path} {" ".intercalate (ps.toList.map (fun p => toString p.byteIdx))}"
  IO.eprintln s!"lean_docspans: parsed {parsed} files with {docs} documentation comments; {failed} files not parsed"
  return 0
