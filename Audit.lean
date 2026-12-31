import Lean
import CoreTests

/-! Run after building the executables. Each defines main, so inspect
their compiled modules in separate environments. -/
open Lean

run_cmd do
  let tests ← getEnv
  let demo ← importModules #[{ module := `CoreDemo }] {}
  let lexical ← importModules #[{ module := `LexicalTests }] {}
  let cli ← importModules #[{ module := `CliTests }] {}
  let surface ← importModules #[{ module := `SurfaceMain }] {}
  let console ← importModules #[{ module := `ConsoleMain }] {}
  let emit ← importModules #[{ module := `EmitMain }] {}
  let runner ← importModules #[{ module := `Linea.Deploy.Runtime }] {}
  let root : System.FilePath := "."
  unless (demo.getModuleIdx? `Linea.Core).isSome do
    throwError "Demo does not exercise the public library"
  let mut count : Nat := 0
  let mut modules : NameSet := {}
  let mut used : NameSet := {}
  for file in ← root.walkDir (fun p => pure (p != root / ".lake")) do
    unless file.extension == some "lean" do continue
    let mod ← moduleNameOfFileName file none
    if mod == `Audit then continue
    let env := if mod == `CoreDemo then demo else if mod == `CliTests then cli else
      if mod == `SurfaceMain then surface else if mod == `ConsoleMain then console else
      if mod == `EmitMain then emit else if mod == `LexicalTests then lexical else tests
    let some i := env.getModuleIdx? mod | throwError "Missing import for {mod}"
    modules := modules.insert mod
    for decl in env.header.moduleData[i.toNat]!.constNames do
      unless env.contains decl do throwError "Missing declaration {decl} from {mod}"
      count := count + 1
      for ax in ← withEnv env (collectAxioms decl) do
        unless ax == `propext || ax == `Quot.sound do
          throwError "{mod}: {decl} depends on {ax}"
        used := used.insert ax
  if count == 0 then throwError "No declarations audited"

  -- Inspect each production root in isolation. Beyond Lean's prelude,
  -- Core can import only audited Core modules. The executables may also
  -- use the rest of Linea, including the parser and standard library.
  let init ← importModules #[{ module := `Init }] {}
  let core ← importModules #[{ module := `Linea.Core }] {}
  for (env, entry, scope) in [(core, `Linea.Core, `Linea.Core),
      (runner, `Linea.Deploy.Runtime, `Linea.Core), (emit, `EmitMain, `Linea),
      (demo, `CoreDemo, `Linea), (surface, `SurfaceMain, `Linea), (console, `ConsoleMain, `Linea)] do
    for mod in env.header.moduleNames do
      if (init.getModuleIdx? mod).isSome then continue
      unless modules.contains mod && (mod == entry || scope.isPrefixOf mod) do
        throwError "{entry} imports unexpected module {mod}"

  let some (.inductInfo term) := core.find? `Linea.Core.Term
    | throwError "Missing Core term inductive"
  let forms := [`Linea.Core.Term.var, `Linea.Core.Term.univ, `Linea.Core.Term.pi,
    `Linea.Core.Term.lam, `Linea.Core.Term.app]
  unless term.ctors.length == forms.length && forms.all term.ctors.contains do
    throwError "Unexpected Core term constructors: {term.ctors}"
  logInfo m!"Modules: {modules.toArray.size}. Declarations: {count}. Axioms: {used.toArray.qsort Name.lt}"
