import Lean
import CoreTests

/-! Run after building the executables. Each defines main, so inspect
their compiled modules in separate environments. -/
open Lean

run_cmd do
  let tests ← getEnv
  let demo ← importModules #[{ module := `CoreDemo }] {}
  let cli ← importModules #[{ module := `CliTests }] {}
  let surface ← importModules #[{ module := `SurfaceMain }] {}
  let root : System.FilePath := "."
  unless (demo.getModuleIdx? `Linea.Core).isSome do
    throwError "Demo does not exercise the public library"
  let mut count : Nat := 0
  let mut modules : Nat := 0
  let mut used : NameSet := {}
  for file in ← root.walkDir (fun p => pure (p != root / ".lake")) do
    unless file.extension == some "lean" do continue
    let mod ← moduleNameOfFileName file none
    if mod == `Audit then continue
    let env := if mod == `CoreDemo then demo else if mod == `CliTests then cli else
      if mod == `SurfaceMain then surface else tests
    let some i := env.getModuleIdx? mod | throwError "Missing import for {mod}"
    modules := modules + 1
    for decl in env.header.moduleData[i.toNat]!.constNames do
      unless env.contains decl do throwError "Missing declaration {decl} from {mod}"
      count := count + 1
      for ax in ← withEnv env (collectAxioms decl) do
        unless ax == `propext || ax == `Quot.sound do
          throwError "{mod}: {decl} depends on {ax}"
        used := used.insert ax
  if count == 0 then throwError "No declarations audited"
  logInfo m!"Modules: {modules}. Declarations: {count}. Axioms: {used.toArray.qsort Name.lt}"
