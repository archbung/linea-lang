import Linea.Library

/-! Opening the standard modules must preserve import scope. The all-zero
projection alone cannot detect a missing argument at a higher level. -/
namespace Linea.PreludeTests
open Surface
local instance : BEq String := ⟨fun a b => decide (a = b)⟩

private def shapes : Modules.Input := ⟨"Shapes", "module Shapes where
  data Wrap {u : Level} (%0 A : Type u) : Type u where
    Put : %1 A -> Wrap {u} A".toUTF8⟩

private def inputs (imp owner levels : String) : List Modules.Input :=
  [shapes,⟨"Client",("module Client where
  " ++ imp ++ "
  make {u : Level} : (%0 A : Type u) -> %1 A -> " ++ owner ++ "Wrap " ++ levels ++ " A
  make A x = " ++ owner ++ "Wrap.Put {u} x").toUTF8⟩]

private def imported := "import Shapes as S"

#guard Id.run do
  let modules := inputs imported "S." "{u}"
  let .ok ds := Prelude.project modules | return false
  let .ok (_,small) := Modules.bootstrap modules | return false
  let .ok all := Universes.checkDecls ds | return false
  return Modules.sameProgram small all.source

-- An unqualified reference could resolve after flattening. The original
-- module must supply the corresponding import and qualification.
#guard Id.run do
  let modules := inputs "" "" "{u}"
  let .ok ds := Prelude.project modules | return false
  let .error ⟨input,.invalid d⟩ := Modules.bootstrap modules | return false
  return input.path == "Client" && decide (d.category = .scope) &&
    (Universes.checkDecls ds).isOk

-- Omitting the level specializes the result at zero even when u is larger.
#guard Id.run do
  let modules := inputs imported "S." ""
  let .ok ds := Prelude.project modules | return false
  let .error ⟨_,.invalid md⟩ := Modules.bootstrap modules | return false
  unless md.category = .typing do return false
  let .error (.invalid d) := Universes.checkDecls ds | return false
  return decide (d.category = .typing)

-- The concrete module projection must never silently lower a fixed request.
#guard match Modules.bootstrap (inputs imported "S." "{suc u}") with
  | .error ⟨_,.invalid d⟩ => decide (d.category = .typing)
  | _ => false

#guard Id.run do
  let .ok s := Library.check r"
#run mkPair {1} {0} Type Bit Nat Off
#run dup {1} Type (Ur.MkUr {1} Nat)
#run Tree.Tip {1} Zero Bit
#run foldNat {1} Type Nat (\_ t -> t) (Succ Zero)" | return false
  return s.results == ["Pair{1}{0}.Mk Type Bit Nat Off", "Pair{1}{1}.Mk Type Type Nat Nat",
    "Tree{1}.Tip Type Zero Bit", "Nat"]

end Linea.PreludeTests
