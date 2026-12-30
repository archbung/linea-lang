import CoreTests.Sorting
import CoreTests.SortingTemplates
import CoreTests.Semantics
import CoreTests.Reify

/-! Quote terms from the checked source file as ordinary Core syntax.
The parser-to-term comparison is a regression test. Proofs below check
the quoted terms themselves over the literal declaration table. -/
namespace Tests.Sorting.Source
open Linea.Core SemanticTests.Observations.Prelude

open Lean Elab Command in
run_cmd do
  let some s := library.toOption | throwError "sorting source failed to load"
  for name in ["insert","byBit","sortBits","scan","bins"] do
    let some t := closed s name | throwError "missing {name}"
    let decl := (← getCurrNamespace) ++ Name.mkSimple name
    liftCoreM <| addAndCompile <| Tests.Reify.defineTerm decl t

def program : Code := ⟨14,15,37,38,18,19,8,9,10,insert,byBit,sortBits⟩

deriving instance DecidableEq for Code
#guard (show Option Bool from do
  let s ← library.toOption
  return decide ((← code s) = program ∧ (← closed s "scan") = scan ∧
    (← closed s "bins") = bins)) == some true

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem inert : program.inert table = true := by decide +kernel
theorem identity : Template.identity table = true := by decide +kernel

end Tests.Sorting.Source
