import CoreTests.SortingSource
import CoreTests.SortingScan
import CoreTests.SortingBins
import CoreTests.SortingReplay

/-! Finite conversion checks on the quoted source. Quoted traces carry
syntax only. The proof replays all the conversions in the kernel. -/
namespace Tests.Sorting.Source
open Linea.Core SemanticTests.Observations.Prelude

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

open Lean Elab Command in
run_cmd do
  let eqs := program.equations (n := 5) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
  let name := (← getCurrNamespace) ++ Name.mkSimple "sortingTraces"
  liftCoreM <| addDecl <| Sweeps.traces name table eqs

theorem laws : program.laws table = true := by
  unfold Code.laws
  apply Sweeps.verified sortingTraces
  decide +kernel

open Lean Elab Command in
run_cmd do
  let eqs := program.equationsBins bins (n := 6) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
  let name := (← getCurrNamespace) ++ Name.mkSimple "binsTraces"
  liftCoreM <| addDecl <| Sweeps.traces name table eqs

theorem binsLaws : program.binsLaws bins table = true := by
  unfold Code.binsLaws
  refine Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
  · decide +kernel
  · unfold Code.binTests
    apply Sweeps.verified binsTraces
    decide +kernel

-- Quote only the four continuation hints. The scan equations must still
-- prove each one correct for both possible recursive flags.
open Lean Elab Command in
run_cmd do
  for p in [false,true] do
    for b in [false,true] do
      let name := (← getCurrNamespace) ++ Name.mkSimple s!"hint{p.toNat}{b.toNat}"
      liftCoreM <| addAndCompile <| Tests.Reify.defineTerm name (Scan.guess scan program table p b)

def scanner : Scan := ⟨scan,fun p b =>
  if p then (if b then hint11 else hint10)
  else (if b then hint01 else hint00)⟩

open Lean Elab Command in
run_cmd do
  let name := (← getCurrNamespace) ++ Name.mkSimple "scanTraces"
  liftCoreM <| addDecl <| Sweeps.traces name table (scanner.pairs program)

theorem scanLaws : scanner.laws program table = true := by
  unfold Scan.laws
  refine Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
  · decide +kernel
  · unfold Scan.equations
    apply Sweeps.verified scanTraces
    decide +kernel

end Tests.Sorting.Source
