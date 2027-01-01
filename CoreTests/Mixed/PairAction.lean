import CoreTests.Mixed.Pair
import Linea.Core.Mixed.Total
import Linea.Core.Mixed.ActionSubst

/-! Check the generated term even when both parameter slots contain
the same receiver. The ordinary first field must stay unchanged. -/
namespace Linea.Core.Mixed.PairTests
open Dispatch

def U {n : Nat} : Term (16+n) := (key 0).term
def R {n : Nat} : Term (16+n) := .app .zero (key 9).term U

private def pairHead {n : Nat} (k : Fin 16) : Term (16+n) :=
  .app .zero (.app .zero (key k).term R) R

private def expected (g x : Term (16+2)) : Term (16+2) :=
  let motive := Term.lam .zero (@pairHead 2 3) (@pairHead 3 3)
  let method := Term.lam .one (@R 2) (.lam .one (@R 3)
    (.app .one (.app .one (@pairHead 4 4) (.var 1)) (.app .one g.weaken.weaken (.var 0))))
  .app .one (.app .one (.app .zero (pairHead 5) motive) method) x

-- S and R are the same type here. The test still distinguishes g y from y.
example : action (n := 2) (catalog ds) 0 (.layer pairRef : Result 16 false 1)
    (parameters 1 [(.zero, R)]) R R (.var 1) (.var 0) = some (expected (.var 1) (.var 0)) :=
  by decide +kernel

-- Forward a fixed function exactly. Mapping a request instead binds
-- a fresh variable even when the final result is fixed.
private def runAction (r : Result 16 false 0) : Option (Term (16+1)) :=
  action (n := 1) (catalog ds) 0 r (parameters 0 []) R R (.var 0) (.var 0)

example : runAction (.fixed (.pi .one U U)) = some (.var 0) ∧
    runAction (.request .one U (.fixed U)) =
      some (.lam .one U (.app .one (.var 1) (.var 0))) := by decide +kernel

end Linea.Core.Mixed.PairTests
