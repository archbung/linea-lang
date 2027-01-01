import CoreTests.Mixed.PairAction
import Linea.Core.Mixed.Prefix

/-! Exercise failures on the real generated program. All terms are
raw and open. The extra receiver has two observations with the same
function type but distinct fixed and request actions. -/
namespace Linea.Core.Mixed.PairTests
open Dispatch (applyArgs)
private abbrev Open := Term (16+4)

private def stored (q : Grade) (j : Fin 16 := 13) : Open :=
  applyArgs (key j).term [(.zero,(@U 4)),(.one,.var 3),(q,.var 2),(.one,.var 1)]

private def inspect (j : Fin 16) (q : Grade) (x : Open) : Open :=
  .app q (.app .zero (key j).term (.var 0)) x

private def fireAt (x : Open) := step (program ds) x

-- The third observer is unrestricted. The roll slots are all linear.
-- A mismatched erased observer argument does not select an alternative.
example : fireAt (inspect 10 .one (stored .one)) = some (.var 3) ∧
    fireAt (inspect 11 .one (stored .one)) = some (.var 2) ∧
    fireAt (inspect 12 .many (stored .one)) = some (.var 1) := by decide +kernel

private def partialRoll : Open := applyArgs (key 13).term [(.zero,(@U 4)),(.one,.var 3)]

example : fireAt (stored .one) = none ∧
    fireAt (inspect 10 .many (stored .one)) = none ∧
    fireAt (inspect 12 .many (stored .zero)) = none ∧
    fireAt (inspect 11 .one partialRoll) = none ∧
    fireAt (inspect 10 .one (stored .one 4)) = none ∧
    fireAt (.app .one (key 10).term (stored .one)) = none ∧
    fireAt (.app .one (inspect 10 .one (stored .one)) (.var 0)) = none := by decide +kernel

private def more (i : Fin 21) : Key 21 := ⟨100 + i.val,i⟩
private def F {n : Nat} : Term (21+n) := .pi .one (more 0).term ((more 0).term (n := n+1))

private def functions : Receiver 21 :=
  ⟨⟨3,[]⟩, more 16, 0, .nil, none, 0,
    [⟨more 17,.one,.fixed F⟩,
     ⟨more 18,.one,.request .one (more 0).term (.fixed (more 0).term)⟩],
    more 19, [⟨more 20,0⟩]⟩

private def suffix : Library 21 := [.codata functions]
private def full := relocate (by decide : 16 ≤ 21) ds ++ suffix
private abbrev Call := Term (21+3)

private def producer : Call :=
  applyArgs (more 20).term [(.zero,(more 0).term),(.many,.var 2),(.many,.var 1),(.one,.var 0)]

private def test (j : Fin 21) (x : Call) :=
  step (program full) (.app .one (more j).term x)

example : ready full = true := by decide +kernel

example : test 17 producer = some (.app .one (.var 2) (.var 0)) ∧
    test 18 producer = some (.lam .one (more 0).term
      (.app .one (.app .one (.var 2) (.var 1)) (.var 0))) := by decide +kernel

private def store (j : Fin 21) : Call := applyArgs (more j).term [(.one,.var 2),(.one,.var 1)]

-- The old owner's roll key with exactly the new grades must still fail.
example : test 17 (store 19) = some (.var 2) ∧
    test 18 (store 19) = some (.var 1) ∧ test 17 (store 13) = none := by decide +kernel

example (x y : Open) :
    Conv (program full) (x.grow (by decide : 16 ≤ 21)) (y.grow (by decide : 16 ≤ 21)) ↔
      Conv (program ds) x y :=
  prefix_conservative (es := suffix) (by decide) (by decide +kernel) (by decide +kernel) x y

end Linea.Core.Mixed.PairTests
