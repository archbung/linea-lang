import CoreTests.Mixed.IndexedAction
import CoreTests.Mixed.PairAction
import Linea.Core.Mixed.ChoiceContract

/-! Open scanner tests. Reusing the same variable distinguishes
choice, simultaneous use and erasure independently of typing. -/
namespace Linea.Core.Mixed.PairTests
open Dispatch

private abbrev X := Term (16+1)
private def fits (q : Grade) (t : X) := Usage.check (signature ds) t (fun _ => q)
private def slot : X := .var 0
private def wait : X :=
  applyArgs (key 13).term [(.zero,slot),(.one,slot),(.one,slot)]

-- Two alternatives out of three are still pending.
example : fits .many wait = false ∧ fits .one (.app .one wait slot) = true ∧
    fits .one (.app .one wait U) = false ∧ fits .many (.app .many wait slot) = false :=
  by decide +kernel

-- A simultaneous pair pays twice for the same input.
private def fork : X :=
  applyArgs (key 4).term [(.zero,R),(.zero,R),(.one,slot),(.one,slot)]
private def runIntro : X :=
  applyArgs (key 14).term [(.zero,U),(.zero,U),(.many,slot),(.many,slot),(.many,slot),(.one,slot)]
example : fits .one fork = false ∧ fits .many fork = true ∧
    fits .one runIntro = false ∧ fits .many runIntro = true := by decide +kernel

-- The actual mapper sees an alias between callback and input.
private def aliasMap (q : Grade) : Option Bool := do
  let body ← action (n := 1) (catalog ds) 0 (.layer pairRef : Result 16 false 1)
    (parameters 1 [(.zero,R)]) R R slot slot
  return fits q body
example : aliasMap .many = some true ∧ aliasMap .one = some false ∧
    aliasMap .zero = some false := by decide +kernel

end Linea.Core.Mixed.PairTests

namespace Linea.Core.Mixed.IndexedTests
private def usage (q : Grade) : Budget 10 := fun j =>
  if j.val == 3 then .one else if j.val == 5 then q else .zero

-- The seed is linear and the transition reusable. The current index,
-- the function computing the successor index and the state family
-- are erased, even with a live reply.
example : mapped.map (fun t => Usage.check (signature table) t (usage .many)) = some true ∧
    mapped.map (fun t => Usage.check (signature table) t (usage .one)) = some false :=
  by decide +kernel

-- The same fresh reply enters an erased index and a linear call.
-- Changing just the live call to unrestricted invalidates the binder,
-- even when every capture is reusable.
private def probe (q : Grade) : Term (23+2) :=
  .lam .one answerKey.term
    (.app .one (.app .zero (.var 2) (.var 0)) (.app q (.var 1) (.var 0)))

example : Usage.check (signature table) (probe .one) (fun _ => .many) = true ∧
    Usage.check (signature table) (probe .many) (fun _ => .many) = false :=
  by decide +kernel

-- Change the k a call inside the generated method, leaving its
-- erased index and all enclosing binders in place.
private def breakReply {k : Nat} : Term k → Term k
  | .app q (.var f) (.var a) =>
    .app (if f.val == 1 && a.val == 0 then .many else q) (.var f) (.var a)
  | .app q f a => .app q (breakReply f) (breakReply a)
  | .lam q a t => .lam q a (breakReply t)
  | t => t

example : mapped.map (fun t => Usage.check (signature table) (breakReply t) (usage .many)) =
    some false := by decide +kernel

end Linea.Core.Mixed.IndexedTests
