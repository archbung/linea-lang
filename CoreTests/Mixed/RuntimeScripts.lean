import CoreTests.Mixed.Runtime
import Linea.Core.Mixed.Scripts

/-! The observer returns the same erased callback at two reply types.
A checked frame can distinguish which reply is legal after a pause. -/
namespace Linea.Core.Mixed.RuntimeTests
open Linea.Core.Mixed.Runtime
open Linea.Core.Runtime (erase)
open PairTests (U)
open Linea.Core.Mixed.Checker

private def input (b : Bool) : T 0 := if b then pair U else U
private def reply (b : Bool) : T 0 := if b then mk U star star else star
private def start (b : Bool) : T 0 := call 12 (input b) star

private theorem checked (b : Bool) :
    Judgment ds .empty (start b) (pending (input b)) Budget.empty := by
  apply accepted (r := tryCheck ds 4 .empty (start b) (pending (input b)) Budget.empty)
  cases b <;> decide +kernel

-- Identical runtime input and identical weak stop, including the
-- suspended continuation. Neither can determine the reply type.
example : erase (start true) = erase (start false) ∧
    erase (callback (input true) star) = erase (callback (input false) star) := by
  decide +kernel

private theorem closed : Closing ds .empty Budget.empty store :=
  Closing.ofLocals (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

private theorem paused (s : Strategy) (b : Bool) :
    observeTotal s (checked b) closed = (erase (callback U star),[]) := by
  apply observeTotal_eq (fuel := 8)
  cases b <;> cases s <;> decide +kernel

private def applyReply (a : T 0) (b : Bool) : T 0 :=
  .lam .one a (.app .one (.var 0) (reply b).weaken)

open Linea.Core.Mixed.Runtime.Script

private def cursor (b : Bool) : Cursor ds :=
  ⟨start b,pending (input b),checked b⟩

-- The checker sees the suspended function type. Apply Star or
-- Mk Star Star according to the event and return its actual pair.
private def request (a : T 0) (b : Bool) :=
  tryCheck ds 4 .empty (applyReply a b) (.pi .one a (pair (input b)).weaken) Budget.empty

private def protocol : Protocol ds Bool (T 0) where
  view _ x := erase x
  reply a _ b :=
    match request a b with
    | some (.isTrue h) => some ⟨applyReply a b,pair (input b),.one,by decide,h⟩
    | _ => none

-- The checker refutes the mismatched typed frame at either reply type.
private theorem mismatch (b : Bool) :
    ¬ Judgment ds .empty (applyReply (pending (input b)) (!b))
      (.pi .one (pending (input b)) (pair (input (!b))).weaken) Budget.empty := by
  apply rejected (r := request (pending (input b)) (!b))
  cases b <;> decide +kernel

-- Even knowing which machine was used, the stopped term alone
-- cannot identify exactly the checked replies.
theorem noErasedReply (s : Strategy) : ¬ ∃ legal : T 0 → Bool → Bool, ∀ b e : Bool,
    legal (observeTotal s (checked b) closed).1 e = ((cursor b).offer protocol e).isSome := by
  rintro ⟨legal,h⟩
  have yes := (h true true).trans (show ((cursor true).offer protocol true).isSome = true
    by decide +kernel)
  have no := (h false true).trans (show ((cursor false).offer protocol true).isSome = false
    by decide +kernel)
  rw [paused] at yes no
  exact Bool.noConfusion (yes.symm.trans no)

#guard [false,true].all fun b =>
  let x := cursor b
  let result := erase (mk (input b) star (reply b))
  (x.play protocol [!b]).isNone &&
  (x.play protocol [b]).any (fun r => r.1 == [result] && erase r.2.term == result)

end Linea.Core.Mixed.RuntimeTests
