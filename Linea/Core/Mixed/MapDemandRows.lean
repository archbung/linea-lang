import Linea.Core.Mixed.Action
import Linea.Core.Methods

/-! Demand for the actual reply and constructor expressions. The
callback and the accumulated constructor can spend the same locals.
A fresh binder is checked before any scaling of the enclosing term. -/
namespace Linea.Core.Mixed
open Budget Usage
variable {d n k : Nat} {b c : Bool} {sig : Signature d}
  {g x : Term (d+n)} {a u : Budget n}

namespace MapDemand

theorem fresh (sig : Signature d) :
    Usage.Demand (n := n+1) sig (.var 0) (extend .one (empty : Budget n)) := by
  have h : Usage.Demand sig (.var (Slot.loc (0 : Fin (n+1)))) (single 0) := by
    unfold Usage.Demand
    rw [scan, Slot.split_loc]
    exact Paid.localVar _
  rw [single_zero] at h
  exact h

theorem close {t : Term (d+(n+1))} {q : Grade} {A : Term (d+n)}
    (h : Usage.Demand sig t (extend q a)) : Usage.Demand sig (.lam q A t) a := by
  unfold Usage.Demand
  rw [scan]
  exact Paid.bind h

theorem applyOne (hg : Usage.Demand sig g a) (hx : Usage.Demand sig x u) :
    Usage.Demand sig (.app .one g x) (add a u) := by
  simpa only [scale_one] using hg.app (q := .one) (fun _ => hx)

theorem applyIndex (i : Index d b k) (s : Subst (d+k) (d+n)) (hg : Usage.Demand sig g a) :
    Usage.Demand sig (i.applyTo g s) a := by
  cases i with
  | none => exact hg
  | atTerm => exact hg.erased _

theorem applyFresh (q : Grade) (hx : Usage.Demand sig x u) :
    Usage.Demand (n := n+1) sig (.app q x.weaken (.var 0)) (extend q u) := by
  have e : add (extend .zero u) (scale q (extend .one empty)) = extend q u := by
    funext i
    cases i using Fin.cases with
    | zero => cases q <;> rfl
    | succ i =>
      change (u i).plus (q.times .zero) = u i
      cases q <;> cases u i <;> rfl
  rw [← e]
  exact hx.weaken.app (fun _ => fresh sig)

theorem underBinder (q : Grade) (a u : Budget n) :
    add (extend .zero a) (extend q u) = extend q (add a u) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem underMany (a : Budget n) :
    scale .many (extend .zero a) = extend .zero (scale .many a) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem reusable (a : Budget n) : Fits empty (scale .many a) := by
  intro i
  change Grade.zero ≤ Grade.many.times (a i)
  cases a i <;> decide

/-- Each marked field adds its own scaled call. Only the callback
allowance absorbs those calls. The field itself must fit q exactly
at grades zero and one. -/
theorem childCost (q : Grade) (a u : Budget n) :
    add (scale .many (extend .zero a))
      (add (extend .zero u) (scale q (add (extend .zero a) (extend .one empty)))) =
      extend q (add (scale .many a) u) := by
  funext i
  cases i using Fin.cases with
  | zero => cases q <;> rfl
  | succ i =>
    change (Grade.many.times (a i)).plus ((u i).plus (q.times ((a i).plus .zero))) =
      (Grade.many.times (a i)).plus (u i)
    cases a i <;> cases u i <;> cases q <;> rfl

end MapDemand
open MapDemand

/-- A single position uses the callback and the offered continuation
once each. The successor index can mention every reply for free. -/
theorem replyAction_demand (p : Reply d b k) (s : Subst (d+k) (d+n))
    (hg : Usage.Demand sig g a) (hx : Usage.Demand sig x u) :
    Usage.Demand sig (replyAction p s g x) (add a u) := by
  induction p generalizing n with
  | direct i => exact applyOne (applyIndex i s hg) hx
  | bind q A p ih =>
    rw [replyAction]
    apply close
    rw [← underBinder]
    exact ih (n := n+1) _ hg.weaken (applyFresh q hx)

/-- Accumulate simultaneous fields on the target constructor. A
terminal arm may omit the callback and a fork may invoke it twice. -/
theorem rowAction_demand (row : ResponseRow d c b k) (s : Subst (d+k) (d+n))
    (S : Term (d+n)) (hg : Usage.Demand sig g a) (hx : Usage.Demand sig x u) :
    Usage.Demand sig (rowAction row s S g x) (add (scale .many a) u) := by
  induction row generalizing n with
  | result => exact Paid.widen hx ((reusable a).add fits_self)
  | field q A rest ih =>
    rw [rowAction]
    apply close
    rw [← underBinder, ← underMany]
    exact ih (n := n+1) _ _ hg.weaken (applyFresh q hx)
  | child q p rest ih =>
    rw [rowAction]
    apply close
    rw [← childCost]
    apply ih (n := n+1) _ _ hg.weaken
    exact hx.weaken.app (fun _ => replyAction_demand p _ hg.weaken (fresh sig))

end Linea.Core.Mixed
