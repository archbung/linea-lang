import Linea.Core.Mixed.RuntimeCost
import Linea.Core.Mixed.Numerals

/-! Forcing the linear child of a successor spends exactly the charge
of the child step. The constructor head requires no external reads. -/
namespace Linea.Core.Mixed.Runtime
open Usage Budget Mixed.Checker
open Dispatch (head)
variable {d n : Nat} {ds : Library d} {ρ : Store d n} {u : Budget n}

theorem spineReadBudget (e : Event n) (log : List (Fin n)) :
    readBudget (reads [e] ++ log) = add (charge e) (readBudget log) := by
  cases e with
  | read i => exact readBudget_cons i log
  | beta | rule => rfl

/-- A loaded successor is a declaration outside every method group.
Its application transports the child's entire payment unchanged. -/
theorem spineSucc_budget (N : NatShape d) {x y : Term (d+n)} {e : Event n}
    (ok : load ds = true) (mem : Marked.Declared ds N.family)
    (child : ∀ {u : Budget n},
      (∀ i, u i ≠ .zero → Usage.Demand (signature ds) (close ρ (Slot.loc i)) (empty : Budget 0)) →
      Usage.Demand (signature ds) x u →
      ∃ v, Usage.Demand (signature ds) y v ∧ Fits (add (charge e) v) u)
    (store : ∀ i, u i ≠ .zero →
      Usage.Demand (signature ds) (close ρ (Slot.loc i)) (empty : Budget 0))
    (pay : Usage.Demand (signature ds) (.app .one (head N.succ.level) x) u) :
    ∃ v, Usage.Demand (signature ds) (.app .one (head N.succ.level) y) v ∧
      Fits (add (charge e) v) u := by
  have decl : Usage.Demand (signature ds) (n := n) (head N.succ.level) empty := by
    rw [Usage.Demand,head,scan,Slot.split_decl,start,N.succChoice ok mem]
    exact Paid.decl _
  obtain ⟨_,_,headPay,argPay,fit⟩ := decl.running.split pay
  rw [scale_one] at fit
  have arg : Usage.Demand (signature ds) x u :=
    Paid.widen (argPay (by decide)) (((empty_fits headPay decl).add fits_self).trans fit)
  obtain ⟨v,next,cost⟩ := child store arg
  refine ⟨v,?_,cost⟩
  simpa only [empty_add,scale_one] using decl.app (q := .one) (fun _ => next)

end Linea.Core.Mixed.Runtime
