import Linea.Core.RuntimeCost
import Linea.Core.Numerals

/-! Forcing the linear child of a successor spends exactly the charge
of the child step. The constructor head requires no external reads. -/
namespace Linea.Core.Runtime
open Usage Budget Dispatch Checker
variable {d n : Nat} {ds : Library d} {ρ : Store d n} {u : Budget n}

theorem spineReadBudget (e : Event n) (log : List (Fin n)) :
    readBudget (reads [e] ++ log) = add (charge e) (readBudget log) := by
  cases e with
  | read i => exact readBudget_cons i log
  | beta | rule => rfl

/-- A loaded successor is a declaration outside every method group.
Its application transports the child's entire payment unchanged. -/
theorem spineSucc_budget (N : NatShape d) {x y : Term (d+n)} {e : Event n}
    (ok : ds.load = true) (mem : N.family ∈ ds)
    (child : ∀ {u : Budget n},
      (∀ i, u i ≠ .zero → Demand ds.signature (close ρ (Slot.loc i)) (empty : Budget 0)) →
      Demand ds.signature x u → ∃ v, Demand ds.signature y v ∧ Fits (add (charge e) v) u)
    (store : ∀ i, u i ≠ .zero → Demand ds.signature (close ρ (Slot.loc i)) (empty : Budget 0))
    (pay : Demand ds.signature (.app .one (head N.succ.level) x) u) :
    ∃ v, Demand ds.signature (.app .one (head N.succ.level) y) v ∧ Fits (add (charge e) v) u := by
  have decl : Demand ds.signature (n := n) (head N.succ.level) empty := by
    have sel : find ds N.succ.level = none := disjoint ok mem (.tail _ (.tail _ (.head _)))
    simp only [Demand,head,scan,Slot.split_decl,start,Library.signature,sel,
      Option.bind_none,State.out]
    exact Paid.decl _
  obtain ⟨_,_,headPay,argPay,fit⟩ := decl.running.split pay
  rw [scale_one] at fit
  have arg : Demand ds.signature x u :=
    Paid.widen (argPay (by decide)) (((empty_fits headPay decl).add fits_self).trans fit)
  obtain ⟨v,next,cost⟩ := child store arg
  refine ⟨v,?_,cost⟩
  simpa only [empty_add,scale_one] using decl.app (q := .one) (fun _ => next)

end Linea.Core.Runtime
