import Linea.Core.Inversion
import Linea.Core.Decompose

/-! Opening generated telescopes. An answer binder weakens the remaining
method type, so later fields see the original child and skip its answer. -/
namespace Linea.Core
open Dispatch
variable {d n m k : Nat} {b : Bool} {D : Family d}
  {s : Subst (d+k) (d+n)} {t : Subst (d+n) (d+m)}

theorem Term.open_app {a b : Term (n+1)} {q} {x : Term n} :
    (app q a b).instantiate x = app q (a.instantiate x) (b.instantiate x) := rfl

theorem Term.open_var {x : Term n} : (var 0).instantiate x = x := rfl

theorem Term.open_sub {u : Term (k+1)} {s : Subst k n} {x : Term n} :
    (u.subst (Subst.lift s)).instantiate x = u.subst (Slot.cons x s) := by
  rw [Term.instantiate_lift,Slot.cons_eq]

theorem Term.open_pi {a : Term (n+1)} {b : Term (n+1+1)} {q} {x : Term n} :
    (pi q a b).instantiate x = pi q (a.instantiate x) (b.subst (Subst.lift (Fin.cases x var))) := rfl

theorem Term.open_weak {a : Term n} {x : Term n} :
    a.weaken.subst (Fin.cases x Term.var) = a := a.instantiate_weaken x

theorem Index.opened (i : Index d b k) (f : Term (d+k)) :
    (i.applyTo f Term.var).subst s = i.applyTo (f.subst s) s := by
  cases i <;> simp only [Index.applyTo,Term.subst,Term.subst_var]

theorem Family.method_subst (D : Family d) (fs : Fields d b k) (f P c : Term (d+n))
    (s : Subst (d+k) (d+n)) (t : Subst (d+n) (d+m)) :
    (D.method f P c s fs).subst t =
      D.method (f.subst t) (P.subst t) (c.subst t) (fun i => (s i).subst t) fs := by
  induction fs generalizing n m with
  | result i => simp only [method, Term.subst,index_subst]
  | field q a rest ih | child q i rest ih =>
    simp only [method, Term.subst,Term.subst_subst,index_subst,Term.subst_weaken,
      ih (n := n+1) (m := m+1),Subst.lift_comp s t] <;> rfl

theorem Family.open_method (D : Family d) (fs : Fields d b (k+1)) (f P c x : Term (d+n))
    (q : Grade) (s : Subst (d+k) (d+n)) :
    (D.method (k := k+1) (n := n+1) f.weaken P.weaken (.app q c.weaken (.var 0)) (Subst.lift s) fs).instantiate x =
      D.method (k := k+1) f P (.app q c x) (Slot.cons x s) fs := by
  unfold Term.instantiate
  rw [method_subst (k := k+1) (n := n+1) (m := n)]
  simp only [Term.subst,Fin.cases_zero]
  congr 1
  · exact Term.instantiate_weaken _ _
  · exact Term.instantiate_weaken _ _
  · exact congrArg (fun t => Term.app q t x) (Term.instantiate_weaken c x)
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => exact Term.instantiate_weaken _ _

theorem Family.result_subst (D : Family d) (P : Term (d+n)) (s : Subst (d+D.arity) (d+n))
    (t : Subst (d+n) (d+m)) :
    (D.result s P).subst t = D.result (fun i => (s i).subst t) (P.subst t) := by
  unfold result
  cases D.index <;> simp only [Term.subst,Term.subst_subst,Term.subst_weaken] <;> rfl

theorem Family.methods_subst (D : Family d) (cs : List D.Ctor) (P : Term (d+n))
    (s : Subst (d+D.arity) (d+n)) (t : Subst (d+n) (d+m)) :
    (D.methods s P cs).subst t = D.methods (fun i => (s i).subst t) (P.subst t) cs := by
  induction cs with
  | nil => exact D.result_subst _ _ _
  | cons c cs ih =>
    simp only [methods,Term.subst,Term.subst_weaken,ih,method_subst,Term.subst_subst]

theorem Family.open_methods (D : Family d) (s : Subst (d+D.arity) (d+n)) (P : Term (d+n)) :
    ((D.methods (n := D.arity+1) (fun i => .var i.succ) (.var 0) D.ctors).subst
      (Subst.lift s)).instantiate P = D.methods s P D.ctors := by
  unfold Term.instantiate
  rw [Term.subst_subst,methods_subst (n := D.arity+1) (m := n)]
  simp only [Term.subst,Subst.lift,Slot.cons_zero,Slot.cons_succ,Fin.cases_zero,Term.open_weak]

end Linea.Core
