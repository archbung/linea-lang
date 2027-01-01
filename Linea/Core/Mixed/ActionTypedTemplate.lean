import Linea.Core.Mixed.ActionSubst
import Linea.Core.Mixed.Compile

/-! Substitute the producer's actual arguments in the generated open action.
All terms in the spine can be arbitrary, including aliased variables. -/
namespace Linea.Core.Mixed
open Dispatch
variable {d n k : Nat} {b : Bool}

private theorem applyTemplate_action {cat : Catalog d} {v : Nat} {res : Result d b k}
    {C : Term (d+k)} {t : Term (d+(k+3))}
    (ht : action (n := k+3) cat v res (fun i => .var i.succ.succ.succ)
      (.var 2) C.weaken.weaken.weaken (.var 1) (.var 0) = some t)
    {s : Subst (d+k) (d+n)} (hs : Fixed s) (S g x : Term (d+n)) :
    action cat v res s S (C.subst s) g x = some (applyTemplate t s S g x) := by
  let σ := Slot.cons x (Slot.cons g (Slot.cons S s))
  have fixed : Fixed (n := k+3) σ := by
    intro i
    unfold σ
    rw [Slot.decl_succ (n := k+2), Slot.cons_succ, Slot.decl_succ (n := k+1),
      Slot.cons_succ, Slot.decl_succ (n := k), Slot.cons_succ]
    exact hs i
  have h := action_subst fixed cat v res (fun i => .var i.succ.succ.succ)
    (.var 2) C.weaken.weaken.weaken (.var 1) (.var 0)
  rw [ht, Option.map_some, Term.weaken, Term.weaken, Term.weaken,
    Term.subst_rename, Term.subst_rename, Term.subst_rename] at h
  exact h.symm

theorem template_action {cat : Catalog d} {B : Receiver d} {I : Intro d}
    {res : Result d B.index.isSome (depth B.arity B.index.isSome)}
    {t : Term (d+(depth B.arity B.index.isSome+3))}
    (ht : template cat B res I = some t) {r : Subst (d+depth B.arity B.index.isSome) (d+n)}
    (hr : Fixed r) {ys : Args (d+n)}
    (eq : parameters (d := d) (depth B.arity B.index.isSome)
      (ys.take B.arity ++ currentIndex B ys) = r)
    {R : Term (d+n)}
    (eqR : (underMethodIndex (d := d) B.index.isSome
      (B.params.applyTo B.key.term (fun i => .var (Slot.loc i)))).subst r = R)
    (j : Nat) :
    action cat I.level res r (arg ys B.arity) R (callback B I ys) (offer B j ys) =
      some (introContract B j I t ys) := by
  unfold introContract
  rw [eq, ← eqR]
  exact applyTemplate_action ht hr _ _ _

end Linea.Core.Mixed
