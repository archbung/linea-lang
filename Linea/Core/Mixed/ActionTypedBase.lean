import Linea.Core.Mixed.ActionSubst
import Linea.Core.Mixed.Signatures

/-! The callback captured by an introduction takes a seed at the successor's
own index. The same type is used under request, field and reply binders. -/
namespace Linea.Core.Mixed
open Dispatch
variable {d n m k : Nat} {b : Bool}

def seedTy (b : Bool) (J : Term n) (v : Nat) : Term n :=
  if b then .pi .zero J (.univ v) else .univ v

def callbackTy (b : Bool) (J S R : Term n) : Term n :=
  if b then .pi .zero J (.pi .one (.app .zero S.weaken (.var 0))
    (Term.app .zero R.weaken (.var 0)).weaken)
  else .pi .one S R.weaken

theorem seedTy_weaken (b : Bool) (J : Term n) (v : Nat) :
    (seedTy b J v).weaken = seedTy b J.weaken v := by
  cases b <;> rfl

theorem callbackTy_weaken (b : Bool) (J S R : Term n) :
    (callbackTy b J S R).weaken = callbackTy b J.weaken S.weaken R.weaken := by
  change (callbackTy _ _ _ _).rename Fin.succ = _
  cases b <;> simp only [callbackTy, Bool.false_eq_true, ↓reduceIte,
    Term.rename, Term.rename_weaken] <;> rfl

theorem resultType_subst {σ : Subst (d+n) (d+m)} (h : Fixed σ)
    (cat : Catalog d) (v : Option Nat) (res : Result d b k)
    (s : Subst (d+k) (d+n)) (S : Term (d+n)) :
    (resultType cat v S s res).subst σ =
      resultType cat v (S.subst σ) (fun i => (s i).subst σ) res := by
  induction res generalizing n m with
  | fixed a => exact Term.subst_subst a s σ
  | direct i => exact index_subst i S s
  | layer L =>
    simp only [resultType.eq_def]
    split
    · rename_i D _
      unfold Layer.apply
      cases L.selector <;> simp only [Term.subst, Term.subst_subst,
        apply_subst, Layer.actuals_subst, Key.term, h D.key.level, Fin.castLE_refl]
    · rfl
  | request q a res ih =>
    rw [resultType, resultType, Term.subst, Term.subst_subst,
      ih (n := n+1) (m := m+1) h.lift, Term.subst_weaken, Subst.lift_comp s σ]
    rfl

end Linea.Core.Mixed
