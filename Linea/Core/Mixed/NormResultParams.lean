import Linea.Core.Mixed.NormResultScope
import Linea.Core.Mixed.OfferCodeSite
import Linea.Core.Mixed.ActionSubst

/-! Recover the argument derivations before using the receiver slot.
The supplied carrier contributes only its sort. -/
namespace Linea.Core.Mixed.Marked
open Dispatch
variable {d k n : Nat} {ds : Library d}

theorem scopeAt {M : Atoms ds} {B : Receiver d} {l : Layer d k} {F : Family d}
    {R A : Term (d+k)} {J : Term (d+n)} {e : Subst (d+k) (d+n)} {ps : Parameters d k}
    (ok : admit ds = true) (prior : Prior M B.key.level) (fixed : Fixed e)
    (fit : ParamComp M ps e)
    (good : layerOK (catalog ds) B.key.level B.index.isSome B.level B.intros l = true)
    (head : ∀ a, Literal.Derives d (ps.context (types ds)) R a →
      a.subst e = seedTy B.index.isSome J B.level)
    (form : Literal.Derives d (ps.context (types ds))
      (resultType (catalog ds) none R Term.var (.layer (indexed := B.index.isSome) l)) A)
    (target : resolve (catalog ds) l.target = some F)
    (before : F.key.level.val < B.key.level.val)
    (len : l.args.length + 1 = F.arity) (bound : l.carrier < F.arity) :
    Scoped M (F.arity - 1 - l.carrier) (fixedSlot l.carrier F.arity)
      (allowed (fun j => j.val < F.key.level.val)) (F.params.context (types ds))
      (Dispatch.parameters F.arity (l.actuals e (R.subst e))) B.index.isSome J := by
  let Γ := ps.context (types ds)
  rw [resultType] at form
  simp only [target] at form
  obtain ⟨T,ty⟩ : ∃ T, Literal.Derives d Γ
      (applyArgs F.key.term (l.actuals Term.var R)) T := by
    unfold Layer.apply at form
    split at form
    · exact ⟨_,form⟩
    · cases form with
      | app hf _ => exact ⟨_,hf⟩
  have lookup := Mixed.Real.globals ps (types ds) F.key.level
  have key : types ds (Slot.decl (n := 0) F.key.level) = F.familyType :=
    entry (ordered (loaded ok)) (Layer.resolved_entries target _ (List.mem_append_left _ List.mem_cons_self))
  rw [key, Family.familyType] at lookup
  let s := parameters F.arity (l.actuals Term.var R)
  have hs : Fixed s := Subst.preserves_ofLocals _ _
  have ty' : Literal.Derives d Γ (many .zero F.key.term (F.params.values s)) T := by
    rw [many,Layer.actual_values _ len]
    exact ty
  have actual := (Mixed.Real.Rows.literalSpine (ds := ds) F.params (key := F.key) hs lookup ty').2
  have eval : (fun i => (s i).subst e) =
      parameters (d := d) F.arity (l.actuals e (R.subst e)) := by
    rw [show s = parameters (d := d) F.arity (l.actuals Term.var R) from rfl,
      parameters_subst fixed, Layer.actuals_subst]
    rfl
  rw [← eval]
  have site := CoveredEnv.start ps prior fixed fit
  rw [layerOK,target] at good
  have argsOK := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp good).1).1).2
  constructor
  · refine ⟨fun i => earlier F.key.level i && fixedSlot l.carrier F.arity i,?_,?_⟩
    · intro i hi
      refine Bool.and_eq_true_iff.mpr ⟨?_,hi.2⟩
      have h := hi.1
      cases i using Slot.cases (d := d) (n := F.arity) with
      | l j => simp [earlier,Slot.split_loc]
      | g j =>
        rw [allowed,Slot.split_decl] at h
        simp only [earlier,Slot.split_decl,decide_eq_true_eq,h]
    · intro i hi
      obtain ⟨h,hf⟩ := Bool.and_eq_true_iff.mp hi
      cases i using Slot.cases (d := d) (n := F.arity) with
      | l j =>
        rw [← Term.subst_subst]
        exact site.read (actual j) (Mixed.Real.earlier_scope
          (List.all_eq_true.mp argsOK _ (Mixed.Real.Rows.ordinaryParam len bound R j hf)))
      | g j =>
        rw [earlier,Slot.split_decl] at h
        apply previous F.params (fun c => by rw [hs c]; exact fixed c) j
        apply prior
        rw [Slot.decl_rev]
        exact Nat.lt_trans (of_decide_eq_true h) before
  · intro i hi
    cases i using Slot.cases (d := d) (n := F.arity) with
    | g j => simp only [Slot.decl] at hi; exfalso; omega
    | l j =>
      have hR : s (Slot.loc j) = R := (Layer.actual_pair len bound Term.var R R).2 _ hi |>.1
      have h := actual j
      rw [hR] at h
      refine ⟨B.level,?_⟩
      rw [← Term.subst_subst]
      exact head _ h

end Linea.Core.Mixed.Marked
