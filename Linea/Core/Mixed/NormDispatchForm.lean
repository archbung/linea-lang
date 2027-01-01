import Linea.Core.Mixed.NormFormationBase
import Linea.Core.Mixed.OfferCodeSite
import Linea.Core.Mixed.ActionSubst
import Linea.Core.Mixed.LayerTypedSpine

/-! Form the selected layer at either specialization. The selector
comes from the literal target derivation. Matching transfers its
instantiated domain to the source, even when carrier levels differ. -/
namespace Linea.Core.Mixed.Marked
open Dispatch
variable {d n k : Nat} {ds : Library d} {M : Atoms ds} {B : Receiver d}
  {L : Layer d k} {D T : Family d} {R A : Term (d+k)}
  {e : Subst (d+k) (d+n)} {ps : Parameters d k} {S : Term (d+n)} {id : InstanceId}

private theorem withinParams {p : Fin (d+n) → Prop} {f : Term (d+n)}
    (qs : Parameters d k) {u : Fin k → Term (d+n)}
    (hf : Within p f) (hu : ∀ i, Within p (u i)) : Within p (qs.applyTo f u) := by
  induction qs with
  | nil => exact hf
  | snoc qs a ih => exact ⟨ih (fun i => hu i.succ),hu 0⟩

private theorem layerHead (prior : Prior M B.key.level)
    (source : resolve (catalog ds) id = some D) (before : D.key.level.val < B.key.level.val)
    (len : L.args.length + 1 = D.arity)
    (params : ParamComp M D.params (parameters D.arity (L.actuals e S))) :
    Comp M (applyArgs D.key.term (L.actuals e S))
      (familyAt D.universeLevel (parameters D.arity (L.actuals e S)) D.index) ∧
    ∀ a, D.index = some a → (actual M).Form (a.subst (parameters D.arity (L.actuals e S))) := by
  have key : types ds (Slot.decl (n := 0) D.key.level) = D.familyType :=
    entry (ordered M.load) (Layer.resolved_entries source _ (List.mem_append_left _ List.mem_cons_self))
  have fix : Fixed (parameters D.arity (L.actuals e S)) := Subst.preserves_ofLocals _ _
  constructor
  · rw [Family.familyType] at key
    have der := appliedType D.params (key := D.key) _ key
    have head := (CoveredEnv.start D.params prior fix params).read der
      (withinParams D.params (Uses.decl.mpr before) (fun i => by
        simp [Within,allowed,Slot.split_loc]))
    rw [← Layer.head_actual D D.key len]
    cases ix : D.index <;> rw [ix] at head <;> exact head
  · intro a eq
    obtain ⟨scope,_,der⟩ := Mixed.Real.sorted_entry M.load (Slot.decl (n := 0) D.key.level)
    rw [Slot.decl_rev] at scope
    rw [key, Family.familyType,eq] at scope der
    obtain ⟨⟨_,pi⟩,supp⟩ := openParams D.params der (Mixed.Real.earlier_scope scope)
    cases pi with
    | pi ha _ =>
      have early : Prior M D.key.level := fun i h => prior i (Nat.lt_trans h before)
      exact ((CoveredEnv.start D.params early fix params).read ha supp.1).form

private theorem selectorComp (ok : admit ds = true) (prior : Prior M B.key.level)
    (fixed : Fixed e) (fit : ParamComp M ps e)
    (good : layerOK (catalog ds) B.key.level B.index.isSome B.level B.intros L = true)
    (form : Literal.Derives d (ps.context (types ds))
      (resultType (catalog ds) none R Term.var (.layer (indexed := B.index.isSome) L)) A)
    (target : resolve (catalog ds) L.target = some T)
    (len : L.args.length + 1 = T.arity)
    {j : Term (d+k)} (sel : L.selector = some j) :
    ∃ a, T.index.map (Term.subst (parameters T.arity (L.actuals e (R.subst e)))) = some a ∧
      Comp M (j.subst e) a := by
  rw [resultType, target] at form
  simp only [Layer.apply,sel,Term.subst_var] at form
  cases form with
  | app hf hj =>
    have lookup := Mixed.Real.globals ps (types ds) T.key.level
    have key : types ds (Slot.decl (n := 0) T.key.level) = T.familyType :=
      entry (ordered (loaded ok)) (Layer.resolved_entries target _ (List.mem_append_left _ List.mem_cons_self))
    rw [key, Family.familyType] at lookup
    let t := parameters T.arity (L.actuals Term.var R)
    have ht : Fixed t := Subst.preserves_ofLocals _ _
    rw [← Layer.actual_values T.params len] at hf
    have eq := (Mixed.Real.Rows.literalSpine (ds := ds) T.params (key := T.key) ht lookup hf).1
    rw [layerOK,target] at good
    have scope := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).2
    rw [sel] at scope
    have h := (CoveredEnv.start ps prior fixed fit).read hj (Mixed.Real.earlier_scope scope)
    have eval : (fun i => (t i).subst e) =
        parameters (d := d) T.arity (L.actuals e (R.subst e)) := by
      unfold t
      rw [parameters_subst fixed, Layer.actuals_subst]
      rfl
    cases ix : T.index with
    | none => rw [ix] at eq; contradiction
    | some a =>
      rw [ix] at eq
      rw [(Term.pi.inj eq).2.1,Term.subst_subst,eval] at h
      exact ⟨_,rfl,h⟩

theorem layerOrdinary (ok : admit ds = true) (prior : Prior M B.key.level)
    (fixed : Fixed e) (fit : ParamComp M ps e)
    (good : layerOK (catalog ds) B.key.level B.index.isSome B.level B.intros L = true)
    (form : Literal.Derives d (ps.context (types ds))
      (resultType (catalog ds) none R Term.var (.layer (indexed := B.index.isSome) L)) A)
    (target : resolve (catalog ds) L.target = some T) (source : resolve (catalog ds) id = some D)
    (before : D.key.level.val < B.key.level.val)
    (len : L.args.length + 1 = T.arity) (sel : L.selector.isSome = T.index.isSome)
    (pair : Layer.Match L.carrier D T)
    (params : ParamComp M D.params (parameters D.arity (L.actuals e S))) :
    (actual M).Form (L.apply D e S) ∧
    ∀ a, D.index = some a → (actual M).Form (a.subst (parameters D.arity (L.actuals e S))) := by
  have arity := len.trans pair.arity
  obtain ⟨head,index⟩ := layerHead prior source before arity params
  refine ⟨?_,index⟩
  have transfer := Layer.index_agrees pair arity e S (R.subst e)
  unfold Layer.apply
  cases h : L.selector with
  | none =>
    rw [h] at sel
    cases ix : T.index with
    | some => rw [ix] at sel; contradiction
    | none =>
      rw [ix] at transfer
      cases dx : D.index with
      | some => rw [dx] at transfer; contradiction
      | none =>
        rw [dx,familyAt] at head
        exact head.form
  | some j =>
    obtain ⟨a,ha,hj⟩ := selectorComp ok prior fixed fit good form target len h
    rw [transfer] at ha
    obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp ha
    rw [hi,familyAt] at head
    exact (head.apply hj).form

end Linea.Core.Mixed.Marked
