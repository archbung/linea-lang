import Linea.Core.Mixed.DataTypedRecovery
import Linea.Core.Mixed.Roots

/-! `Ready.dataTyped` preserves typing at a data root in a mixed program.
It uses the constructor's own actual parameters when instantiating
recursive indices, and the eliminator's parameters in recursive calls. -/
namespace Linea.Core.Mixed
open Dispatch
variable {d n : Nat} {ds : Library d} {Γ : Context (d+n)} {A : Term (d+n)}

private theorem Ready.dataStepTyped (w : Ready ds Γ) {a : Instance d} (ha : Block.data a ∈ ds)
    {x y : Term (d+n)} (h : Typed ds Γ x A) (e : Dispatch.step [a.family] x = some y) :
    Typed ds Γ y A := by
  obtain ⟨r,c,ps,qs,P,ms,j,xs,f,hd,hc,hp,hq,len,ok,pick,rfl,rfl⟩ := decompose e
  let D := r.scheme
  obtain ⟨mem,_,row⟩ := selected hd
  have ctor := List.mem_of_find?_eq_some hc
  have owner := List.mem_singleton.mp mem
  have entry : ∀ {z}, z ∈ r.owner.entries → z ∈ entries ds := by
    rw [owner]
    exact fun h => List.mem_flatMap.mpr ⟨_,ha,h⟩
  have headRigid : Mixed.lookup (program ds) r.owner.key.level = none := by
    rw [owner]
    exact family_rigid w.load ha
  have family : (r.owner.key,r.owner.familyType) ∈ entries ds :=
    entry (by simp [Family.entries])
  have elim : (D.elim,D.eliminatorType) ∈ entries ds := entry row
  have cons : (c.key,D.constructorType c) ∈ entries ds :=
    entry (.tail _ (List.mem_append_left _ (List.mem_map_of_mem ctor)))
  let s := env D.arity qs
  let t := env D.arity ps
  have p : Fixed s := env_fixed _
  have q : Fixed t := env_fixed _
  have psEq : D.params.values t = ps := D.params.back _ hp
  have qsEq : D.params.values s = qs := D.params.back _ hq
  -- Invert the eliminator with its own parameters ps.
  have B : Has ds Γ (block D ps P ms) := Has.index (Has.fn ⟨_,h⟩)
  unfold block at B
  unfold Family.eliminatorType at elim
  have pr := Parameters.principal w D.params q elim (by rw [psEq]; exact B.head.fn)
  rw [psEq,Term.subst] at pr
  have next := (pr.advance w B.head).2
  rw [Family.open_methods] at next
  obtain ⟨base,choose⟩ := next.methods w B len
  have selectedMethod := choose (fun a => a.key.level.val == c.key.level.val) hc pick
  rw [Family.result_eq] at base
  obtain ⟨scrutineeTyped,resultType⟩ := base.suffix w j h
  -- Recover the constructor's index using qs before relating qs to ps.
  have constructorCall : Has ds Γ (applyArgs (many .zero c.key.term qs) xs) := ⟨_,scrutineeTyped⟩
  unfold Family.constructorType Family.constructorBody at cons
  have constructorType := Parameters.principal w D.params p cons (by rw [qsEq]; exact constructorCall.head)
  rw [qsEq] at constructorType
  obtain ⟨i,familyAgreement,supplyMethod⟩ := w.recover (D := D) constructorType scrutineeTyped ok
  obtain ⟨parameterAgreement,indexAgreement⟩ :=
    familyInject r.owner w.load headRigid p q familyAgreement
  have constructorAgreement := parameterAgreement.sub (D.head c.key)
  rw [D.head_sub _ p,qsEq] at constructorAgreement
  -- Agreement lets us reuse the eliminator at each child's index.
  have recursiveAnswers : RecursiveCall D ds Γ (block D ps P ms) ((D.head D.key).subst s) P :=
    fun i _ hx => w.recurse i parameterAgreement (parameterAgreement.sub _)
      (familyPrincipal w r.owner family p) base.ty hx
  obtain ⟨_,supplied,motiveType⟩ :=
    supplyMethod parameterAgreement (parameterAgreement.sub _) constructorAgreement
      recursiveAnswers selectedMethod
  obtain ⟨_,targetSorted⟩ := h.regular w.valid
  have atScrutinee :=
    (Conv.app _ (indexAgreement P) (.refl (applyArgs (many .zero c.key.term qs) xs))).trans resultType
  exact .conv supplied targetSorted (motiveType.trans atScrutinee)

/-- A selected data rule needs only the two grade vectors, block membership
and typing of the original call. Loading comes from the ready context. -/
theorem Ready.dataTyped (w : Ready ds Γ) {a : Instance d} (ha : Block.data a ∈ ds)
    {r : Rule d} (hr : r ∈ a.family.rules) {c : r.owner.Ctor} (hc : c ∈ r.owner.ctors)
    {xs ys : Args (d+n)} (hx : xs.map Prod.fst = elimGrades r.owner)
    (hy : ys.map Prod.fst = ctorGrades r.owner c)
    (h : Typed ds Γ (Mixed.call (dataCode r) (dataArm r c) xs ys) A) :
    Typed ds Γ (contract r c xs ys) A :=
  w.dataStepTyped ha h (dataMatch w.load ha hr hc hx hy).step

end Linea.Core.Mixed
