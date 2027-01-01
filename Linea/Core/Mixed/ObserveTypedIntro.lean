import Linea.Core.Mixed.ObserveTypedTransition
import Linea.Core.Mixed.ObserveTypedObserver

namespace Linea.Core.Mixed.Observation
open Dispatch
variable {d n k : Nat} {ds : Library d} {Γ : Context (d+n)} {B : Receiver d} {I : Intro d}
  {p : Method d B.index.isSome (depth B.arity B.index.isSome) × Nat}
  {ys : Args (d+n)}

private theorem underSubst {b : Bool} (R : Term (d+k)) (s : Subst (d+k) (d+n))
    (i : Index d b n) :
    (underMethodIndex (d := d) b R).subst (extend s i) = R.subst s := by
  cases i with
  | none => rfl
  | atTerm z =>
    change R.weaken.subst (Slot.cons z s) = _
    rw [Term.weaken,Term.subst_rename]
    rfl

/-- Read all the inputs to the mapper from one typed intro spine. No
comparison with observer arguments enters this derivation. -/
theorem introProducer (w : Ready ds Γ) (hb : Block.codata B ∈ ds)
    (hp : p ∈ B.methods.zipIdx) (hi : I ∈ B.intros)
    (hy : ys.map Prod.fst = introGrades B)
    (h : Has ds Γ (applyArgs I.key.term ys)) :
    ∃ (r : Subst (d+depth B.arity B.index.isSome) (d+n)) (J R : Term (d+n)),
      Fixed r ∧ parameters (d := d) (depth B.arity B.index.isSome)
        (ys.take B.arity ++ currentIndex B ys) = r ∧
      (underMethodIndex (d := d) B.index.isSome B.head).subst r = R ∧
      Principal ds Γ (applyArgs I.key.term ys) ((domain B).subst r) ∧
      Typed ds Γ (arg ys B.arity) (seedTy B.index.isSome J I.level) ∧
      Typed ds Γ (callback B I ys) (callbackTy B.index.isSome J (arg ys B.arity) R) ∧
      Typed ds Γ (offer B p.2 ys)
        (resultType (catalog ds) (some I.level) (arg ys B.arity) r p.1.result) := by
  have mem : (I.key,introType (catalog ds) B I) ∈ entries ds := List.mem_flatMap.mpr
    ⟨_,hb,List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_map_of_mem (f := fun i => (i.key,introType (catalog ds) B i)) hi)))⟩
  rw [introEq] at mem
  obtain ⟨ps,S,fs,is',x,psG,fsG,isG,rfl⟩ := splitIntro hy
  obtain ⟨i,rfl⟩ := splitIndex isG
  have hj : p.2 < B.methods.length := by
    simpa using (List.mem_zipIdx (x := p.1) (i := p.2) hp).2.1
  obtain ⟨e1,e2,e3,e4,e5⟩ := introArgs I i psG fsG hj S x
  rw [e1,e2,e3,e4,e5]
  let s := parameters (d := d) B.arity ps
  have hs : Fixed s := fixed ps
  refine ⟨extend s i, (B.index.getD (.univ 0)).subst s, B.head.subst s, extended_fixed hs i,
    extended i psG,underSubst B.head s i,?_⟩
  let g := applyArgs I.key.term (ps ++ [(.zero,S)] ++ fs)
  rw [Dispatch.append,Dispatch.append] at h ⊢
  change Has ds Γ (.app .one (applyArgs g (suffix i)) x) at h
  have before : Has ds Γ (applyArgs (.app .zero (applyArgs I.key.term ps) S) fs) := by
    have hg : Has ds Γ g := h.fn.head
    rw [show g = applyArgs (.app .zero (applyArgs I.key.term ps) S) fs by
      unfold g; rw [Dispatch.append,Dispatch.append]; rfl] at hg
    exact hg
  have initial := prefixTyped w B.params mem psG before.head.fn
  rw [Term.subst,seedSubst] at initial
  obtain ⟨seed,methods⟩ := initial.advance w before.head
  rw [Term.open_sub] at methods
  obtain ⟨gt,fields⟩ := methodSpine (k := B.arity+1) (s := Slot.cons S s) w .many
    (transition (k := B.arity) (catalog ds) I.level B.index)
    (finish (d := d) B.head B.index) methods fsG before
  rw [finishSubst] at gt
  have cb : Principal ds Γ g
      (callbackTy B.index.isSome ((B.index.getD (.univ 0)).subst s) S (B.head.subst s)) := by
    unfold g
    rw [Dispatch.append,Dispatch.append]
    exact gt
  obtain ⟨pr,offerTy⟩ := transitionTyped w hs B.head I.level B.index p.1 i cb
    (fields (Observation.selected hp)) h
  exact ⟨pr,seed,cb.ty,offerTy⟩

end Linea.Core.Mixed.Observation
