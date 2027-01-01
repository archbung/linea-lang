import Linea.Core.Mixed.NormOpsArgs

/-! Apply the selected transition to the current index and seed. The
callback and source offer are exactly those of the generated redex. -/
namespace Linea.Core.Mixed.Marked.Ops
open Dispatch Observation
variable {d k n : Nat} {ds : Library d} {M : Atoms ds} {B : Receiver d}
  {S x : Term (d+n)} {I : Intro d}

structure Forms (M : Atoms ds) (B : Receiver d) : Prop where
  target : ∀ {n} {s : Subst (d+B.arity) (d+n)}, Fixed s → ParamComp M B.params s →
    ∀ {i : Index d B.index.isSome n}, GoodAt M s B.index i → ∀ a ∈ B.methods,
    ResultForm (actual M) none (actualIndices M B s) (B.head.subst s) (extend s i) a.result
  source : ∀ {n} {s : Subst (d+B.arity) (d+n)}, Fixed s → ParamComp M B.params s →
    ∀ {i : Index d B.index.isSome n}, GoodAt M s B.index i → ∀ a ∈ B.methods,
    ∀ I ∈ B.intros, ∀ S,
    Comp M S (seedTy B.index.isSome ((B.index.getD (.univ 0)).subst s) I.level) →
    ResultForm (actual M) (some I.level) (actualIndices M B s) S (extend s i) a.result

private theorem feed {U V f : Term (d+n)}
    (h : Comp M f (.pi .one U V.weaken)) (hx : Comp M x U) : Comp M (.app .one f x) V := by
  have out := h.apply hx
  rw [Term.instantiate_weaken] at out
  exact out

private theorem transitionApply {s : Subst (d+k) (d+n)}
    (hs : Fixed s) (v : Nat) (a : Option (Term (d+k)))
    (m : Method d a.isSome (depth k a.isSome)) (i : Index d a.isSome n)
    (hi : GoodAt M s a i) {f : Term (d+n)}
    (hf : Comp M f ((transition (k := k) (catalog ds) v a m).subst (Slot.cons S s)))
    (hx : Comp M x (applyArgs S (suffix i))) :
    Comp M (.app .one (applyArgs f (suffix i)) x)
      (resultType (catalog ds) (some v) S (extend s i) m.result) := by
  have hS : Fixed (d := d) (n := k+1) (Slot.cons S s) := extended_fixed hs (.atTerm S)
  cases a with
  | none =>
    cases i
    erw [transition,Term.subst,Term.subst_weaken,resultType_subst hS] at hf
    exact feed hf hx
  | some J =>
    cases i with
    | atTerm z =>
      rw [transition,Term.subst,Term.subst_subst] at hf
      have fz := hf.apply hi
      erw [Term.open_sub,Term.subst,Term.subst_weaken,
        resultType_subst (extended_fixed hS (.atTerm z))] at fz
      have comp : (fun j : Fin (d+k+1) =>
          (Subst.lift (fun i : Fin (d+k) => Term.var i.succ) j).subst
            (Slot.cons z (Slot.cons S s))) = Slot.cons z s := by
        funext j
        cases j using Fin.cases <;> rfl
      erw [comp] at fz
      exact feed fz hx

private theorem carrier (R : Term (d+k)) {b : Bool} (i : Index d b n)
    (s : Subst (d+k) (d+n)) :
    (underMethodIndex (d := d) b R).subst (extend s i) = R.subst s := by
  cases i with
  | none => rfl
  | atTerm x =>
    change R.weaken.subst (Slot.cons x s) = _
    rw [Term.weaken,Term.subst_rename]
    rfl

def pre (B : Receiver d) (s : Subst (d+B.arity) (d+n)) (S : Term (d+n)) (fs : Args (d+n)) :=
  uniform .zero (B.params.values s) ++ [(.zero,S)] ++ fs

variable {s : Subst (d+B.arity) (d+n)} {fs xs : Args (d+n)}
  {i : Index d B.index.isSome n} {a : Method d B.index.isSome (depth B.arity B.index.isSome)}
  {j : Nat} {X : FamilyAt d n}

theorem mapped (hb : Block.codata B ∈ ds) (forms : Forms M B)
    (hs : Fixed s) (hp : ParamComp M B.params s)
    (hI : I ∈ B.intros)
    (hS : Comp M S (seedTy B.index.isSome ((B.index.getD (.univ 0)).subst s) I.level))
    (hf : fs.map Prod.fst = List.replicate B.methods.length .many)
    (hi : GoodAt M s B.index i) (hx : Comp M x (applyArgs S (suffix i)))
    (hj : (a,j) ∈ B.methods.zipIdx) (ho : xs.map Prod.fst = observerGrades B)
    (step : Comp M (arg fs j)
      ((transition (k := B.arity) (catalog ds) I.level B.index a).subst (Slot.cons S s)))
    (good : Good (program ds) (actualIndices M B s) X)
    (cb : Callback (actual M) (actualIndices M B s) S (applyArgs I.key.term (pre B s S fs)) X) :
    ∃ z, Mixed.step (program ds) (.app a.grade (applyArgs a.key.term xs)
      (applyArgs I.key.term (pre B s S fs ++ suffix i ++ [(.one,x)]))) = some z ∧
      resultAt (actual M) none X (B.head.subst s) (extend s i) a.result z := by
  let ys := pre B s S fs ++ suffix i ++ [(.one,x)]
  have hy : ys.map Prod.fst = introGrades B := by
    simp only [ys,pre,List.map_append,uniformGrades,List.map_singleton,hf,suffixGrades,
      introGrades,List.replicate_succ']
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp (selected hj)
  have ha : a ∈ B.methods := List.fst_mem_of_mem_zipIdx hj
  have args := introArgs (B := B) I i (uniformGrades B.params s) hf bound S x
  obtain ⟨take,idx,seed,back,offer⟩ := args
  have test := observeIntroAt (M := actual M) M.load hb hj hI ho hy good
  dsimp only [ys,pre] at test
  rw [seed,back] at test
  specialize test cb
  rw [take,idx,extended i (uniformGrades B.params s)] at test
  have env : parameters B.arity (uniform .zero (B.params.values s)) = s := envValues B.params hs
  rw [env,carrier,offer] at test
  exact test (forms.source hs hp hi a ha I hI S hS) (forms.target hs hp hi a ha)
    (transitionApply hs _ B.index a i hi step hx)

end Linea.Core.Mixed.Marked.Ops
