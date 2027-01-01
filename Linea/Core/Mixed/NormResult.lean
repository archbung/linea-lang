import Linea.Core.Mixed.NormResultLayer
import Linea.Core.Mixed.NormOpsArgs

/-! Open a generated observer signature using its parameters and a
computable index. Each fixed request domain is interpreted below the
receiver level. The same derivation with a computable carrier recovers
ordinary formation at either specialization. -/
namespace Linea.Core.Mixed.Marked
open Observation
variable {d k n : Nat} {ds : Library d} {M : Atoms ds} {B : Receiver d}
  {e : Subst (d+k) (d+n)} {ps : Parameters d k} {R J : Term (d+k)}

private theorem formedResult {b : Bool} {v : Option Nat} {I : Indices d n}
    {S : Term (d+n)} {res : Result d b k}
    (h : ResultForm (actual M) v I S e res) :
    (actual M).Form (resultType (catalog ds) v S e res) := by
  cases res with
  | fixed => exact h
  | direct => exact h.1
  | request => exact h.1
  | layer L =>
    obtain ⟨D,hd,form⟩ := h
    cases v <;> simp only [resultType] at hd ⊢ <;> rw [hd] <;> exact form.form

private def below (Γ : Context k) (u : Nat) (a : Term k) : Bool :=
  match Literal.infer Γ a with
  | some (.univ l) => decide (l ≤ u)
  | _ => false

private theorem ordinaryDomain {Γ : Context (d+k)} {j : Fin d} {a : Term (d+k)} {u : Nat}
    (env : CoveredEnv M Γ e (allowed (fun i => i.val < j.val)))
    (scope : Literal.inScope (earlier j) a = true) (bound : below Γ u a = true) :
    DomainCover (actual M) (fun {_} => G M (· < u)) (a.subst e) ∧
    (actual M).Form (a.subst e) := by
  unfold below at bound
  split at bound <;> try contradiction
  rename_i l eq
  have h : Comp M (a.subst e) (.univ l) :=
    env.read (Literal.derives eq) (Mixed.Real.earlier_scope scope)
  exact ⟨domainSmall h (of_decide_eq_true bound),h.form⟩

private theorem directIndex {Γ : Context (d+k)} {j : Fin d} {b : Bool}
    {i : Index d b k} {z u : Nat}
    (env : CoveredEnv M Γ e (allowed (fun l => l.val < j.val)))
    (scope : i.before j = true) (head : Literal.Derives d Γ R (seedTy b J u))
    (form : Literal.Derives d Γ (i.applyTo R Term.var) (.univ z)) :
    indexDomain M b (J.subst e) id (indexAt i e) := by
  cases i with
  | none => trivial
  | atTerm t =>
    rw [Index.applyTo,Term.subst_var] at form
    generalize ht : (Term.univ z : Term (d+k)) = T at form
    cases form with
    | app hf hx =>
      have eq := Option.some.inj (hf.complete.symm.trans head.complete)
      cases eq
      simp only [indexDomain,indexAt,Term.rename_id]
      exact env.read hx (Mixed.Real.earlier_scope scope)

private theorem resultFacts (ok : admit ds = true) (hb : Block.codata B ∈ ds)
    (prior : Prior M B.key.level) {res : Result d B.index.isSome k} {z : Nat}
    (fixed : Fixed e) (fit : ParamComp M ps e)
    (need : Mixed.Real.Needs B res)
    (good : resultOK (catalog ds) B.key.level B.level B.intros res = true)
    (bound : smallResult (catalog ds) (ps.context (types ds)) B.level res = true)
    (head : Literal.Derives d (ps.context (types ds)) R (seedTy B.index.isSome J B.level))
    (form : Literal.Derives d (ps.context (types ds))
      (resultType (catalog ds) none R Term.var res) (.univ z)) :
    MethodFacts M B (R.subst e) (J.subst e) e res := by
  induction res generalizing n z with
  | fixed a =>
    have h := ordinaryDomain (a := a) (u := B.level) (CoveredEnv.start ps prior fixed fit)
      good bound
    exact ⟨h.1,fun _ _ _ _ _ => h.2⟩
  | direct i =>
    have hi := directIndex (i := i) (CoveredEnv.start ps prior fixed fit) good head form
    refine ⟨hi,fun _ _ _ S hS => ⟨?_,hi⟩⟩
    rw [← indexAt_apply]
    exact seedForm hS hi
  | layer L =>
    refine layerFacts ok hb prior fixed fit need good bound ?_ form
    intro a ha
    rw [Option.some.inj (ha.complete.symm.trans head.complete)]
    generalize B.index.isSome = b
    cases b <;> rfl
  | request q a rest ih =>
    obtain ⟨ha,hr⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨sa,sr⟩ := Bool.and_eq_true_iff.mp bound
    have dom := ordinaryDomain (a := a) (u := B.level) (CoveredEnv.start ps prior fixed fit) ha sa
    rw [resultType,Term.subst_var,Subst.lift_var] at form
    cases form with
    | pi _ ht =>
      have h := Mixed.Real.underField head a
      rw [seedTy_weaken] at h
      have more {m} (r : Ren (d+n) (d+m)) (p : LocalRen r) (y : Term (d+m))
          (hy : Comp M y ((a.subst e).rename r)) :
          MethodFacts M B ((R.subst e).rename r) ((J.subst e).rename r) (extendAt e r y) rest := by
        rw [Term.rename_subst] at hy
        have f : Fixed (extendAt e r y) := extended_fixed (fixedMove fixed p) (.atTerm y)
        have step := ih f ((fit.move p).push hy) need hr sr h ht
        simp only [Term.weaken,Term.subst_rename,Term.rename_subst] at step ⊢
        exact step
      constructor
      · refine ⟨dom.1,?_⟩
        intro m r p y hy
        rw [indexDomain_move]
        exact (more r p y hy).1
      · intro reads v hv S hS
        rw [ResultForm,resultType]
        refine ⟨formedPi dom.2 ?_,dom.2,?_⟩
        · intro m r p y hy
          rw [requestType _ _ _ _ _ p]
          exact formedResult ((more r p y hy).2 reads v hv _ (seedMove hS p))
        · intro m r p y hy
          rw [indexDomain_move]
          exact (more r p y hy).2 reads v hv _ (seedMove hS p)

private theorem method_bound {m : Method d B.index.isSome (depth B.arity B.index.isSome)}
    (h : smallReceiver (catalog ds) (types ds) B = true) (hm : m ∈ B.methods) :
    smallResult (catalog ds) ((formals B.params B.index).context (types ds)) B.level m.result =
      true := by
  cases B with
  | mk id key n ps a level methods roll intros =>
    cases a with
    | none => exact List.all_eq_true.mp h m hm
    | some J => exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 m hm

private theorem fitFormals {a : Option (Term (d+k))} {i : Index d a.isSome n}
    (fit : ParamComp M ps e) (hi : GoodAt M e a i) :
    ParamComp M (formals ps a) (extend e i) := by
  cases a <;> cases i
  · exact fit
  · exact fit.push hi

private theorem underIndexSubst {b : Bool} (R : Term (d+k)) (i : Index d b n)
    (e : Subst (d+k) (d+n)) :
    (underMethodIndex (d := d) b R).subst (extend e i) = R.subst e := by
  cases i with
  | none => rfl
  | atTerm x =>
    change R.weaken.subst (Slot.cons x e) = _
    rw [Term.weaken,Term.subst_rename]
    rfl

variable {s : Subst (d+B.arity) (d+n)}
  {m : Method d B.index.isSome (depth B.arity B.index.isSome)}
  {i : Index d B.index.isSome n}

private theorem methodFacts (ok : admit ds = true) (hb : Block.codata B ∈ ds)
    (prior : Prior M B.key.level) (fixed : Fixed s) (fit : ParamComp M B.params s)
    (hi : GoodAt M s B.index i) (hm : m ∈ B.methods) :
    MethodFacts M B (B.head.subst s) ((B.index.getD (.univ 0)).subst s) (extend s i) m.result := by
  obtain ⟨h,small⟩ := receiver_formed (loaded ok) hb
  obtain ⟨_,form⟩ := Mixed.Real.answer_sorted (loaded ok) hb hm
  have good := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 m hm)).2
  have facts := resultFacts ok hb prior (extended_fixed fixed i) (fitFormals fit hi)
    (Mixed.Real.method_needs hm) good (method_bound small hm)
    (Mixed.Real.head_sorted (loaded ok) hb) form
  rw [underIndexSubst,underIndexSubst] at facts
  exact facts

/-- Data inversion is needed only at the ordinary interpretation.
The seed level need not be smaller than the receiver level. -/
theorem resultForm (ok : admit ds = true) (hb : Block.codata B ∈ ds)
    (prior : Prior M B.key.level)
    (reads : ∀ D, Declared ds D → D.key.level.val < B.key.level.val → Reads M D)
    (fixed : Fixed s) (fit : ParamComp M B.params s)
    (hi : GoodAt M s B.index i) (hm : m ∈ B.methods) {v : Option Nat}
    (hv : ∀ u, v = some u → ∃ a ∈ B.intros, a.level = u) {S : Term (d+n)}
    (hS : Comp M S (seedTy B.index.isSome ((B.index.getD (.univ 0)).subst s) (v.getD B.level))) :
    ResultForm (actual M) v (actualIndices M B s) S (extend s i) m.result :=
  (methodFacts ok hb prior fixed fit hi hm).2 reads v hv S hS

private theorem indexRename {b : Bool} {J : Term (d+n)} {l m : Nat}
    (r : Ren (d+n) (d+m)) (t : Ren (d+m) (d+l)) (ht : LocalRen t)
    (x : Option (Term (d+m))) (hx : indexDomain M b J r x) :
    indexDomain M b J (t ∘ r) (x.map (Term.rename t)) := by
  cases b <;> cases x <;> simp only [indexDomain,Option.map] at hx ⊢ <;> try contradiction
  simpa only [Term.rename_rename, Function.comp_def] using hx.move ht

/-- Every future observation has smaller graphs for precisely its
fixed domains. No receiver or seed computability is assumed. -/
theorem allMethods (ok : admit ds = true) (hb : Block.codata B ∈ ds)
    (prior : Prior M B.key.level) (fixed : Fixed s) (fit : ParamComp M B.params s) :
    AllMethods (actual M) B s (actualIndices M B s) (fun {_} => G M (· < B.level)) := by
  refine ⟨fun r t _ ht => indexRename r t ht,?_⟩
  intro l r hr x hx a ha
  obtain ⟨j,rfl,hj⟩ := Ops.fromDomain (a := B.index) (s := s) hx
  have facts := (methodFacts ok hb prior (fixedMove fixed hr) (fit.move hr) hj ha).1
  unfold actualIndices methodSubst
  rw [indexDomain_move,Ops.useEnv,Term.rename_subst,Term.rename_subst]
  exact facts

end Linea.Core.Mixed.Marked
