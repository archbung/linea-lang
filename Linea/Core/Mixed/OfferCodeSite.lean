import Linea.Core.Mixed.OfferCodeMethods
import Linea.Core.Mixed.OfferCodeStable
import Linea.Core.Mixed.OfferCodeVector
import Linea.Core.Mixed.SemanticRowParams

/-! Open a sorted observer answer in the actual method context. Its
request binders extend that context. Only the type of the receiver head
is used, so no realization of the receiver itself is assumed. -/
namespace Linea.Core.Mixed.Real
open Semantics Domain Operations GraphBase GraphTypes Observation
variable {d k n u : Nat} {ds : Table d} {B : Receiver d} {w : Val d}
  {v : Val (d+B.arity)} {e : Val (d+k)} {ps : Parameters d k}
  {R J a : Term (d+k)} {Γ : Context (d+k)}

private theorem globals (ps : Parameters d k) (Δ : Context d) (j : Fin d) :
    ps.context Δ (Slot.decl j) =
      (Δ (Slot.decl (n := 0) j)).subst (fun i => .var (Slot.decl i.rev)) := by
  induction ps with
  | nil =>
    have eq : (fun i : Fin d => Term.var (n := d) (Slot.decl (n := 0) i.rev)) = Term.var := by
      funext i
      cases i using Slot.cases (d := d) (n := 0) with
      | l j => exact Fin.elim0 j
      | g j => rw [Slot.decl_rev]
    rw [eq,Term.subst_var]
    rfl
  | snoc ps a ih =>
    rw [Parameters.context,Slot.decl_succ,Context.push,Slot.cons_succ,ih,
      Term.weaken,Term.rename_subst]
    simp only [Slot.decl_succ,Term.rename]

/-- Definitionally the domain test used by `smallResult`. -/
private def below (Γ : Context k) (u : Nat) (a : Term k) : Bool :=
  match Literal.infer Γ a with
  | some (.univ l) => decide (l ≤ u)
  | _ => false

private theorem small_type {j : Fin d}
    (vis : Visible Γ (allowed (fun i => i.val < j.val)) e)
    (scope : Literal.inScope (earlier j) a = true)
    (bound : below Γ u a = true) : H (den a e) (atom (.u u)) := by
  unfold below at bound
  split at bound <;> try contradiction
  rename_i l eq
  have h : H (den a e) (atom (.u l)) := literal (Literal.derives eq) (earlier_scope scope) vis
  exact enter (raiseG h.graph fun _ lt => Nat.lt_of_lt_of_le lt (of_decide_eq_true bound))

/-- A direct successor's index must inhabit this receiver's declared
domain. Literal inference determines the domain even if it depends
on parameters that precede several requests. -/
private theorem direct_valid {a : Option (Term (d+n))} {v : Val (d+n)}
    {j : Fin d} {i : Index d a.isSome k} {z : Nat}
    (vis : Visible Γ (allowed (fun i => i.val < j.val)) e)
    (scope : i.before j = true)
    (head : Literal.Derives d Γ R (seedTy a.isSome J u))
    (idx : den J e = den (a.getD (.univ 0)) v)
    (form : Literal.Derives d Γ (i.applyTo R Term.var) (.univ z)) :
    valid a v (GraphCode.index i e) := by
  cases a with
  | none => cases i; rfl
  | some A =>
    cases i with
    | atTerm t =>
      rw [Index.applyTo,Term.subst_var] at form
      generalize ht : (Term.univ z : Term (d+k)) = T at form
      cases form with
      | app hf hx =>
        have eq := Option.some.inj (hf.complete.symm.trans head.complete)
        cases eq
        change H (den t e) (den A v)
        change den J e = den A v at idx
        rw [← idx]
        exact literal hx (earlier_scope scope) vis

private theorem layer_site {l : Layer d k} {z : Nat}
    (ok : admit ds = true) (hb : Block.codata B ∈ ds) (codes : DataCodes ds w)
    (prior : Prior (types ds) w B.key.level) (fit : Fits w ps e)
    (need : Needs B (.layer l))
    (good : layerOK (catalog ds) B.key.level B.index.isSome B.level B.intros l = true)
    (bound : smallResult (catalog ds) (ps.context (types ds)) B.level
      (.layer (indexed := B.index.isSome) l) = true)
    (head : Literal.Derives d (ps.context (types ds)) R (seedTy B.index.isSome J B.level))
    (idx : den J e = den (B.index.getD (.univ 0)) v)
    (form : Literal.Derives d (ps.context (types ds))
      (resultType (catalog ds) none R Term.var (.layer (indexed := B.index.isSome) l)) (.univ z)) :
    LayerSite ds B l e v w (ps.context (types ds)) R := by
  have okB := (receiver_formed (loaded ok) hb).1
  refine ⟨ok,codes,prior,GraphBuild.globalsEq fit,globals ps _,?_,?_,⟨_,form⟩,good,
    bound,has_intro okB,layer_before okB need⟩
  · intro a ha A h
    unfold layerOK at good
    split at good <;> try contradiction
    simp only [Bool.and_eq_true,List.all_eq_true] at good
    exact literal h (earlier_scope (good.1.1.2 a ha)) (opened prior fit)
  · intro A h
    rw [Option.some.inj (h.complete.symm.trans head.complete)]
    generalize B.index = a at idx ⊢
    cases a with
    | none => rfl
    | some A =>
      change node .pi (den J e) (lam fun _ => atom (.u B.level)) = _
      rw [idx]
      rfl

private theorem result_laws
    (layer : ∀ {k} {l : Layer d k} {e : Val (d+k)} {Γ : Context (d+k)} {R : Term (d+k)},
      LayerSite ds B l e v w Γ R → OfferLaws (catalog ds) B v (.layer l) e)
    (ok : admit ds = true) (hb : Block.codata B ∈ ds) (codes : DataCodes ds w)
    (prior : Prior (types ds) w B.key.level)
    {r : Result d B.index.isSome k} {z : Nat}
    (fit : Fits w ps e) (need : Needs B r)
    (good : resultOK (catalog ds) B.key.level B.level B.intros r = true)
    (bound : smallResult (catalog ds) (ps.context (types ds)) B.level r = true)
    (head : Literal.Derives d (ps.context (types ds)) R (seedTy B.index.isSome J B.level))
    (idx : den J e = den (B.index.getD (.univ 0)) v)
    (form : Literal.Derives d (ps.context (types ds))
      (resultType (catalog ds) none R Term.var r) (.univ z)) :
    OfferLaws (catalog ds) B v r e := by
  induction r generalizing z with
  | fixed a => exact .fixed (small_type (opened prior fit) good bound)
  | direct i => exact .direct (direct_valid (opened prior fit) good head idx form)
  | layer l => exact layer (layer_site ok hb codes prior fit need good bound head idx form)
  | request q a rest ih =>
    obtain ⟨ha,hr⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨sa,sr⟩ := Bool.and_eq_true_iff.mp bound
    refine .request (small_type (opened prior fit) ha sa) ?_
    intro y hy
    rw [resultType,Term.subst_var,Subst.lift_var] at form
    cases form with
    | pi _ ht =>
      have h := underField head a
      rw [seedTy_weaken] at h
      exact ih (.snoc fit hy) need hr sr h
        ((Operations.rename J Fin.succ (push e y)).trans idx) ht

private theorem method_bound {m : Method d B.index.isSome (depth B.arity B.index.isSome)}
    (h : smallReceiver (catalog ds) (types ds) B = true) (hm : m ∈ B.methods) :
    smallResult (catalog ds) ((formals B.params B.index).context (types ds)) B.level m.result =
      true := by
  cases B with
  | mk id key n ps a level methods roll intros =>
    cases a with
    | none => exact List.all_eq_true.mp h m hm
    | some J => exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 m hm

private theorem formals_fit {a : Option (Term (d+k))} {j : D}
    (fit : Fits w ps e) (hj : valid a e j) : Fits w (formals ps a) (ext a e j) := by
  cases a
  · exact fit
  · exact .snoc fit hj

/-- The only data-specific case needs the sorted application and the
realization of arguments at the layer site. Its receiver argument is
identified by its literal type. -/
theorem method_laws_of_layer
    (layer : ∀ {k} {l : Layer d k} {e : Val (d+k)} {Γ : Context (d+k)} {R : Term (d+k)},
      LayerSite ds B l e v w Γ R → OfferLaws (catalog ds) B v (.layer l) e)
    (ok : admit ds = true) (hb : Block.codata B ∈ ds) (codes : DataCodes ds w)
    (prior : Prior (types ds) w B.key.level) (fit : Fits w B.params v)
    {m : Method d B.index.isSome (depth B.arity B.index.isSome)} {j : D}
    (hm : m ∈ B.methods) (hj : valid B.index v j) :
    OfferLaws (catalog ds) B v m.result (ext B.index v j) := by
  obtain ⟨h,s⟩ := receiver_formed (loaded ok) hb
  obtain ⟨_,form⟩ := answer_sorted (loaded ok) hb hm
  have good := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 m hm)).2
  refine result_laws layer ok hb codes prior (formals_fit fit hj) (method_needs hm)
    good (method_bound s hm) (head_sorted (loaded ok) hb) ?_ form
  generalize B.index = a
  cases a with
  | none => rfl
  | some A => exact Operations.rename A Fin.succ (push v j)

/-- The finite vector tests every method at the same index and depth. -/
theorem offers_laws_of_methods {cat : Catalog d}
    (methods : ∀ m ∈ B.methods, ∀ j, valid B.index v j →
      OfferLaws cat B v m.result (ext B.index v j)) :
    Cuts.Laws B.level (valid B.index v) (offers cat B v) where
  cont hx hi := offers_cont B cat (Vary.cst v) hx hi
  small _ hc hX j hj := vector_small (u := B.level) (ms := B.methods)
    (fun m hm => (methods m hm j hj).small hc hX)
  meet _ _ hc hp hX hP h j hj x :=
    vector_meet (u := B.level) (ms := B.methods)
      (fun m hm => (methods m hm j hj).small hc hX)
      (fun n m hm => (methods m hm j hj).small (hp n) (hP n))
      (fun m hm => (methods m hm j hj).meet hc hp hX hP h) x

end Linea.Core.Mixed.Real
