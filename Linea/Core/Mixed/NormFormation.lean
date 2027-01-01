import Linea.Core.Mixed.NormFormationBase
import Linea.Core.Mixed.NormFormationReads
import Linea.Core.Mixed.RealData

/-! Recover ordinary field graphs and computable child indices from the
admission checks on each data block. -/
namespace Linea.Core.Mixed.Marked
variable {d k n : Nat} {ds : Library d} {M : Atoms ds} {D : Family d}
  {Γ : Context (d+k)} {s : Subst (d+k) (d+n)} {p : Fin (d+k) → Prop}

theorem Declared.body_level (hd : Declared ds D) (h : admit ds = true)
    {c : D.Ctor} (hc : c ∈ D.ctors) :
    Literal.Derives d (D.params.context (types ds)) (D.constructorBody c) (.univ D.universeLevel) := by
  obtain ⟨a,ha,rfl⟩ := hd
  exact Mixed.Real.body_level h (a := a) (List.mem_filterMap.mpr ⟨_,ha,rfl⟩) hc

theorem Declared.independent (hd : Declared ds D) (h : admit ds = true)
    {c : D.Ctor} (hc : c ∈ D.ctors) :
    c.fields.independent (allowed (fun j => j.val < D.key.level.val)) := by
  obtain ⟨a,ha,rfl⟩ := hd
  exact Mixed.Real.independent h (a := a) (List.mem_filterMap.mpr ⟨_,ha,rfl⟩) hc

private theorem ordinary {b : Bool} {t : Term (d+k)} {j l : Nat}
    (fs : Fields d b k) (h : Literal.Derives d Γ (fs.ctor t) (.univ j))
    (le : j ≤ l) (ind : fs.independent p) (env : CoveredEnv M Γ s p) :
    Covers (Application.interpret M) (G M (· < l)) s fs := by
  induction fs generalizing j with
  | result i => trivial
  | field q a rest ih =>
    rw [Fields.ctor] at h
    cases h with
    | pi ha ht =>
      have level := Nat.max_le.mp le
      have graph := Comp.graph (env.read ha ind.1)
      exact ⟨G.raise graph (fun _ lt => Nat.lt_of_lt_of_le lt level.1),
        fun _ v => ih ht level.2 ind.2 (env.push v)⟩
  | child q i rest ih =>
    rw [Fields.ctor] at h
    cases h with
    | pi _ ht =>
      exact fun x => ih ht (Nat.max_le.mp le).2 ind.2 (env.skip _ x)

/-- Every ordinary field has an interpretation at the family level.
Recursive arguments remain arbitrary throughout the telescope. -/
theorem covers {c : D.Ctor} {s : Subst (d+D.arity) (d+n)}
    (h : admit ds = true) (hd : Declared ds D) (hc : c ∈ D.ctors) (prior : Prior M D.key.level)
    (fixed : Fixed s) (params : ParamComp M D.params s) :
    Covers (Application.interpret M) (G M (· < D.universeLevel)) s c.fields :=
  ordinary (t := D.head D.key) c.fields (hd.body_level h hc) (Nat.le_refl _)
    (hd.independent h hc) (CoveredEnv.start D.params prior fixed params)

open Indexed Dispatch
variable {m : Nat}

private def headTy (l : Nat) : Option (Term (d+m)) → Term (d+m)
  | none => .univ l
  | some a => .pi .zero a (.univ l)

/-- Invert the actual application in the constructor, using syntactic
uniqueness of literal inference to recover the domain of its last slot. -/
private theorem readIndex {s₀ : Subst (d+m) (d+n)} {A : Option (Term (d+m))}
    {f B : Term (d+k)} {l : Nat} {U : Term (d+k)} {i : Index d A.isSome k}
    (env : CoveredEnv M Γ s p) (supp : i.supported p)
    (hf : Literal.Derives d Γ f B)
    (eq : B.subst s = (headTy l A).subst s₀)
    (h : Literal.Derives d Γ (i.applyTo f Term.var) U) :
    GoodAt M s₀ A (i.eval s) := by
  cases A with
  | none => cases i; trivial
  | some a =>
    cases i with
    | atTerm x =>
      rw [Index.applyTo, Term.subst_var] at h
      cases h with
      | app hf' hx =>
        have u := Option.some.inj (hf.complete.symm.trans hf'.complete)
        rw [u,Term.subst,headTy,Term.subst] at eq
        have v := env.read hx supp
        rw [(Term.pi.inj eq).2.1] at v
        exact v

/-- As fields extend s, the weakened family type B still evaluates to the
original index telescope under s₀. Plain supplies ordinary values. Independence
allows us to skip recursive values even when later indices use nearby fields. -/
private theorem fieldIndices {s₀ : Subst (d+m) (d+n)} {A : Option (Term (d+m))}
    {f B : Term (d+k)} {l j : Nat} {F Y : Term (d+n)}
    {xs : Args (d+n)} {fs : Fields d A.isSome k}
    (env : CoveredEnv M Γ s p) (ind : fs.independent p)
    (hf : Literal.Derives d Γ f B)
    (eq : B.subst s = (headTy l A).subst s₀)
    (h : Literal.Derives d Γ (fs.ctor f) (.univ j))
    (plain : Plain ds (Application.interpret M) F Y s fs xs)
    (i : Index d A.isSome n) (x : Term (d+n)) (child : Child i x s fs xs) :
    GoodAt M s₀ A i := by
  induction fs generalizing j xs with
  | result => simp [Child] at child
  | field q a rest ih =>
    cases xs with
    | nil => simp [Child] at child
    | cons y ys =>
      rw [Child] at child
      rw [Plain] at plain
      rw [Fields.ctor] at h
      cases h with
      | pi _ ht =>
        exact ih (env.push (a := a) plain.1) ind.2 (Mixed.Real.underField hf a)
          (by rw [Term.weaken,Term.subst_rename]; exact eq) ht plain.2 child
  | child q z rest ih =>
    cases xs with
    | nil => simp [Child] at child
    | cons y ys =>
      rw [Child] at child
      rw [Plain] at plain
      rw [Fields.ctor] at h
      cases h with
      | pi hz ht =>
        rcases child with ⟨rfl,_⟩ | later
        · exact readIndex env ind.1 hf eq hz
        · exact ih (env.skip _ y.2) ind.2 (Mixed.Real.underField hf _)
            (by rw [Term.weaken,Term.subst_rename]; exact eq) ht plain later

/-- Every direct child has a computable index at the constructor parameters.
The child itself need not be computable to establish this. -/
theorem indices (h : admit ds = true) (hd : Declared ds D) (p : Prior M D.key.level) :
    DataIndices M D := by
  intro n s fixed params c hc xs F Y plain i x child
  have mem : (D.key, D.familyType) ∈ entries ds := by
    obtain ⟨a,ha,rfl⟩ := hd
    exact List.mem_flatMap.mpr ⟨_,ha,by simp [Block.entries, Family.entries]⟩
  have lookup : types ds (Slot.decl (n := 0) D.key.level) = D.familyType :=
    entry (ordered (loaded h)) mem
  have hf : Literal.Derives d (D.params.context (types ds)) (D.head D.key)
      (headTy D.universeLevel D.index) :=
    appliedType D.params (key := D.key) _ (by
      rw [lookup, Family.familyType]
      cases D.index <;> rfl)
  exact fieldIndices (CoveredEnv.start D.params p fixed params) (hd.independent h hc)
    hf (l := D.universeLevel) rfl (hd.body_level h hc)
    plain i x child

end Linea.Core.Mixed.Marked
