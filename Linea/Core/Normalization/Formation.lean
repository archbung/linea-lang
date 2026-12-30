import Linea.Core.Normalization.Parameters
import Linea.Core.LiteralStrengthening

/-! Use the earlier slots to interpret ordinary fields and indices.
CoveredEnv records which entries suffice for each annotation. -/
namespace Linea.Core.Reducibility.Computability
variable {d k n : Nat} {ds : Library d} {M : Atoms ds} {D : Family d}
  {Γ : Context (d+k)} {s : Subst (d+k) (d+n)} {p : Fin (d+k) → Prop}

/-- Keep only computable slots, covering all support required by independence. -/
def CoveredEnv (M : Atoms ds) (Γ : Context (d+k)) (s : Subst (d+k) (d+n))
    (p : Fin (d+k) → Prop) : Prop :=
  ∃ q, (∀ i, p i → q i = true) ∧ Restricted M Γ s q

private theorem toScope {k} {p : Fin k → Prop} {q : Fin k → Bool} {t : Term k}
    (h : Within p t) (cover : ∀ i, p i → q i = true) : Literal.inScope q t = true := by
  induction t with
  | univ => rfl
  | var i => exact cover i h
  | app _ _ _ ih jh => exact Bool.and_eq_true_iff.mpr ⟨ih h.1 cover,jh h.2 cover⟩
  | lam _ _ _ ih jh | pi _ _ _ ih jh =>
    refine Bool.and_eq_true_iff.mpr ⟨ih h.1 cover,jh h.2 ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact fun _ => rfl
    | succ j => exact cover j

theorem CoveredEnv.read (h : CoveredEnv M Γ s p) {t a : Term (d+k)}
    (der : Literal.Derives d Γ t a) (supp : Within p t) :
    Comp M (t.subst s) (a.subst s) := by
  obtain ⟨_,cover,v⟩ := h
  exact literal der (toScope supp cover) v

theorem CoveredEnv.push (h : CoveredEnv M Γ s p) {a : Term (d+k)} {x : Term (d+n)}
    (v : Comp M x (a.subst s)) :
    CoveredEnv M (k := k+1) (Context.push Γ a) (Slot.cons x s) (Slot.cons True p) := by
  obtain ⟨q,cover,r⟩ := h
  rw [Slot.cons_eq x s]
  refine ⟨Slot.cons true q,?_,r.push v⟩
  intro i
  cases i using Fin.cases with
  | zero => exact fun _ => rfl
  | succ j => exact cover j

theorem CoveredEnv.skip (h : CoveredEnv M Γ s p) (a : Term (d+k)) (x : Term (d+n)) :
    CoveredEnv M (k := k+1) (Context.push Γ a) (Slot.cons x s) (Slot.cons False p) := by
  obtain ⟨q,cover,r⟩ := h
  refine ⟨Slot.cons false q,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact False.elim
    | succ j => exact cover j
  · intro i e
    cases i using Fin.cases with
    | zero => contradiction
    | succ j =>
      change Comp M (s j) ((Γ j).weaken.subst (Slot.cons x s))
      rw [Term.weaken,Term.subst_rename]
      exact r j e

private theorem previous (ps : Parameters d k) (fixed : Fixed s) (i : Fin d)
    (v : Comp M (n := 0) (.var (Slot.decl i)) (ds.types (Slot.decl (n := 0) i))) :
    Comp M (s (Slot.decl i)) (((ps.context ds.types) (Slot.decl i)).subst s) := by
  induction ps with
  | nil =>
    let r : Ren (d+0) (d+n) := Slot.split Fin.elim0 Slot.decl
    have u : LocalRen r := ⟨fun c => Slot.split_decl _ _ c,fun j => Fin.elim0 j⟩
    have e : s = fun j => .var (r j) := by
      funext j
      cases j using Slot.cases (d := d) (n := 0) with
      | l j => exact Fin.elim0 j
      | g c => rw [u.fixed c]; exact fixed c
    rw [e,← Term.rename_eq_subst]
    exact v.move u
  | @snoc k ps a ih =>
    rw [Slot.decl_succ,Parameters.context,Context.push,Slot.cons_succ,
        Term.weaken,Term.subst_rename]
    refine ih (s := fun j => s j.succ) ?_
    intro c
    dsimp only
    rw [← Slot.decl_succ]
    exact fixed c

theorem CoveredEnv.start {s : Subst (d+D.arity) (d+n)}
    (prior : Prior M D) (fixed : Fixed s) (params : ParamComp M D.params s) :
    CoveredEnv M (D.params.context ds.types) s (allowed (fun j => j.val < D.key.level.val)) := by
  refine ⟨earlier D.key.level,?_,?_⟩
  · intro i
    cases i using Slot.cases (d := d) (n := D.arity) <;>
      simp [earlier,allowed,Slot.split_loc,Slot.split_decl]
  · intro i h
    cases i using Slot.cases (d := d) (n := D.arity) with
    | l j => exact params j
    | g c =>
      apply previous D.params fixed c
      apply prior
      simp only [earlier,Slot.split_decl,decide_eq_true_eq] at h
      simp only [Slot.decl,Fin.rev]
      omega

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
    (h : ds.admit = true) (hd : D ∈ ds) (hc : c ∈ D.ctors) (prior : Prior M D)
    (fixed : Fixed s) (params : ParamComp M D.params s) :
    Covers (Application.interpret M) (G M (· < D.universeLevel)) s c.fields :=
  ordinary (t := D.head D.key) c.fields
    (Literal.derives (Literal.complete (Library.body_level h hd hc)))
    (Nat.le_refl _) (Library.independent h hd hc) (CoveredEnv.start prior fixed params)

end Linea.Core.Reducibility.Computability

namespace Linea.Core.Reducibility.Computability
open Indexed Dispatch
variable {d n k m : Nat} {ds : Library d} {M : Atoms ds} {D : Family d}
  {Γ : Context (d+k)} {p : Fin (d+k) → Prop} {s : Subst (d+k) (d+n)}

private theorem reindex {Δ : Context (d+m)} {r : Ren (d+k) (d+m)} {t a : Term (d+k)}
    (h : Literal.Derives d Γ t a) (hr : Literal.Respects Γ Δ r) :
    Literal.Derives d Δ (t.rename r) (a.rename r) := by
  induction h generalizing m with
  | var => rw [← hr]; exact .var
  | univ => exact .univ
  | pi _ _ ih jh => exact .pi (ih hr) (jh (hr.lift _))
  | lam _ _ ih jh => exact .lam (ih hr) (jh (hr.lift _))
  | app _ _ ih jh => rw [Term.rename_instantiate]; exact .app (ih hr) (jh hr)

private theorem underField {t a : Term (d+k)}
    (h : Literal.Derives d Γ t a) (b : Term (d+k)) :
    Literal.Derives d (n := k+1) (Context.push Γ b) t.weaken a.weaken :=
  reindex (m := k+1) (Δ := Context.push Γ b) (r := Fin.succ) h (fun _ => rfl)

private theorem weakenApplied (ps : Parameters d k) (f : Term (d+m)) (u : Fin k → Term (d+m)) :
    (ps.applyTo f u).weaken = ps.applyTo (n := m+1) f.weaken (fun i => (u i).weaken) := by
  induction ps with
  | nil => rfl
  | snoc ps a ih =>
    rw [Parameters.applyTo,Parameters.applyTo]
    change Term.app .zero (ps.applyTo f (fun i => u i.succ)).weaken (u 0).weaken = _
    rw [ih]

/-- Opening the parameter telescope by the corresponding local variables
recovers its literal body, even when the index type depends on them. -/
private theorem appliedType (ps : Parameters d k) {Δ : Context d} {key : Key d}
    (B : Term (d+k)) (e : Δ (Slot.decl (n := 0) key.level) = ps.bind B) :
    Literal.Derives d (ps.context Δ)
      (ps.applyTo key.term (fun i => .var (Slot.loc i))) B := by
  induction ps with
  | nil =>
    rw [Parameters.bind] at e
    rw [← e]
    exact .var
  | @snoc k ps a ih =>
    have v := underField (ih (.pi .zero a B) e) a
    rw [weakenApplied] at v
    have arg : Literal.Derives d (n := k+1) (Context.push (ps.context Δ) a)
        (.var 0) a.weaken := .var
    have out := Literal.Derives.app v arg
    change Literal.Derives d (n := k+1) _ _ ((B.rename (Ren.lift Fin.succ)).instantiate (.var 0)) at out
    have cancel : (B.rename (Ren.lift Fin.succ)).instantiate (.var 0) = B := by
      rw [Term.instantiate,Term.subst_rename]
      refine Eq.trans ?_ B.subst_var
      apply congrArg (fun r => B.subst r)
      funext i
      cases i using Fin.cases <;> rfl
    rw [cancel] at out
    rw [Parameters.context,Parameters.applyTo,Key.term,Slot.decl_succ]
    exact out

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
        exact ih (env.push (a := a) plain.1) ind.2 (underField hf a)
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
        · exact ih (env.skip _ y.2) ind.2 (underField hf _)
            (by rw [Term.weaken,Term.subst_rename]; exact eq) ht plain later

/-- Every direct child has a computable index at the constructor parameters.
The child itself need not be computable to establish this. -/
theorem indices (h : ds.admit = true) (hd : D ∈ ds) (p : Prior M D) : Indices M D := by
  intro n s fixed params c hc xs F Y plain i x child
  have mem : (D.key, D.familyType) ∈ ds.entries :=
    List.mem_flatMap.mpr ⟨D,hd,by simp [Family.entries]⟩
  have lookup : ds.types (Slot.decl (n := 0) D.key.level) = D.familyType :=
    Library.entry (Library.loaded h) mem
  have hf : Literal.Derives d (D.params.context ds.types) (D.head D.key)
      (headTy D.universeLevel D.index) :=
    appliedType D.params (key := D.key) _ (by
      rw [lookup, Family.familyType]
      cases D.index <;> rfl)
  exact fieldIndices (CoveredEnv.start p fixed params) (Library.independent h hd hc)
    hf (l := D.universeLevel) rfl (Literal.derives (Literal.complete (Library.body_level h hd hc)))
    plain i x child

end Linea.Core.Reducibility.Computability
