import Linea.Core.Mixed.NormFormationParams
import Linea.Core.LiteralStrengthening

/-! Use the earlier slots to interpret ordinary fields and indices.
CoveredEnv records which entries suffice for each annotation. -/
namespace Linea.Core.Mixed.Marked
variable {d k n : Nat} {ds : Library d} {M : Atoms ds}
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

/-- Under a substitution fixing declarations, an earlier slot retains
computability even under the entire parameter telescope. -/
theorem previous (ps : Parameters d k) (fixed : Fixed s) (i : Fin d)
    (v : Comp M (n := 0) (.var (Slot.decl i)) ((types ds) (Slot.decl (n := 0) i))) :
    Comp M (s (Slot.decl i)) (((ps.context (types ds)) (Slot.decl i)).subst s) := by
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

theorem CoveredEnv.start {l : Fin d} (ps : Parameters d k)
    (prior : Prior M l) (fixed : Fixed s) (params : ParamComp M ps s) :
    CoveredEnv M (ps.context (types ds)) s (allowed (fun j => j.val < l.val)) := by
  refine ⟨earlier l,?_,?_⟩
  · intro i
    cases i using Slot.cases (d := d) (n := k) <;>
      simp [earlier,allowed,Slot.split_loc,Slot.split_decl]
  · intro i h
    cases i using Slot.cases (d := d) (n := k) with
    | l j => exact params j
    | g c =>
      apply previous ps fixed c
      apply prior
      simp only [earlier,Slot.split_decl,decide_eq_true_eq] at h
      simp only [Slot.decl,Fin.rev]
      omega

variable {m : Nat}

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
theorem appliedType (ps : Parameters d k) {Δ : Context d} {key : Key d}
    (B : Term (d+k)) (e : Δ (Slot.decl (n := 0) key.level) = ps.bind B) :
    Literal.Derives d (ps.context Δ)
      (ps.applyTo key.term (fun i => .var (Slot.loc i))) B := by
  induction ps with
  | nil =>
    rw [Parameters.bind] at e
    rw [← e]
    exact .var
  | @snoc k ps a ih =>
    have v := Mixed.Real.underField (ih (.pi .zero a B) e) a
    rw [weakenApplied] at v
    have arg : Literal.Derives d (n := k+1) (Context.push (ps.context Δ) a)
        (.var 0) a.weaken := .var
    have out := Literal.Derives.app v arg
    change Literal.Derives d (n := k+1) _ _
      ((B.rename (Ren.lift Fin.succ)).instantiate (.var 0)) at out
    have cancel : (B.rename (Ren.lift Fin.succ)).instantiate (.var 0) = B := by
      rw [Term.instantiate,Term.subst_rename]
      refine Eq.trans ?_ B.subst_var
      apply congrArg (fun r => B.subst r)
      funext i
      cases i using Fin.cases <;> rfl
    rw [cancel] at out
    rw [Parameters.context,Parameters.applyTo,Key.term,Slot.decl_succ]
    exact out

/-- Removing the uniform parameters preserves both literal sorting and
support on the designated declarations, extended by all parameters. -/
theorem openParams {k j : Nat} (ps : Parameters d k) {Γ : Context d}
    {a : Term (d+k)} {p : Fin d → Prop}
    (h : Literal.Derives d (n := 0) Γ (ps.bind a) (.univ j))
    (scope : Within (allowed (n := 0) p) (ps.bind a)) :
    (∃ i, Literal.Derives d (ps.context Γ) a (.univ i)) ∧ Within (allowed p) a := by
  induction ps with
  | nil => exact ⟨⟨_,h⟩,scope⟩
  | snoc ps A ih =>
    obtain ⟨⟨_,der⟩,supp⟩ := ih (a := .pi .zero A a) h scope
    cases der with
    | pi _ body =>
      rw [Uses.push]
      exact ⟨⟨_,body⟩,supp.2⟩

end Linea.Core.Mixed.Marked
