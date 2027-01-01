import Linea.Core.Mixed.NormGraphBase
import Linea.Core.Mixed.RealSorted

/-! The fundamental theorem needs computable substitution images.
For open terms we build them from all declarations and a valid local
telescope. For generated signatures literal scoping needs only earlier
declarations. -/
namespace Linea.Core.Mixed.Marked
variable {d n m k i j : Nat} {ds : Library d} {q : Grade}
  {a x t u : Term (d+n)} {b : Term (d+(n+1))}
  {P Q : Pred (d+n)} {r : Ren (d+n) (d+m)}

variable {M : Atoms ds}

/-- A substitution fixes the declarations and gives each variable a
computable image at its substituted type. -/
structure Real (M : Atoms ds) (Γ : Context (d+n)) (s : Subst (d+n) (d+m)) : Prop where
  fixed : Fixed s
  images : ∀ i, Comp M (s i) ((Γ i).subst s)

/-- Computability after every such substitution, including under binders. -/
def Sem (M : Atoms ds) (Γ : Context (d+n)) (t a : Term (d+n)) :=
  ∀ {m} {s : Subst (d+n) (d+m)}, Real M Γ s → Comp M (t.subst s) (a.subst s)

variable {Γ : Context (d+n)} {s : Subst (d+n) (d+m)} {y : Term (d+m)}

theorem Real.push (h : Real M Γ s) (v : Comp M y (a.subst s)) :
    Real M (n := n+1) (Context.push Γ a) (Fin.cases y s) := by
  constructor
  · intro c
    rw [Slot.decl_succ]
    exact h.fixed c
  · have e (x : Term (d+n)) : x.weaken.subst (Fin.cases y s) = x.subst s := by
      rw [Term.weaken,Term.subst_rename]
      rfl
    intro i
    cases i using Fin.cases with
    | zero =>
      change Comp M y (a.weaken.subst (Fin.cases y s))
      rw [e]
      exact v
    | succ i =>
      change Comp M (s i) ((Γ i).weaken.subst (Fin.cases y s))
      rw [e]
      exact h.images i

theorem Real.shift {ρ : Ren (d+m) (d+k)} (h : Real M Γ s) (p : LocalRen ρ) :
    Real M Γ (fun i => (s i).rename ρ) := by
  constructor
  · intro c
    exact (congrArg (Term.rename ρ) (h.fixed c)).trans (congrArg Term.var (p.fixed _))
  · intro i
    rw [← Term.rename_subst]
    exact (h.images i).move p

theorem Real.lift (h : Real M Γ s) (v : Comp M (a.subst s) (.univ i)) :
    Real M (n := n+1) (m := m+1) (Context.push Γ a) (Subst.lift s) := by
  refine ⟨h.fixed.lift,?_⟩
  intro j
  cases j using Fin.cases with
  | zero =>
    simp only [Context.push,Slot.cons_zero,Term.subst_weaken]
    exact (Comp.cand (v.move LocalRen.weaken)).loc (0 : Fin (m+1))
  | succ j =>
    simp only [Context.push,Slot.cons_succ,Term.subst_weaken]
    exact (h.images j).move LocalRen.weaken

theorem Sem.family (f : Sem M (n := n+1) (Context.push Γ a) b (.univ j))
    (h : Real M Γ s) : PiFamily M (a.subst s) (b.subst (Subst.lift s)) j := by
  intro k ρ p z hz
  unfold dom at hz
  rw [Term.rename_subst] at hz
  rw [Term.rename_subst,← Subst.lift_rename,Term.instantiate_lift]
  exact f ((h.shift p).push hz)

/-- Induct on typing with an arbitrary computable substitution. The lambda
case needs both a fresh variable under the binder and an actual computable
argument after renaming. Termination alone gives no application rule. -/
theorem fundamental (M : Atoms ds) (h : Typed ds Γ t a) : Sem M Γ t a := by
  induction h with
  | var => intro m s v; exact v.images _
  | conv _ _ e f _ =>
    intro m s v
    exact (f v).conv (e.subst v.fixed)
  | univ =>
    intro m s v
    refine enter (Acc.intro _ ?_) (.univ (.refl _) (by exact Nat.lt_succ_self _))
    intro y e
    cases e with | root k => contradiction
  | pi _ _ f g =>
    intro m s v
    exact enter (snPi _ (f v).sn (g (v.lift (f v))).sn) (piGraph (f v) (g.family v))
  | lam _ _ _ domainIH familyIH bodyIH =>
    intro m s env
    have domain := domainIH env
    have family : PiFamily M _ _ _ := familyIH.family env
    have openBody := bodyIH (env.lift domain)
    refine (piComp domain family).mpr ⟨snLam _ domain.sn openBody.sn, ?_⟩
    intro k ρ shift arg computable
    have target := (family ρ shift arg computable).cand
    refine target.beta (shift.sn domain.sn) (shift.lift.sn openBody.sn) (Comp.sn computable) ?_
    unfold dom at computable
    rw [Term.rename_subst] at computable
    have appliedBody := bodyIH ((env.shift shift).push computable)
    simp only [Term.rename_subst, ← Subst.lift_rename, Term.instantiate_lift]
    exact appliedBody
  | app _ _ _ _ domainIH familyIH functionIH argumentIH =>
    intro m s env
    rw [Term.subst_instantiate]
    have action := (piComp (domainIH env) (familyIH.family env)).mp (functionIH env)
    have arg := argumentIH env
    have result := FunctionAt.apply _ action (x := _) (by
      unfold dom
      rw [Term.rename_id]
      exact arg)
    simp only [cod,Ren.lift_id,Term.rename_id] at result
    exact result

def Declarations (M : Atoms ds) :=
  ∀ i : Fin d, Comp M (n := 0) (.var i) (types ds i)

/-- Start with computable declarations and lift the identity substitution
once per valid local. This lets normalizeBoth recover the original terms. -/
theorem realize {l : Locals d n} (decl : Declarations M) (v : l.Valid (signature ds) (Conv (program ds))) :
    Real M (n := n) (m := n) (l.context (signature ds)) Term.var := by
  induction l with
  | empty =>
    refine ⟨Subst.preserves_id,fun i => ?_⟩
    rw [Term.subst_var]
    exact decl i
  | push l a ih =>
    obtain ⟨validPrefix,_,domainTyped⟩ := v
    have prefixRealizes := ih validPrefix
    have domainComputable := fundamental M domainTyped prefixRealizes
    have extended := prefixRealizes.lift domainComputable
    rw [Subst.lift_var] at extended
    exact extended

theorem normalizeBoth {l : Locals d n} (decl : Declarations M)
    (v : l.Valid (signature ds) (Conv (program ds))) (h : Typed ds (l.context (signature ds)) t a) :
    StronglyNormalizing (program ds) t ∧ StronglyNormalizing (program ds) a := by
  have identityRealizes := realize decl v
  obtain ⟨_, typeIsTyped⟩ := h.regular ((Ready.ofValid v M.load).valid)
  have termTerminates := (fundamental M h identityRealizes).sn
  have typeTerminates := (fundamental M typeIsTyped identityRealizes).sn
  simpa only [Term.subst_var] using And.intro termTerminates typeTerminates

def Restricted (M : Atoms ds) (Γ : Context (d+n)) (s : Subst (d+n) (d+m))
    (p : Fin (d+n) → Bool) := ∀ i, p i = true → Comp M (s i) ((Γ i).subst s)

variable {p : Fin (d+n) → Bool}

theorem Restricted.push (h : Restricted M Γ s p) (v : Comp M y (a.subst s)) :
    Restricted M (n := n+1) (Context.push Γ a) (Fin.cases y s) (Slot.cons true p) := by
  have e (x : Term (d+n)) : x.weaken.subst (Fin.cases y s) = x.subst s := by
    rw [Term.weaken,Term.subst_rename]
    rfl
  intro i h'
  cases i using Fin.cases with
  | zero =>
    change Comp M y (a.weaken.subst (Fin.cases y s))
    rw [e]
    exact v
  | succ i =>
    change Comp M (s i) ((Γ i).weaken.subst (Fin.cases y s))
    rw [e]
    exact h i h'

theorem Restricted.shift {ρ : Ren (d+m) (d+k)} (h : Restricted M Γ s p) (u : LocalRen ρ) :
    Restricted M Γ (fun i => (s i).rename ρ) p := by
  intro i e
  rw [← Term.rename_subst]
  exact (h i e).move u

theorem Restricted.lift (h : Restricted M Γ s p) (v : Comp M (a.subst s) (.univ i)) :
    Restricted M (n := n+1) (m := m+1) (Context.push Γ a) (Subst.lift s)
      (Slot.cons true p) := by
  intro j e
  cases j using Fin.cases with
  | zero =>
    simp only [Context.push,Slot.cons_zero,Term.subst_weaken]
    exact (Comp.cand (v.move LocalRen.weaken)).loc (0 : Fin (m+1))
  | succ j =>
    simp only [Context.push,Slot.cons_succ,Term.subst_weaken]
    exact (h j e).move LocalRen.weaken

/-- Literal inference requires no conversion case, so only the images
actually mentioned in the input need to be computable. -/
theorem literal (h : Literal.Derives d Γ t a)
    (e : Literal.inScope p t = true) (v : Restricted M Γ s p) :
    Comp M (t.subst s) (a.subst s) := by
  induction h generalizing m with
  | var => exact v _ e
  | univ =>
    refine enter (Acc.intro _ ?_) (.univ (.refl _) (by exact Nat.lt_succ_self _))
    intro y r
    cases r with | root k => contradiction
  | pi _ _ f g =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp e
    have A := f ha v
    refine enter (snPi _ A.sn (g hb (v.lift A)).sn) (piGraph A ?_)
    intro k ρ r z hz
    unfold dom at hz
    rw [Term.rename_subst] at hz
    rw [Term.rename_subst,← Subst.lift_rename,Term.instantiate_lift]
    exact g hb ((v.shift r).push hz)
  | @lam n Γ a t b i q _ _ f g =>
    obtain ⟨ha,ht⟩ := Bool.and_eq_true_iff.mp e
    have A := f ha v
    have T := g ht (v.lift A)
    have body {k} (ρ : Ren (d+m) (d+k)) (r : LocalRen ρ) (z)
        (hz : dom M (a.subst s) ρ z) :
        Comp M (((t.subst s.lift).rename ρ.lift).instantiate z)
          (((b.subst s.lift).rename ρ.lift).instantiate z) := by
      unfold dom at hz
      rw [Term.rename_subst] at hz
      simp only [Term.rename_subst,← Subst.lift_rename,Term.instantiate_lift]
      exact g ht ((v.shift r).push hz)
    refine ⟨_,.pi (D := dom M (a.subst s)) (R := cod M (b.subst s.lift)) (.refl _)
      (fun _ r => G.raise (Comp.graph (A.move r)) (fun _ _ => trivial)) (fun ρ r z hz => (body ρ r z hz).reflect),
      snLam _ A.sn T.sn,?_⟩
    intro k ρ r z hz
    have w := body ρ r z hz
    exact (G.cand w.reflect).beta (r.sn A.sn) (r.lift.sn T.sn) (Comp.sn hz) w
  | app _ _ f g =>
    obtain ⟨hf,hx⟩ := Bool.and_eq_true_iff.mp e
    rw [Term.subst_instantiate]
    exact Comp.apply (f hf v) (g hx v)

/-- Establish each slot by its action at the interpreted generated type.
The interpreted type follows from loading and strictly earlier slots. -/
theorem declarationsByLevel (M : Atoms ds)
    (slot : ∀ i : Fin d,
      (∀ l : Fin d, l.rev.val < i.rev.val → Comp M (n := 0) (.var l) (types ds l)) →
      ∀ j, Comp M (n := 0) (types ds i) (.univ j) →
      Comp M (n := 0) (.var i) (types ds i)) : Declarations M := by
  suffices all : ∀ k, ∀ i : Fin d, i.rev.val < k →
      Comp M (n := 0) (.var i) (types ds i) from fun i => all d i i.rev.isLt
  intro k
  induction k with
  | zero => exact fun _ lt => (Nat.not_lt_zero _ lt).elim
  | succ k ih =>
    intro i lt
    obtain ⟨ok, j, e⟩ := Mixed.Real.sorted_entry M.load i
    have prior (l : Fin d) (p : l.rev.val < i.rev.val) :=
      ih l (Nat.lt_of_lt_of_le p (Nat.le_of_lt_succ lt))
    have v : Restricted M (n := 0) (m := 0) (types ds) Term.var (earlier i.rev) := by
      intro l p
      rw [Term.subst_var]
      exact prior l ((Families.earlier_slot i.rev l).mp p)
    have h := literal e ok v
    rw [Term.subst_var,Term.subst_var] at h
    exact slot i prior j h

end Linea.Core.Mixed.Marked
