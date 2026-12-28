import Linea.Core.Typing

/-! Literal inference for declaration formation. It compares terms by
syntactic equality. No β reduction, ι reduction or search bound is used. -/
namespace Linea.Core.Literal

inductive Derives (d : Nat) : {n : Nat} →
    Context (d+n) → Term (d+n) → Term (d+n) → Prop where
  | var : Derives d Γ (.var i) (Γ i)
  | univ : Derives d Γ (.univ i) (.univ (i+1))
  | pi {n} {Γ : Context (d+n)} {a : Term (d+n)} {b : Term (d+(n+1))} {i j q} :
      Derives d Γ a (.univ i) → Derives d (n := n+1) (Context.push Γ a) b (.univ j) →
      Derives d Γ (.pi q a b) (.univ (max i j))
  | lam {n} {Γ : Context (d+n)} {a : Term (d+n)} {t b : Term (d+(n+1))} {i q} :
      Derives d Γ a (.univ i) → Derives d (n := n+1) (Context.push Γ a) t b →
      Derives d Γ (.lam q a t) (.pi q a b)
  | app {n} {Γ : Context (d+n)} {a f x : Term (d+n)} {b : Term (d+(n+1))} {q} :
      Derives d Γ f (.pi q a b) → Derives d Γ x a →
      Derives d Γ (.app q f x) (b.instantiate x)

def infer {k} (Γ : Context k) : Term k → Option (Term k)
  | .var i => some (Γ i)
  | .univ i => some (.univ (i+1))
  | .pi _ a b =>
    match infer Γ a, infer (Context.push Γ a) b with
    | some (.univ i), some (.univ j) => some (.univ (max i j))
    | _, _ => none
  | .lam q a t =>
    match infer Γ a, infer (Context.push Γ a) t with
    | some (.univ _), some b => some (.pi q a b)
    | _, _ => none
  | .app q f x =>
    match infer Γ f, infer Γ x with
    | some (.pi p a b), some u => if q = p ∧ u = a then some (b.instantiate x) else none
    | _, _ => none

variable {d n m : Nat} {Γ : Context (d+n)} {t a : Term (d+n)}

theorem Derives.complete (h : Derives d Γ t a) : infer Γ t = some a := by
  induction h with
  | var | univ => rfl
  | pi _ _ ih jh | lam _ _ ih jh | app _ _ ih jh => simp [infer, ih, jh]

theorem derives {d n} {Γ : Context (d+n)} {t a : Term (d+n)} (h : infer Γ t = some a) : Derives d Γ t a := by
  cases t with
  | var | univ =>
    simp [infer] at h
    subst a
    constructor
  | pi q x y =>
    rw [infer] at h
    split at h <;> try contradiction
    rename_i e g
    cases h
    exact .pi (derives e) (derives (n := n+1) g)
  | lam q x y =>
    rw [infer] at h
    split at h <;> try contradiction
    rename_i e g
    cases h
    exact .lam (derives e) (derives (n := n+1) g)
  | app q f x =>
    rw [infer] at h
    split at h <;> try contradiction
    rename_i e g
    split at h <;> try contradiction
    rename_i eq
    obtain ⟨rfl, rfl⟩ := eq
    cases h
    exact .app (derives e) (derives g)
termination_by sizeOf t

def literal (d : Nat) : Conversion d := fun {_} a b => a = b
abbrev Typed (Γ : Context (d+n)) := @HasType d (literal d) n Γ

variable {Δ : Context (d+m)}

def Respects (Γ : Context (d+n)) (Δ : Context (d+m)) (r : Ren (d+n) (d+m)) :=
  ∀ i, Δ (r i) = (Γ i).rename r

theorem Respects.lift {r : Ren (d+n) (d+m)} (h : Respects Γ Δ r) (b : Term (d+n)) :
    Respects (d := d) (n := n+1) (m := m+1) (Context.push Γ b)
      (Context.push Δ (b.rename r)) (Ren.lift r) := by
  intro i
  cases i using Fin.cases with
  | zero => exact (Term.rename_weaken b r).symm
  | succ j =>
    change (Δ (r j)).weaken = (Γ j).weaken.rename (Ren.lift r)
    rw [h j, Term.rename_weaken]

theorem rename (h : Typed Γ t a) {r : Ren (d+n) (d+m)} (p : Respects Γ Δ r) :
    Typed Δ (t.rename r) (a.rename r) := by
  induction h generalizing m with
  | var => rw [← p]; exact .var
  | univ => exact .univ
  | conv _ _ eq ih _ => cases eq; exact ih p
  | pi _ _ ih jh => exact .pi (ih p) (jh (p.lift _))
  | lam _ _ _ ih jh kh => exact .lam (ih p) (jh (p.lift _)) (kh (p.lift _))
  | app _ _ _ _ ih jh kh lh =>
    rw [Term.rename_instantiate]
    exact .app (ih p) (jh (p.lift _)) (kh p) (lh p)

theorem weaken (h : Typed Γ t a) (b : Term (d+n)) :
    Typed (d := d) (n := n+1) (Context.push Γ b) t.weaken a.weaken :=
  rename (m := n+1) (Δ := Context.push Γ b) h (r := Fin.succ) (fun _ => rfl)

def Images (Γ : Context (d+n)) (Δ : Context (d+m)) (s : Subst (d+n) (d+m)) :=
  ∀ i, Typed Δ (s i) ((Γ i).subst s)

theorem Images.lift {s : Subst (d+n) (d+m)} (h : Images Γ Δ s) (b : Term (d+n)) :
    Images (d := d) (n := n+1) (m := m+1) (Context.push Γ b)
      (Context.push Δ (b.subst s)) (Subst.lift s) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [Context.push, Slot.cons_zero, Term.subst_weaken]
    exact .var
  | succ i =>
    simp only [Context.push, Slot.cons_succ, Term.subst_weaken]
    exact weaken (h i) _

theorem subst (h : Typed Γ t a) {s : Subst (d+n) (d+m)} (p : Images Γ Δ s) :
    Typed Δ (t.subst s) (a.subst s) := by
  induction h generalizing m with
  | var => exact p _
  | univ => exact .univ
  | conv _ _ eq ih _ => cases eq; exact ih p
  | pi _ _ ih jh => exact .pi (ih p) (jh (p.lift _))
  | lam _ _ _ ih jh kh => exact .lam (ih p) (jh (p.lift _)) (kh (p.lift _))
  | app _ _ _ _ ih jh kh lh =>
    rw [Term.subst_instantiate]
    exact .app (ih p) (jh (p.lift _)) (kh p) (lh p)

theorem instantiate {x : Term (d+n)} {b : Term (d+(n+1))} {i}
    (h : Typed (d := d) (n := n+1) (Context.push Γ a) b (.univ i))
    (hx : Typed Γ x a) : Typed Γ (b.instantiate x) (.univ i) := by
  apply subst h (s := Fin.cases x Term.var)
  intro j
  cases j using Fin.cases with
  | zero =>
    change Typed Γ x (a.weaken.instantiate x)
    rwa [Term.instantiate_weaken]
  | succ j =>
    change Typed Γ (.var j) ((Γ j).weaken.instantiate x)
    rw [Term.instantiate_weaken]
    exact .var

def inScope {k} (ok : Fin k → Bool) : Term k → Bool
  | .var i => ok i
  | .univ _ => true
  | .pi _ a b | .lam _ a b => inScope ok a && inScope (Slot.cons true ok) b
  | .app _ f x => inScope ok f && inScope ok x

def Valid (Γ : Context (d+n)) (ok : Fin (d+n) → Bool) :=
  ∀ i, ok i = true → ∃ j, Typed Γ (Γ i) (.univ j)

theorem Valid.push {ok : Fin (d+n) → Bool} (v : Valid Γ ok)
    {i} (h : Typed Γ a (.univ i)) :
    Valid (n := n+1) (d := d) (Context.push Γ a) (Slot.cons true ok) := by
  intro j hj
  cases j using Fin.cases with
  | zero => exact ⟨_, weaken h a⟩
  | succ j =>
    obtain ⟨_, p⟩ := v j hj
    exact ⟨_, weaken p a⟩

theorem pi_inv (h : Typed Γ t a) : ∀ {q} {b : Term (d+n)} {c : Term (d+(n+1))},
    t = .pi q b c → ∃ i j, Typed Γ b (.univ i) ∧
      Typed (n := n+1) (d := d) (Context.push Γ b) c (.univ j) := by
  induction h with
  | conv _ _ _ ih _ => exact ih
  | pi ha hb _ _ =>
    intro q b c e
    cases e
    exact ⟨_, _, ha, hb⟩
  | _ => intros; contradiction

/-- Only variables occurring in the input need well-formed lookup types.
This permits ordered checking in one fixed, fully allocated table. -/
theorem Derives.sound (h : Derives d Γ t a) {ok : Fin (d+n) → Bool}
    (v : Valid Γ ok) (p : inScope ok t = true) :
    Typed Γ t a ∧ ∃ i, Typed Γ a (.univ i) := by
  induction h with
  | var => exact ⟨.var, v _ p⟩
  | univ => exact ⟨.univ, _, .univ⟩
  | pi _ _ ih jh =>
    rw [inScope, Bool.and_eq_true] at p
    have A := (ih v p.1).1
    exact ⟨.pi A (jh (v.push A) p.2).1, _, .univ⟩
  | lam _ _ ih jh =>
    rw [inScope, Bool.and_eq_true] at p
    have A := (ih v p.1).1
    obtain ⟨body, _, B⟩ := jh (v.push A) p.2
    exact ⟨.lam A B body, _, .pi A B⟩
  | app _ _ ih jh =>
    rw [inScope, Bool.and_eq_true] at p
    obtain ⟨f, _, F⟩ := ih v p.1
    obtain ⟨_, _, A, B⟩ := pi_inv F rfl
    have x := (jh v p.2).1
    exact ⟨.app A B f x, _, instantiate B x⟩

theorem transport (C : Conversion d) (h : Typed Γ t a) : HasType d C Γ t a := by
  induction h with
  | var => exact .var
  | univ => exact .univ
  | conv _ _ e ih _ => cases e; exact ih
  | pi _ _ ih jh => exact .pi ih jh
  | lam _ _ _ ih jh kh => exact .lam ih jh kh
  | app _ _ _ _ ih jh kh lh => exact .app ih jh kh lh

theorem complete (h : Typed Γ t a) : infer Γ t = some a := by
  induction h with
  | var | univ => rfl
  | conv _ _ e ih _ => cases e; exact ih
  | pi _ _ ih jh | lam _ _ _ ih _ jh | app _ _ _ _ _ _ ih jh => simp [infer, ih, jh]

end Linea.Core.Literal
