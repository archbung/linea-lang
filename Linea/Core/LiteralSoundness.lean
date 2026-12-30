import Linea.Core.Reduction

/-!
# Literal inference in a context formed with conversion

A slot type may need computation to inhabit a universe. Literal inference
can still return that type on lookup. Recover the formation premises for
lambdas and applications using the context's own conversion throughout.
-/
namespace Linea.Core

variable {d n m : Nat} {C : Conversion d} {Γ : Context (d+n)} {Δ : Context (d+m)}
  {t a x : Term (d+n)}

/-- Conversion must survive substitution for locals. The declaration
prefix stays fixed, as in `Conv.subst`. -/
def Conversion.Stable (C : Conversion d) : Prop :=
  ∀ {n m} {a b : Term (d+n)} {s : Subst (d+n) (d+m)}, C a b → Fixed s →
    C (a.subst s) (b.subst s)

namespace Conversion.Stable

private theorem rename (sc : Conversion.Stable C) (h : HasType d C Γ t a)
    {r : Ren (d+n) (d+m)} (p : Ren.Fixed r) (k : Literal.Respects Γ Δ r) :
    HasType d C Δ (t.rename r) (a.rename r) := by
  induction h generalizing m with
  | var => rw [← k]; exact .var
  | univ => exact .univ
  | conv _ _ eq ih jh =>
    refine .conv (ih p k) (jh p k) ?_
    rw [Term.rename_eq_subst, Term.rename_eq_subst]
    exact sc eq p.images
  | pi _ _ ih jh => exact .pi (ih p k) (jh p.lift (k.lift _))
  | lam _ _ _ ih jh kh => exact .lam (ih p k) (jh p.lift (k.lift _)) (kh p.lift (k.lift _))
  | app _ _ _ _ ih jh kh lh =>
    rw [Term.rename_instantiate]
    exact .app (ih p k) (jh p.lift (k.lift _)) (kh p k) (lh p k)

private theorem weaken (sc : Conversion.Stable C) (h : HasType d C Γ t a) (b : Term (d+n)) :
    HasType d C (n := n+1) (Context.push Γ b) t.weaken a.weaken :=
  sc.rename h Ren.fixed_succ (fun _ => rfl)

/-- Type every image at the substituted slot type, including declarations. -/
def Images (C : Conversion d) (Γ : Context (d+n)) (Δ : Context (d+m))
    (s : Subst (d+n) (d+m)) := ∀ i, HasType d C Δ (s i) ((Γ i).subst s)

variable {s : Subst (d+n) (d+m)}

private theorem lift (sc : Conversion.Stable C) (h : Images C Γ Δ s) (b : Term (d+n)) :
    Images C (n := n+1) (m := m+1) (Context.push Γ b)
      (Context.push Δ (b.subst s)) (Subst.lift s) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [Context.push, Slot.cons_zero, Term.subst_weaken]
    exact .var
  | succ i =>
    simp only [Context.push, Slot.cons_succ, Term.subst_weaken]
    exact sc.weaken (h i) _

/-- The typing induction needs only substitution stability of conversion. -/
theorem subst (sc : Conversion.Stable C) (h : HasType d C Γ t a)
    (p : Fixed s) (k : Images C Γ Δ s) :
    HasType d C Δ (t.subst s) (a.subst s) := by
  induction h generalizing m with
  | var => exact k _
  | univ => exact .univ
  | conv _ _ eq ih jh => exact .conv (ih p k) (jh p k) (sc eq p)
  | pi _ _ ih jh => exact .pi (ih p k) (jh p.lift (sc.lift k _))
  | lam _ _ _ ih jh kh => exact .lam (ih p k) (jh p.lift (sc.lift k _)) (kh p.lift (sc.lift k _))
  | app _ _ _ _ ih jh kh lh =>
    rw [Term.subst_instantiate]
    exact .app (ih p k) (jh p.lift (sc.lift k _)) (kh p k) (lh p k)

private theorem instantiate (sc : Conversion.Stable C) {b : Term (d+(n+1))} {i}
    (h : HasType d C (n := n+1) (Context.push Γ a) b (.univ i))
    (hx : HasType d C Γ x a) : HasType d C Γ (b.instantiate x) (.univ i) := by
  apply sc.subst h (Subst.preserves_instantiate x)
  intro j
  cases j using Fin.cases with
  | zero =>
    change HasType d C Γ x (a.weaken.instantiate x)
    rwa [Term.instantiate_weaken]
  | succ j =>
    change HasType d C Γ (.var j) ((Γ j).weaken.instantiate x)
    rw [Term.instantiate_weaken]
    exact .var

private theorem push (sc : Conversion.Stable C)
    (v : ∀ i, ∃ j, HasType d C Γ (Γ i) (.univ j)) {k} (h : HasType d C Γ a (.univ k)) :
    ∀ i, ∃ j, HasType d C (n := n+1) (Context.push Γ a) (Context.push Γ a i) (.univ j) := by
  intro i
  cases i using Fin.cases with
  | zero => exact ⟨_, sc.weaken h a⟩
  | succ i =>
    obtain ⟨_, p⟩ := v i
    exact ⟨_, sc.weaken p a⟩

private theorem lookup {S : Signature d} {l : Locals d n} (sc : Conversion.Stable C)
    (sig : ∀ i, ∃ j, HasType d C (n := 0) S.types (S.types i) (.univ j))
    (valid : l.Valid S C) :
    ∀ i, ∃ j, HasType d C (l.context S) (l.context S i) (.univ j) := by
  induction l with
  | empty => exact sig
  | push _ _ ih =>
    obtain ⟨v, _, p⟩ := valid
    exact sc.push (ih v) p

end Conversion.Stable

namespace Literal

private theorem piFormation (h : HasType d C Γ t a) : ∀ {q} {b : Term (d+n)} {c : Term (d+(n+1))},
    t = .pi q b c → ∃ i j, HasType d C Γ b (.univ i) ∧
      HasType d C (n := n+1) (Context.push Γ b) c (.univ j) := by
  induction h with
  | conv _ _ _ ih _ => exact ih
  | pi ha hb _ _ =>
    intro q b c e
    cases e
    exact ⟨_, _, ha, hb⟩
  | _ => intros; contradiction

/-- Checking the lookup types with the same stable conversion suffices.
In particular, those types need not pass literal inference themselves. -/
theorem Derives.soundWith (h : Derives d Γ t a) (sc : Conversion.Stable C)
    (v : ∀ i, ∃ j, HasType d C Γ (Γ i) (.univ j)) :
    HasType d C Γ t a ∧ ∃ i, HasType d C Γ a (.univ i) := by
  induction h with
  | var => exact ⟨.var, v _⟩
  | univ => exact ⟨.univ, _, .univ⟩
  | pi _ _ ih jh =>
    have A := (ih v).1
    exact ⟨.pi A (jh (sc.push v A)).1, _, .univ⟩
  | lam _ _ ih jh =>
    have A := (ih v).1
    obtain ⟨body, _, B⟩ := jh (sc.push v A)
    exact ⟨.lam A B body, _, .pi A B⟩
  | app _ _ ih jh =>
    obtain ⟨f, _, F⟩ := ih v
    obtain ⟨_, _, A, B⟩ := piFormation F rfl
    have arg := (jh v).1
    exact ⟨.app A B f arg, _, sc.instantiate B arg⟩

/-- Successful literal inference yields a typing derivation and a formed
result type for any stable conversion validating the signature and locals.
This requires neither library admission nor a conversion decision procedure. -/
theorem infer_sound {S : Signature d} {l : Locals d n} (sc : Conversion.Stable C)
    (sig : ∀ i, ∃ j, HasType d C (n := 0) S.types (S.types i) (.univ j))
    (valid : l.Valid S C) (h : infer (l.context S) t = some a) :
    HasType d C (l.context S) t a ∧ ∃ i, HasType d C (l.context S) a (.univ i) :=
  (derives h).soundWith sc (sc.lookup sig valid)

end Literal
end Linea.Core
