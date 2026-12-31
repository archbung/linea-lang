/-! Predicative level expressions in a declaration with n parameters.
`le_iff` and `equal_iff` decide the corresponding relations under every
assignment. Level variables are separate from the term context. -/
namespace Linea.Core

inductive Level (n : Nat) where
  | zero
  | var : Fin n → Level n
  | succ : Level n → Level n
  | max : Level n → Level n → Level n
  deriving DecidableEq, Repr

namespace Level
variable {n m : Nat}

/-- Check a resolved position before using it as a level parameter. -/
def param? (n i : Nat) : Option (Level n) :=
  if h : i < n then some (.var ⟨i,h⟩) else none

def eval (ρ : Fin n → Nat) : Level n → Nat
  | .zero => 0
  | .var i => ρ i
  | .succ a => eval ρ a + 1
  | .max a b => Max.max (eval ρ a) (eval ρ b)

def subst (σ : Fin n → Level m) : Level n → Level m
  | .zero => .zero
  | .var i => σ i
  | .succ a => .succ (subst σ a)
  | .max a b => .max (subst σ a) (subst σ b)

theorem eval_subst (ρ : Fin m → Nat) (σ : Fin n → Level m) (a : Level n) :
    eval ρ (subst σ a) = eval (fun i => eval ρ (σ i)) a := by
  induction a <;> simp only [subst, eval, *]

/-- The value when every parameter is zero. -/
def base (a : Level n) := eval (fun _ => 0) a

/-- Zero marks absence. The code k+1 denotes a largest offset of k. -/
def code (i : Fin n) : Level n → Nat
  | .zero => 0
  | .var j => if i = j then 1 else 0
  | .succ a =>
    let k := code i a
    if k = 0 then 0 else k + 1
  | .max a b => Max.max (code i a) (code i b)

private def contribution (x k : Nat) := if k = 0 then 0 else x + (k - 1)

private theorem join (x i j : Nat) :
    contribution x (Max.max i j) = Max.max (contribution x i) (contribution x j) := by
  unfold contribution
  repeat first | split | omega

/-- A bound must cover the constant part and each shifted parameter.
An absent parameter imposes no further condition. -/
private theorem upper (ρ : Fin n → Nat) (a : Level n) (b : Nat) :
    eval ρ a ≤ b ↔ base a ≤ b ∧ ∀ i, contribution (ρ i) (code i a) ≤ b := by
  unfold base
  induction a generalizing b with
  | zero => simp [eval, code, contribution]
  | var j =>
    simp only [eval, code]
    constructor
    · intro h
      refine ⟨Nat.zero_le _, fun i => ?_⟩
      by_cases e : i = j
      · simpa [e, contribution] using h
      · simp [e, contribution]
    · intro h
      simpa [contribution] using h.2 j
  | succ a ih =>
    cases b with
    | zero => simp [eval]
    | succ b =>
      simp only [eval, code, Nat.succ_le_succ_iff, ih]
      apply and_congr_right
      intro _
      apply forall_congr'
      intro i
      cases code i a with
      | zero => simp [contribution]
      | succ k => simp [contribution, ← Nat.add_assoc]
  | max a b ha hb =>
    simp only [eval, code, join, Nat.max_le, ha, hb, forall_and]
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,
           fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩

/-- Raise just one variable to make its offset observable above the constant. -/
private theorem probe (i : Fin n) (x : Nat) (a : Level n) :
    eval (fun j => if i = j then x else 0) a =
      Max.max (base a) (contribution x (code i a)) := by
  unfold base
  induction a with
  | zero => rfl
  | var j => by_cases e : i = j <;> simp [eval, code, contribution, e]
  | succ a ih =>
    rw [eval, ih, code, eval]
    unfold contribution
    repeat first | split | omega
  | max a b ha hb =>
    rw [eval, ha, hb, code, join, eval]
    omega

def le (a b : Level n) : Bool :=
  decide (base a ≤ base b ∧ ∀ i, code i a ≤ code i b)

theorem le_iff (a b : Level n) :
    le a b = true ↔ ∀ ρ, eval ρ a ≤ eval ρ b := by
  rw [le, decide_eq_true_iff]
  constructor
  · intro h ρ
    have bound := (upper ρ b _).mp (Nat.le_refl _)
    refine (upper ρ a _).mpr ⟨Nat.le_trans h.1 bound.1, fun i => ?_⟩
    apply Nat.le_trans _ (bound.2 i)
    have := h.2 i
    unfold contribution
    repeat first | split | omega
  · intro h
    refine ⟨h (fun _ => 0), fun i => ?_⟩
    have test := h (fun j => if i = j then base b + 1 else 0)
    rw [probe, probe] at test
    unfold contribution at test
    repeat first | split at test | omega

def equal (a b : Level n) : Bool := le a b && le b a

theorem equal_iff (a b : Level n) :
    equal a b = true ↔ ∀ ρ, eval ρ a = eval ρ b := by
  rw [equal, Bool.and_eq_true, le_iff, le_iff]
  exact ⟨fun h ρ => Nat.le_antisymm (h.1 ρ) (h.2 ρ),
    fun h => ⟨fun ρ => Nat.le_of_eq (h ρ), fun ρ => Nat.le_of_eq (h ρ).symm⟩⟩

/-- Specialization may identify distinct parameters. Equality survives
even when the substitution introduces more parameters. -/
theorem equal_subst {a b : Level n} (h : equal a b = true) (σ : Fin n → Level m) :
    equal (subst σ a) (subst σ b) = true := by
  apply (equal_iff _ _).mpr
  intro ρ
  rw [eval_subst, eval_subst]
  exact (equal_iff a b).mp h _

end Level
end Linea.Core
