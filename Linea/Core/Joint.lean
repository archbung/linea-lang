import Linea.Core.Reduction

/-! Counted paths for comparing source and runtime cost. -/
namespace Linea.Core

/-- Finite paths indexed by the exact number of contractions. -/
inductive Counted {α : Type} (R : α → α → Prop) : Nat → α → α → Prop where
  | nil : Counted R 0 x x
  | snoc : Counted R k x y → R y z → Counted R (k+1) x z

variable {α : Type} {R : α → α → Prop} {x y : α} {k : Nat}

theorem Counted.path (h : Counted R k x y) : Path R x y := by
  induction h with
  | nil => exact .nil
  | snoc _ r ih => exact .snoc ih r

theorem Path.counted (h : Path R x y) : ∃ j, Counted R j x y := by
  induction h with
  | nil => exact ⟨0,.nil⟩
  | snoc _ r ih =>
    obtain ⟨j,p⟩ := ih
    exact ⟨j+1,.snoc p r⟩

end Linea.Core
