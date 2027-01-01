import Linea.Core.Semantics.Operations

/-! The graph representation distinguishes both branch numbers and payloads. -/
namespace Linea.Core.Semantics.GraphReal
open Operations
open Domain (D atom)

theorem tagInjective {j k : Nat} {p q : D} (h : tag j p = tag k q) :
    j = k ∧ p = q := by
  induction j generalizing k with
  | zero =>
    cases k <;> simp [tag,pair,atom,Domain.node_eq] at h
    exact ⟨rfl,h⟩
  | succ j ih =>
    cases k <;> simp [tag,pair,atom,Domain.node_eq] at h
    obtain ⟨rfl,rfl⟩ := ih h
    exact ⟨rfl,rfl⟩

end Linea.Core.Semantics.GraphReal
