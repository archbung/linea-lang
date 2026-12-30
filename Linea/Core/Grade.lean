/-!
A shared allowance for two alternatives, following the B-Elim rule in
Atkey, *Syntax and Semantics of Quantitative Type Theory* (2018).
-/
namespace Linea.Core

/-- Zero and one are exact. Only unrestricted use permits either. -/
inductive Grade where
  | zero
  | one
  | many
  deriving DecidableEq

namespace Grade

instance : LE Grade := ⟨fun used allowed => used = allowed ∨ allowed = many⟩

instance (a b : Grade) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a = b ∨ b = many))

/-- Both possible branches must fit. The guard is charged separately.
A numerical maximum would let zero uses in one arm satisfy an exact
one-use promise just because the other arm uses the input once. -/
def join (a b : Grade) : Grade := if a = b then a else many

/-- The shared allowance is the least one covering both branch demands. -/
theorem join_le_iff (a b limit : Grade) :
    join a b ≤ limit ↔ a ≤ limit ∧ b ≤ limit := by
  cases a <;> cases b <;> cases limit <;> decide

/-- An exact-use promise fails if either alternative drops the variable. -/
theorem linear_iff (a b : Grade) :
    join a b ≤ one ↔ a = one ∧ b = one := by
  rw [join_le_iff]
  cases a <;> cases b <;> decide

end Grade
end Linea.Core
