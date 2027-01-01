import Linea.Core.Checker

/-! A complete decision always gives a conclusive verdict. -/
namespace Linea.Core.Checker

theorem accepted_iff {P : Prop} (r : Decidable P) :
    verdict (some r) = .accepted ↔ P := by
  cases r <;> simp_all [verdict]

theorem rejected_iff {P : Prop} (r : Decidable P) :
    verdict (some r) = .rejected ↔ ¬ P := by
  cases r <;> simp_all [verdict]

theorem never_exhausted {P : Prop} (r : Decidable P) :
    verdict (some r) ≠ .exhausted := by
  cases r <;> simp [verdict]

end Linea.Core.Checker
