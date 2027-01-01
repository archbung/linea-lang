/-! A failed search distinguishes rejection from exhaustion. -/
namespace Linea.Core.Checker

inductive Verdict where
  | accepted
  | rejected
  | exhausted
  deriving DecidableEq, Repr

def verdict {P : Prop} : Option (Decidable P) → Verdict
  | some (.isTrue _) => .accepted
  | some (.isFalse _) => .rejected
  | none => .exhausted

theorem accepted {P : Prop} {r : Option (Decidable P)} (h : verdict r = .accepted) : P := by
  cases r with
  | none => contradiction
  | some d => cases d <;> first | assumption | contradiction

theorem rejected {P : Prop} {r : Option (Decidable P)} (h : verdict r = .rejected) : ¬ P := by
  cases r with
  | none => contradiction
  | some d => cases d <;> first | assumption | contradiction

end Linea.Core.Checker
