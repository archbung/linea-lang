import Linea.Core.Normalization

/-! Total decisions on scoped syntax. Admission and telescope validity are
part of each question. Once admission succeeds, `Library.typedSN` supplies
accessibility for the typed calls to `normalize` inside the checker. -/
namespace Linea.Core.Checker
variable {d n : Nat}

/-- Decide the full judgment, including demand at the supplied budget. -/
def check (ds : Library d) (l : Locals d n) (t a : Term (d+n)) (u : Budget n) :
    Decidable (Judgment ds l t a u) :=
  if ok : ds.admit then decideCheck ok (TypedSN.sorted (Library.typedSN ok)) l t a u
  else .isFalse fun h => ok h.1

/-- Decide conversion at a common type. Both terms must typecheck before
comparison, even when a β step would discard an ill-typed argument. -/
def equal (ds : Library d) (l : Locals d n) (x y a : Term (d+n)) :
    Decidable (EqualAt ds l x y a) :=
  if ok : ds.admit then decideEqual ok (Library.typedSN ok) l x y a
  else .isFalse fun h => ok h.1

theorem accepted_iff {P : Prop} (r : Decidable P) :
    verdict (some r) = .accepted ↔ P := by
  cases r <;> simp_all [verdict]

theorem rejected_iff {P : Prop} (r : Decidable P) :
    verdict (some r) = .rejected ↔ ¬ P := by
  cases r <;> simp_all [verdict]

theorem never_exhausted {P : Prop} (r : Decidable P) :
    verdict (some r) ≠ .exhausted := by
  cases r <;> simp [verdict]

variable (ds : Library d) (l : Locals d n) (t x y a : Term (d+n)) (u : Budget n)

theorem check_accepted :
    verdict (some (check ds l t a u)) = .accepted ↔ Judgment ds l t a u :=
  accepted_iff _

theorem check_rejected :
    verdict (some (check ds l t a u)) = .rejected ↔ ¬ Judgment ds l t a u :=
  rejected_iff _

theorem equal_accepted :
    verdict (some (equal ds l x y a)) = .accepted ↔ EqualAt ds l x y a :=
  accepted_iff _

theorem equal_rejected :
    verdict (some (equal ds l x y a)) = .rejected ↔ ¬ EqualAt ds l x y a :=
  rejected_iff _

end Linea.Core.Checker
