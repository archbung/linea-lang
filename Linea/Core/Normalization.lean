import Linea.Core.Normalization.Declarations

/-! Strong normalization follows from admission and static typing, including
under binders and in erased arguments. The result uses the original Step
relation and includes declarations with more than one scrutiny mode.
Follow Library.normalizeBoth to admittedBoth in Declarations. -/

namespace Linea.Core
variable {d n : Nat} {ds : Library d}

/-- All compatible reduction paths terminate for any statically typed
term in a valid open telescope. No usage premise is needed. -/
theorem Library.typedSN (ok : ds.admit = true) : Checker.TypedSN ds :=
  Reducibility.Computability.admittedSN ok

/-- Both the term and its given type are accessible. -/
theorem Library.normalizeBoth (ok : ds.admit = true) {l : Locals d n} {t a : Term (d+n)}
    (v : Checker.Valid ds l) (h : Checker.Typing ds l t a) :
    StronglyNormalizing ds t ∧ StronglyNormalizing ds a :=
  Reducibility.Computability.admittedBoth ok v h

end Linea.Core
