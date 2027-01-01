import CoreTests.Mixed.Preservation
import Linea.Core.Mixed.Normalization

/-! Use the same typed observations as preservation. Normalization
must cover the original term and its given type before any reduction
or usage check. -/
namespace Linea.Core.Mixed.PreservationTests

namespace Console
open ConsoleTests

private theorem admittedTable : admit ds = true := by decide +kernel

example : (¬ Usage.Demand (signature ds) unpaid (fun _ => .one)) ∧
    Marked.StronglyNormalizing (program ds) unpaid ∧
    Marked.StronglyNormalizing (program ds) (@result 1) :=
  ⟨unpaidLive, Mixed.normalizeBoth admittedTable smallValid unpaidInput⟩

-- This state lives in Type 1. Its observer returns the Type 0 response.
example : Marked.StronglyNormalizing (program ds) (n := 3) (observe (.app .one callback (.var 0))) ∧
    Marked.StronglyNormalizing (program ds) (@result 3) :=
  Mixed.normalizeBoth admittedTable largeValid highInput

-- The compatible relation still reaches the observation inside the lambda.
example : Step (program ds) (n := 0) (.lam .one R unpaid) (.lam .one R (done off)) ∧
    Marked.StronglyNormalizing (program ds) (n := 0) (.lam .one R unpaid) ∧
    Marked.StronglyNormalizing (program ds) (n := 0) (.pi .one R result) := by
  obtain ⟨_,_,domain⟩ := smallValid
  obtain ⟨_,codomain⟩ := unpaidInput.regular (Ready.ofValid smallValid (loaded admittedTable)).valid
  exact ⟨.lamR unpaidStep, Mixed.normalizeBoth admittedTable (l := .empty) trivial
    (.lam domain codomain unpaidInput)⟩

-- Conversion expands the given type with the same observation in an
-- erased argument. It can reduce before the outer beta discards it.
private def expanded : T 1 := .app .zero (.lam .zero result (@result 1).weaken) unpaid

example : Step (program ds) expanded (.app .zero (.lam .zero result (@result 1).weaken) (done off)) ∧
    Marked.StronglyNormalizing (program ds) unpaid ∧
    Marked.StronglyNormalizing (program ds) expanded := by
  obtain ⟨i,domain⟩ := unpaidInput.regular (Ready.ofValid smallValid (loaded admittedTable)).valid
  have typed : Typed ds (small.context (signature ds)) expanded (.univ i) :=
    .app (b := .univ i) domain .univ (.lam domain .univ (domain.weaken result)) unpaidInput
  have conversion : Conv (program ds) expanded (@result 1) := by
    have step : Step (program ds) expanded ((@result 1).weaken.instantiate unpaid) := .beta
    rw [Term.instantiate_weaken] at step
    exact .red step
  exact ⟨.appR unpaidStep,
    Mixed.normalizeBoth admittedTable smallValid (.conv unpaidInput typed conversion.symm)⟩

end Console

namespace Indexed
open IndexedTests

-- The open request selects a response whose successor index depends
-- on the reply supplied to the stored continuation.
example : Marked.StronglyNormalizing (program table) (.app .one askAt request) ∧
    Marked.StronglyNormalizing (program table) result :=
  Mixed.normalizeBoth (by decide +kernel) contextValid input

end Indexed
end Linea.Core.Mixed.PreservationTests
