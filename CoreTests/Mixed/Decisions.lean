import CoreTests.Mixed.Preservation
import Linea.Core.Mixed.TotalEvaluation

/-! Run the checker and evaluator on the Console table. The same
observation can have a normal type and fail a live budget. -/
namespace Linea.Core.Mixed.DecisionTests
open ConsoleTests
open PreservationTests.Console (small smallValid result unpaid)
open Linea.Core.Mixed.Checker

private theorem ok : admit ds = true := by decide +kernel

private def inferred {n} {l : Locals 21 n} (v : Valid ds l) (t : T n) : Option (T n) :=
  match inferTotal ok v t with
  | .ok a _ _ => some a
  | .no _ => none

private def returns (t a expected : T 0) : Bool :=
  @decide _ (equal ds .empty t expected a) &&
    (runTotal ds .empty t a Budget.empty).any (fun r => r.value == expected)

-- A roll exposes its stored layer. A single probe sees the step but
-- cannot yet confirm that the result is normal.
#guard returns (observe seed) result (done off)
#guard match check ds .empty (observe seed) result Budget.empty with
  | .isFalse _ => false
  | .isTrue h => (evaluate 1 h).isNone &&
      (evaluate 2 h).any (fun r => r.value == (evaluateTotal h).value)

-- The seed already has receiver type. The continuation must still
-- reintroduce the transition after every reply, even under a lambda.
private def intro : T 0 := .app .one g seed
private def mapped : T 0 :=
  write onBit (.lam .one bit (.app .one (@g 1) (after seed.weaken (.var 0))))
#guard inferred (l := .empty) trivial (observe intro) == some result
#guard returns (observe intro) result mapped
#guard !@decide _ (equal ds .empty (observe intro) (write onBit (continuation seed)) result)

-- Partial application leaves a function. Supplying the seed produces
-- a normal receiver whose observation still computes.
#guard returns g (.pi .one R (@R 1)) g
#guard returns intro R intro

-- Open static equality and replay do not require payment. The budget
-- for the ignored local distinguishes rejection from a successful run.
private def live := Budget.single (0 : Fin 1)
private def unused : Budget 1 := fun _ => .zero
#guard inferred smallValid unpaid == some result
#guard @decide _ (equal ds small unpaid (done off) result)
#guard verdict (some (check ds small unpaid result live)) == .rejected
#guard (runTotal ds small unpaid result live).isNone
#guard (runTotal ds small unpaid result unused).any (fun r => r.value == done off)
#guard verdict (tryEqual ds 1 small unpaid (done off) result) == .exhausted

private def layerPlan : Certificate.Plan 21 1 := .app (.app .atom .atom) .atom
private def observedPlan : Certificate.Plan 21 1 := .app .atom (.app .atom layerPlan)
private def outline : Certificate.Outline 21 1 := .push .empty .atom
#guard Certificate.verify ds small unpaid result unused outline observedPlan
#guard !Certificate.verify ds small unpaid result live outline observedPlan
#guard Certificate.verifyEqual ds small unpaid (done off) result
  outline observedPlan layerPlan ⟨[.iota],[]⟩
#guard !Certificate.verifyEqual ds small unpaid (done off) result
  outline observedPlan layerPlan ⟨[.beta],[]⟩

-- Both applications discard the erased argument. Only a bit may fill
-- that position, even if the same raw path reaches the same normal form.
private def ignored (x : T 0) : T 0 := .app .zero (.lam .zero bit (observe seed.weaken)) x
#guard returns (ignored off) result (done off)
#guard Replay.compare (program ds) (ignored seed) (done off) ⟨[.beta,.iota],[]⟩
#guard (inferred (l := .empty) trivial (ignored seed)).isNone
#guard !@decide _ (equal ds .empty (ignored seed) (done off) result)
#guard !@decide _ (equal ds .empty (done off) (ignored seed) result)
#guard (runTotal ds .empty (ignored seed) result Budget.empty).isNone

-- The proposed type reduces to the same layer type in both cases.
-- A discarded observation sorts, but a discarded bit has the wrong type.
private def expanded (x : T 1) : T 1 := .app .zero (.lam .zero result (@result 2)) x
#guard verdict (tryCheck ds 1 small unpaid (expanded unpaid) unused) == .exhausted
#guard @decide _ (check ds small unpaid (expanded unpaid) unused)
#guard Replay.compare (program ds) (expanded off) result ⟨[.beta],[]⟩
#guard !@decide _ (check ds small unpaid (expanded off) unused)

-- Even reflexive comparisons must validate unused locals and the table.
#guard !@decide _ (equal ds (.push .empty off) unpaid unpaid result)
#guard verdict (tryCheck (ds ++ ds) 0 .empty (.univ 0) (.univ 1) Budget.empty) == .rejected

-- Reusing admission still checks every request, including the local
-- telescope, the proposed type, the live budget and the search limit.
private def admitted := tryCheckWithAdmission ds (.isTrue ok) (n := 1)

#guard verdict (admitted 64 small unpaid result unused) == .accepted
#guard verdict (admitted 64 small unpaid result live) == .rejected
#guard verdict (admitted 64 small unpaid bit unused) == .rejected
#guard verdict (admitted 64 (.push .empty off) unpaid result unused) == .rejected
#guard verdict (admitted 1 small unpaid (expanded unpaid) unused) == .exhausted

end Linea.Core.Mixed.DecisionTests
