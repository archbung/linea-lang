import Linea.Core.BoundedCodes

namespace BoundedCodeTests
open Linea.Core.BoundedCodes Linea.Core.BoundedCodes.Tower

theorem levels (i : Nat) :
    (table 1).admit = true ∧ Small 1 (code i) ∧
    (table 0).load = true ∧ (table 0).admit = false ∧ ¬ Small 0 (code i) :=
  ⟨admitted, small i, too_low.1, too_low.2.2, not_small_zero i⟩

-- The direct child at index zero uses one node. Its parent needs strictly more.
theorem strict :
    Holds (children layer 2 0) leaf ∧ ¬ Holds (children layer 1 0) leaf := by
  rw [children_iff, children_iff]
  exact ⟨⟨by decide, (decode 0 leaf).mpr .leaf⟩, fun h => Nat.lt_irrefl _ h.1⟩

-- The unreachable fiber really is invalid at every level.
theorem guard_matters (l : Nat) :
    Small l (guarded (· < 0) (fun _ => .invalid)) ∧
    ¬ Small l (guarded (· < 1) (fun _ => .invalid)) := by
  refine ⟨guarded_small (fun _ h => False.elim ((Nat.not_lt_zero _) h)), ?_⟩
  intro h
  exact (h.2 (.num 0) ⟨0, rfl⟩).2 .star ⟨by decide, rfl⟩

def onlySeven (n : Nat) := n = 7
def one := step 0 onlySeven leaf 7

theorem two_levels : Holds (code 2) (step 1 (· = 9) one 9) :=
  (decode 2 _).mpr (.step (.step .leaf rfl) rfl)

theorem wrong_index : ¬ Holds (code 0) one := by
  intro h
  cases (decode 0 one).mp h

theorem wrong_payload : ¬ Holds (code 1) (step 0 onlySeven leaf 6) := by
  intro h
  generalize he : step 0 onlySeven leaf 6 = v at h
  cases (decode 1 v).mp h with
  | step _ hx =>
    simp [step, box, branch] at he
    obtain ⟨_, rfl, _, rfl⟩ := he
    exact (by decide : 6 ≠ 7) hx

theorem wrong_size : ¬ Holds (code 1) (box 3 (branch 0 onlySeven leaf 7)) := by
  intro h
  generalize he : box 3 (branch 0 onlySeven leaf 7) = v at h
  cases (decode 1 v).mp h with
  | step =>
    simp [step, box, branch] at he
    obtain ⟨bad, _, rfl, _⟩ := he
    contradiction

end BoundedCodeTests
