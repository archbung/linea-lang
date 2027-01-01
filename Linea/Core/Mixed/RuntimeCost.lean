import Linea.Core.Mixed.RuntimeCharge

/-! Count external lookups in actual runs. A weak evaluator can return
a closure or a constructor with deferred work. Account for the demand
of that term before concluding exact use from the log. -/
namespace Linea.Core.Mixed.Runtime
open Usage Budget
open Linea.Core.Runtime (demand)
variable {d n : Nat} {ds : Library d} {ρ : Store d n} {s : Strategy}
  {u : Budget n} {x y : Term (d+n)} {log : List (Fin n)} {fuel : Nat}

private def multiplicity : Nat → Grade
  | 0 => .zero
  | 1 => .one
  | _ => .many

/-- Count by original slot, even if two slots contain identical values. -/
def readBudget (log : List (Fin n)) : Budget n :=
  fun i => multiplicity (log.countP fun j => j.val == i.val)

private theorem equal (a b : Nat) : ((a == b) = true) = (a = b) := Nat.beq_eq

theorem honors_iff : honors u log = true ↔ Fits (readBudget log) u := by
  simp only [honors, List.all_eq_true, List.mem_finRange, forall_const, Fits, readBudget]
  apply forall_congr'
  intro i
  generalize log.countP (fun j => j.val == i.val) = k
  match k with
  | 0 | 1 | _+2 =>
    cases u i <;> simp only [equal, multiplicity, Nat.succ_ne_zero, Nat.succ.injEq] <;> decide

theorem readBudget_cons (i : Fin n) (log : List (Fin n)) :
    readBudget (i :: log) = add (single i) (readBudget log) := by
  funext j
  simp only [readBudget, List.countP_cons, add, single]
  by_cases e : j = i
  · subst j
    simp only [equal, ite_true]
    generalize log.countP (fun j => j.val == i.val) = k
    cases k with
    | zero => rfl
    | succ k => cases k <;> rfl
  · have ne : i.val ≠ j.val := fun h => e (Fin.ext h.symm)
    simp only [equal, ite_eq_right ne, ite_eq_right e]
    rfl

private theorem event_cons (e : Event n) (events : List (Event n)) :
    readBudget (reads (e :: events)) = add (charge e) (readBudget (reads events)) := by
  cases e with
  | read i => exact readBudget_cons i (reads events)
  | beta | rule => rfl

theorem supported_tail {c v : Budget n} (k : Fits (add c v) u) :
    Supported v u := by
  intro i nz
  apply Supported.ofFits k i
  simp only [add]
  revert nz
  cases c i <;> cases v i <;> decide

/-- At each tick, payment for the next term suffices for the remaining
run. Only slots live at entry can be live again after the tick. -/
theorem run_budget {r : Trace ds ρ x}
    (ok : load ds = true) (safe : s ≠ .eagerArms)
    (store : ∀ i, u i ≠ .zero →
      Usage.Demand (signature ds) (close ρ (Slot.loc i)) (empty : Budget 0))
    (pay : Usage.Demand (signature ds) x u) (result : run ds s ρ x fuel = some r) :
    ∃ v, Usage.Demand (signature ds) r.stop v ∧ Fits (add (readBudget (reads r.events)) v) u := by
  induction fuel generalizing x u with
  | zero => cases result
  | succ k ih =>
    rw [run] at result
    split at result
    · cases result
      exact ⟨u, pay, fits_self⟩
    · rename_i step h
      obtain ⟨v, next, fits⟩ := tick_budget ok safe store pay h
      obtain ⟨rest, tail, rfl⟩ := Option.map_eq_some_iff.mp result
      obtain ⟨w, done, cost⟩ := ih (fun i live => store i (supported_tail fits i live)) next tail
      refine ⟨w, done, ?_⟩
      change Fits (add (readBudget (reads (step.event :: rest.events))) w) u
      rw [event_cons, add_assoc]
      exact (fits_self.add cost).trans fits

/-- Conservation for either selective strategy. A reported stop
may still owe external reads through deferred operands and closures. -/
theorem observe_budget (ok : load ds = true) (safe : s ≠ .eagerArms)
    (store : ∀ i, u i ≠ .zero →
      Usage.Demand (signature ds) (close ρ (Slot.loc i)) (empty : Budget 0))
    (pay : Usage.Demand (signature ds) x u) (obs : observe ds s ρ x fuel = some (y,log)) :
    ∃ v, Usage.Demand (signature ds) y v ∧ Fits (add (readBudget log) v) u := by
  obtain ⟨r, result, eq⟩ := Option.map_eq_some_iff.mp obs
  cases eq
  exact run_budget ok safe store ((demand _).mpr pay) result

theorem empty_fits {S : Signature d}
    (pay : Usage.Demand S y u) (done : Usage.Demand S y empty) : Fits empty u := by
  obtain ⟨a, e, k⟩ := Use.principal pay
  obtain ⟨b, f, l⟩ := Use.principal done
  cases Option.some.inj (e.symm.trans f)
  intro i
  have p := k (Slot.loc i)
  have q := l (Slot.loc i)
  simp only [allowance, Slot.split_loc] at p q
  rcases q with eq | no
  · rw [← eq]
    exact p
  · cases no

/-- With no outstanding demand, each linear slot was read exactly
once and no erased slot was read. Unrestricted counts are unconstrained. -/
theorem observe_honors (ok : load ds = true) (safe : s ≠ .eagerArms)
    (store : ∀ i, u i ≠ .zero →
      Usage.Demand (signature ds) (close ρ (Slot.loc i)) (empty : Budget 0))
    (pay : Usage.Demand (signature ds) x u) (obs : observe ds s ρ x fuel = some (y,log))
    (done : Usage.Demand (signature ds) y empty) : honors u log = true := by
  obtain ⟨_, rem, fits⟩ := observe_budget ok safe store pay obs
  apply honors_iff.mpr
  have h := (fits_self.add (empty_fits rem done)).trans fits
  rwa [add_empty] at h
end Linea.Core.Mixed.Runtime
