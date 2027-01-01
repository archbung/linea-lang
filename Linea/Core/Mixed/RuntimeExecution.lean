import Linea.Core.Mixed.RuntimeSoundness

/-! Execute the same weak machine without a caller-supplied bound.
The read log records only the original external slot lookups. -/
namespace Linea.Core.Mixed.Runtime
open Linea.Core.Runtime (erase)
variable {d n : Nat} {ds : Library d} {ρ : Store d n} {l : Locals d n}
  {x a : Term (d+n)} {u : Budget n}

local instance : WellFoundedRelation {t : Term (d+n) // Acc (Next ds ρ) t} where
  rel a b := Next ds ρ a.val b.val
  wf := by
    constructor
    rintro ⟨t,h⟩
    induction h with
    | intro _ _ ih =>
      constructor
      rintro ⟨y,_⟩ e
      exact ih y e

/-- Execute a deterministic selection of weak transitions until it stops. -/
def drive (choose : (t : Term (d+n)) → Option (Tick ds ρ t))
    (x : Term (d+n)) (h : Acc (Next ds ρ) x) : Term (d+n) × List (Fin n) :=
  match choose x with
  | none => (x,[])
  | some k =>
    let r := drive choose k.next (h.inv ⟨_,k.valid⟩)
    (r.1, reads [k.event] ++ r.2)
termination_by (⟨x,h⟩ : {t : Term (d+n) // Acc (Next ds ρ) t})
decreasing_by exact ⟨_,k.valid⟩

private theorem drive_eq {s : Strategy} {fuel : Nat} {r : Trace ds ρ x}
    (h : Acc (Next ds ρ) x) (runEq : run ds s ρ x fuel = some r) :
    drive (tick ds s ρ) x h = (r.stop, reads r.events) := by
  induction fuel generalizing x r with
  | zero => contradiction
  | succ fuel ih =>
    rw [run] at runEq
    rw [drive]
    cases step : tick ds s ρ x with
    | none =>
      rw [step] at runEq
      cases runEq
      rfl
    | some k =>
      rw [step] at runEq
      obtain ⟨rest,p,rfl⟩ := Option.map_eq_some_iff.mp runEq
      have eq := ih (h.inv ⟨_,k.valid⟩) p
      simp only [eq]
      change (_, reads [k.event] ++ reads rest.events) = (_, reads (k.event :: rest.events))
      cases k.event <;> rfl

/-- Return the actual stop and log. The proof arguments justify recursion
and are erased by Lean. Only the selected strategy controls execution. -/
def observeTotal (s : Strategy) (ok : Checker.Judgment ds l x a u) (c : Closing ds l u ρ) :
    Term (d+n) × List (Fin n) :=
  drive (tick ds s ρ) (erase x) (accessible (c.check ok) (projectErase ρ x))

theorem observeTotal_eq {s : Strategy} {fuel : Nat} {out}
    (ok : Checker.Judgment ds l x a u) (c : Closing ds l u ρ)
    (h : observe ds s ρ x fuel = some out) : observeTotal s ok c = out := by
  obtain ⟨r,e,rfl⟩ := Option.map_eq_some_iff.mp h
  exact drive_eq _ e

theorem observeTotal_eventually (s : Strategy) (ok : Checker.Judgment ds l x a u)
    (c : Closing ds l u ρ) :
    ∃ bound, ∀ fuel ≥ bound, observe ds s ρ x fuel = some (observeTotal s ok c) := by
  obtain ⟨r,b,enough⟩ := run_eventually (ρ := ρ) (c.check ok) s
  refine ⟨b,fun fuel le => ?_⟩
  have h : observe ds s ρ x fuel = some (r.stop,reads r.events) := by
    rw [observe,enough fuel le]; rfl
  rwa [observeTotal_eq ok c h]

/-- Apply the agreement and accounting results directly to the total API. -/
theorem observeTotal_sound {s : Strategy} (ok : Checker.Judgment ds l x a u)
    (c : Closing ds l u ρ) (safe : s ≠ .eagerArms) :
    Outcome ok c s (observeTotal s ok c).1 (observeTotal s ok c).2 := by
  obtain ⟨b,h⟩ := observeTotal_eventually s ok c
  exact observe_result ok c safe (h b (Nat.le_refl _))

end Linea.Core.Mixed.Runtime
