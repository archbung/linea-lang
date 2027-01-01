import Linea.Core.Mixed.ErasedRoot

/-! A source step either disappears or takes one compatible runtime step.
In the other direction a patched root can fire on a neutral scrutinee.
For payment we can use the source step on the patched term, because
patching leaves the scanner state unchanged. -/
namespace Linea.Core.Mixed.Runtime
open Usage Budget
open Linea.Core.Runtime (dummy erase scanErase Funded funded split instantiate)

variable {d : Nat}

inductive Move (ds : Library d) : {n : Nat} → Term (d+n) → Term (d+n) → Prop where
  | rule : root ds x = some y → Move ds x y
  | beta : Move ds (.app q (.lam q dummy body) x) (body.instantiate x)
  | body {n : Nat} {b e : Term (d+(n+1))} {q : Grade} :
      Move ds b e → Move ds (.lam q dummy b) (.lam q dummy e)
  | left : Move ds x y → Move ds (.app q x b) (.app q y b)
  | right : q ≠ .zero → Move ds x y → Move ds (.app q a x) (.app q a y)

abbrev Moves (ds : Library d) {n} := Path (@Move d ds n)

variable {n : Nat} {ds : Library d} {x y : Term (d+n)} {u : Budget n}

private theorem scanPatch (ds : Library d) (x : Term (d+n)) :
    scan (signature ds) (patch ds x) = scan (signature ds) x := by
  rw [← scanErase, patch_same, scanErase]

private theorem preserve (ok : load ds = true) (p : Move ds x y) (u : Budget n) :
    Sim Matrix.identity u (scan (signature ds) x) (scan (signature ds) y) := by
  induction p with
  | rule e =>
    obtain ⟨t,h,rfl⟩ := Option.map_eq_some_iff.mp e
    rw [← scanPatch ds, scanErase]
    exact simulate_step ok (.root h) u
  | beta => exact simulate_step ok .beta u
  | body _ ih =>
    rw [scan, scan]
    intro v _ pay
    exact Paid.bind ((ih (extend _ v)).out (.refl _) (Paid.unbind pay))
  | left _ ih => rw [scan, scan]; exact (ih u).advance (Sim.same _).out
  | right _ _ ih => rw [scan, scan]; exact (Sim.same _).advance (ih u).out

/-- Every finite runtime path preserves the supplied allowance.
Loading suffices, even if the starting term has no typed representative. -/
theorem residual (ok : load ds = true) (h : Usage.Demand (signature ds) x u)
    (p : Moves ds x y) : Usage.Demand (signature ds) y u := by
  induction p with
  | nil => exact h
  | snoc _ e ih => exact (preserve ok e u).out (.refl _) ih

/-- Funding tracks the alternatives already collected in a partial
choice. This lets the induction descend into the function of an application. -/
theorem forward (ok : admit ds = true) (p : Step (program ds) x y)
    (h : Funded u (scan (signature ds) x)) :
    erase x = erase y ∨ Move ds (erase x) (erase y) := by
  induction p with
  | root e => exact .inr (.rule (forwardRoot ok e))
  | @beta q k A t z =>
    rw [scan, scan] at h
    obtain ⟨_,_,hf,_,_⟩ := split h
    change Paid (.bind q (scan (signature ds) (n := k+1) t).out) _ at hf
    rw [instantiate (S := signature ds) (Paid.unbind hf), erase, erase]
    exact .inr .beta
  | piL | piR | lamL => left; simp only [erase]
  | lamR _ ih =>
    rw [scan] at h
    simp only [erase]
    rcases ih (funded (Paid.unbind h)) with e|r
    · exact .inl (by rw [e])
    · exact .inr (.body r)
  | appL _ ih =>
    rw [scan] at h
    obtain ⟨_,_,hf,_,_⟩ := split h
    simp only [erase]
    rcases ih hf with e|r
    · exact .inl (by rw [e])
    · exact .inr (.left r)
  | appR _ ih =>
    rw [scan] at h
    obtain ⟨_,_,_,_,k⟩ := split h
    simp only [erase]
    split
    · exact .inl rfl
    · rename_i z
      rcases ih (funded (k z).1) with e|r
      · exact .inl (by rw [e])
      · exact .inr (.right z r)

theorem simulate (ok : admit ds = true) (h : Usage.Demand (signature ds) x u)
    (p : Steps (program ds) x y) : Moves ds (erase x) (erase y) := by
  induction p with
  | nil => exact .nil
  | snoc p e ih =>
    rcases forward ok e (funded (demand_steps (loaded ok) h p)) with eq|r
    · exact eq ▸ ih
    · exact .snoc ih r

end Linea.Core.Mixed.Runtime
