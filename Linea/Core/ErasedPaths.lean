import Linea.Core.ErasedDispatch
import Linea.Core.Evaluate

/-! Compatible runtime reduction only enters bodies and live operands.
A source step takes zero or one runtime steps. In the other direction
preserve payment without asserting a typed source representative. -/
namespace Linea.Core.Runtime
open Usage Budget
variable {d : Nat}

inductive Move (ds : Library d) : {n : Nat} → Term (d+n) → Term (d+n) → Prop where
  | rule : root ds x = some y → Move ds x y
  | beta : Move ds (.app q (.lam q dummy body) x) (body.instantiate x)
  | body {n : Nat} {b e : Term (d+(n+1))} {q : Grade} :
      Move ds b e → Move ds (.lam q dummy b) (.lam q dummy e)
  | left : Move ds x y → Move ds (.app q x b) (.app q y b)
  | right : q ≠ .zero → Move ds x y → Move ds (.app q a x) (.app q a y)

abbrev Moves (ds : Library d) {n} := Path (@Move d ds n)

variable {n : Nat} {ds : Library d} {a x y : Term (d+n)} {u : Budget n}

private theorem scanPatch (ds : Library d) (x : Term (d+n)) :
    scan ds.signature (patch ds x) = scan ds.signature x := by
  rw [← scanErase,patch_same,scanErase]

private theorem preserve (ok : ds.load = true) (p : Move ds x y) (u : Budget n) :
    Sim Matrix.identity u (scan ds.signature x) (scan ds.signature y) := by
  induction p with
  | rule e =>
    obtain ⟨t,h,rfl⟩ := Option.map_eq_some_iff.mp e
    rw [← scanPatch ds,scanErase]
    exact compatible (fun k => Usage.iota ok k) (.root h) u
  | beta => exact compatible (fun k => Usage.iota ok k) .beta u
  | body _ ih =>
    rw [scan,scan]
    intro v _ pay
    exact Paid.bind ((ih (extend _ v)).out (.refl _) (Paid.unbind pay))
  | left _ ih => rw [scan,scan]; exact (ih u).advance (Sim.same _).out
  | right _ _ ih => rw [scan,scan]; exact (Sim.same _).advance (ih u).out

/-- Arbitrary finite erased paths retain the supplied allowance, even
when the source cannot take the same steps. -/
theorem residual (ok : ds.load = true) (h : Demand ds.signature x u)
    (p : Moves ds x y) : Demand ds.signature y u := by
  induction p with
  | nil => exact h
  | snoc _ e ih => exact (preserve ok e u).out (.refl _) ih

theorem forward (ok : ds.admit = true) (p : Step ds x y)
    (h : Funded u (scan ds.signature x)) :
    erase x = erase y ∨ Move ds (erase x) (erase y) := by
  induction p with
  | root e => exact .inr (.rule (forwardRoot ok e))
  | @beta q k A t z =>
    rw [scan,scan] at h
    obtain ⟨_,_,hf,_,_⟩ := split h
    change Paid (.bind q (scan ds.signature (n := k+1) t).out) _ at hf
    rw [instantiate (S := ds.signature) (Paid.unbind hf),erase,erase]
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

theorem simulate (ok : ds.admit = true) (h : Demand ds.signature x u)
    (p : Steps ds x y) : Moves ds (erase x) (erase y) := by
  induction p with
  | nil => exact .nil
  | snoc p e ih =>
    rcases forward ok e (funded (h.steps (Library.loaded ok) p)) with eq|r
    · exact eq ▸ ih
    · exact .snoc ih r

/-- Successful checked normalization supplies a specific reachable,
paid target. No assumption of termination of other target paths. -/
theorem result {l : Locals d n} (h : Checker.Judgment ds l x a u)
    (r : Checker.Evaluation ds l x a u) :
    Moves ds (erase x) (erase r.value) ∧
    ∀ t, Moves ds (erase x) t → Demand ds.signature t u :=
  ⟨simulate h.1 h.2.2.2 r.path,
   fun _ p => residual (Library.loaded h.1) ((demand _).mpr h.2.2.2) p⟩
end Linea.Core.Runtime
