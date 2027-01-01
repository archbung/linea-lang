import CoreTests.Sorting.Computation

/-! Specialize a checked word of keys to open payloads. The erased
payload type is the oldest local. Each later slot has an independent
allowance in the target context, in reverse source order. -/
namespace Tests.Sorting
open Linea.Core Budget Checker

variable {n m d : Nat}

def live : (n : Nat) → Budget (n+1)
  | 0 => empty
  | n+1 => extend .one (live n)

def total : {n : Nat} → (Fin n → Budget m) → Budget m
  | 0, _ => empty
  | _+1, u => add (total (fun j => u j.succ)) (u 0)

private def combine (a : Matrix n m) (b : Matrix m d) : Matrix n d where
  act u := b.act (a.act u)
  nil := by rw [a.nil,b.nil]
  sum _ _ := by rw [a.sum,b.sum]
  mul _ _ := by rw [a.mul,b.mul]
  mono h := b.mono (a.mono h)

private def rows : {n : Nat} → (Fin n → Budget m) → Matrix (n+1) m
  | 0, _ => ⟨fun _ => empty, rfl, fun _ _ => rfl, fun q _ => by
      funext i; cases q <;> rfl, fun _ => fits_self⟩
  | _+1, u => combine (rows (fun j => u j.succ)).lift (Matrix.openWith (u 0))

private theorem sumRows (u : Fin n → Budget m) : (rows u).act (live n) = total u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change add ((rows (fun j => u j.succ)).act (live n)) (scale .one (u 0)) = _
    rw [ih,scale_one]
    rfl

private theorem cell (u : Fin n → Budget m) (i : Fin n) :
    (rows u).act (single i.castSucc) = u i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, single_zero]
      change add ((rows (fun j => u j.succ)).act empty) (scale .one (u 0)) = _
      rw [Matrix.nil,empty_add,scale_one]
    | succ j =>
      rw [Fin.castSucc_succ,single_succ]
      change add ((rows (fun j => u j.succ)).act (single j.castSucc)) empty = _
      rw [add_empty,ih]

private theorem live_last : live n (Fin.last n) = .zero := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

variable {ds : Library d} {l : Locals d (n+1)} {r : Locals d m}
  {s : Subst (d+(n+1)) (d+m)} {u : Fin n → Budget m}

/-- Each checked program and its three proofs share the substitution.
Only program bodies need the individual payload allowances. -/
theorem specialize {t a : Term (d+(n+1))} {out : Term (d+m)}
    (checked : Judgment ds l t a (live n))
    (valid : r.Valid ds.signature (Mixed.Conv ds.program)) (fixed : Fixed s)
    (typed : Mixed.Images ds (l.context ds.signature) (r.context ds.signature) s)
    (paid : ∀ i, Usage.Demand ds.signature (s (Slot.loc i.castSucc)) (u i))
    (path : Mixed.Steps ds.program (t.subst s) out) : Judgment ds r out (a.subst s) (total u) := by
  have pay : Usage.Rows ds.signature s (rows u) (live n) := by
    intro i h
    cases i using Fin.lastCases with
    | last => exact False.elim (h live_last)
    | cast j => rw [cell]; exact paid j
  have h := Mixed.Checked.preserve (Library.loaded checked.1)
    (Mixed.Checked.subst checked.2 valid fixed typed pay) path
  rw [sumRows] at h
  exact ⟨checked.1,h⟩

theorem specializeProof {p a : Term (d+(n+1))}
    (checked : Judgment ds l p a empty)
    (valid : r.Valid ds.signature (Mixed.Conv ds.program)) (fixed : Fixed s)
    (typed : Mixed.Images ds (l.context ds.signature) (r.context ds.signature) s) :
    Judgment ds r (p.subst s) (a.subst s) empty := by
  have pay : Usage.Rows ds.signature s (rows (fun _ => empty)) empty :=
    fun _ h => False.elim (h rfl)
  have h := Mixed.Checked.subst checked.2 valid fixed typed pay
  rw [Matrix.nil] at h
  exact ⟨checked.1,h⟩

open Tests.Prelude

/-- Specialize the open call, then take any finite path. Both the
residual and a common reduct with the ordered output retain exactly
the substituted type and sum of allowances. -/
theorem paths {lib : Library width} {l : Locals width (n+1)} {r : Locals width m}
    {t a : T (n+1)} {s : Subst (width+(n+1)) (width+m)} {out : T m}
    (c : Code) (ok : c.laws lib = true) (h : c.inert lib = true)
    (i : Fin (width+(n+1))) (p : Nat → Fin (width+(n+1))) (xs : Rows)
    (matchesCall : Mixed.Conv lib.program t (c.run (.var i) (c.num xs.length)
      (c.encode (.var i) (fun j => .var (p j)) xs)))
    (checked : Judgment lib l t a (live n))
    (valid : r.Valid lib.signature (Mixed.Conv lib.program)) (fixed : Fixed s)
    (typed : Mixed.Images lib (l.context lib.signature) (r.context lib.signature) s)
    (paid : ∀ j, Usage.Demand lib.signature (s (Slot.loc j.castSucc)) (u j))
    (path : Mixed.Steps lib.program (t.subst s) out) :
    let dst := (c.encode (.var i) (fun j => .var (p j)) (ordered xs)).subst s
    Mixed.Steps lib.program (t.subst s) dst ∧ Judgment lib r out (a.subst s) (total u) ∧
      ∃ w, Mixed.Steps lib.program out w ∧ Mixed.Steps lib.program dst w ∧
        Judgment lib r w (a.subst s) (total u) := by
  have load := Library.loaded checked.1
  have go := c.reduces ok load h i p xs matchesCall fixed
  obtain ⟨w, left, right⟩ := Mixed.join_loaded load (path.conv.symm.trans go.conv)
  exact ⟨go, specialize checked valid fixed typed paid path, w, left, right,
    specialize checked valid fixed typed paid (path.trans left)⟩

end Tests.Sorting
