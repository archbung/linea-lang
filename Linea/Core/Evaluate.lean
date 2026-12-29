import Linea.Core.Checker
import Linea.Core.Preservation

/-! Bounded source evaluation. A check may run conversion before we
have permission to normalize the proposed program as a result. -/
namespace Linea.Core.Checker

variable {d n : Nat} {ds : Library d} {l : Locals d n}
  {t a : Term (d+n)} {u : Budget n}

/-- Keep the original request, including its possibly nonminimal budget. -/
structure Evaluation (ds : Library d) (l : Locals d n) (t a : Term (d+n)) (u : Budget n) where
  value : Term (d+n)
  path : Steps ds t value
  normal : Normal ds value
  checked : Judgment ds l value a u

/-- Only a successful full judgment admits execution. A missing answer
means the normalizer ran out of probes. -/
def evaluate (fuel : Nat) (ok : Judgment ds l t a u) : Option (Evaluation ds l t a u) :=
  (search ds t fuel).map fun r =>
    ⟨r.val, r.property.1, r.property.2, ok.1,
      ok.2.preserve (Library.loaded ok.1) r.property.1⟩

/-- Decode exactly the grade-one successor spine ending at zero.
The caller identifies the two constructor slots. -/
def readNat (z s : Fin d) : Term d → Option Nat
  | .var i => if i = z then some 0 else none
  | .app .one (.var i) x => if i = s then Nat.succ <$> readNat z s x else none
  | _ => none

def numeral (z s : Fin d) : Nat → Term d
  | 0 => .var z
  | k+1 => .app .one (.var s) (numeral z s k)

theorem readNumeral (z s : Fin d) (k : Nat) :
    readNat z s (numeral z s k) = some k := by
  induction k with
  | zero => simp [numeral, readNat]
  | succ k ih => simp [numeral, readNat, ih]

theorem readNat_sound {z s : Fin d} {x : Term d} {k : Nat}
    (h : readNat z s x = some k) : x = numeral z s k := by
  fun_induction readNat z s x generalizing k with
  | case1 => cases h; rfl
  | case3 _ _ _ _ ih =>
    obtain ⟨j,e,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [ih e]
    rfl
  | _ => contradiction

/-- A reported number identifies the actual normal form. This needs
neither a totality assumption nor a claim that every answer decodes. -/
theorem Evaluation.number {z s : Fin d} {k : Nat} {l : Locals d 0}
    {t a : Term d} {u : Budget 0} (r : Evaluation ds l t a u)
    (h : readNat z s r.value = some k) :
    Steps (n := 0) ds t (numeral z s k) ∧ Normal ds (n := 0) (numeral z s k) ∧
    Judgment ds l (numeral z s k) a u := by
  rw [← readNat_sound h]
  exact ⟨r.path,r.normal,r.checked⟩

end Linea.Core.Checker
