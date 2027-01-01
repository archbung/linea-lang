import CoreTests.Prelude

/-! A bounded pass for replaying finite conversion checks. A pass can
stop anywhere. Each child comparison is lifted through its constructor
before contracting at most one redex at the parent. -/
namespace Tests.Sorting.Sweeps
open Linea.Core Tests.Prelude
variable {n : Nat} {ds : Library width} {t a : T n}

def fire (ds : Library width) (t : T n) : T n :=
  match t with
  | .app q (.lam p _ b) x => if q = p then b.instantiate x else t
  | _ => (Mixed.step ds.program t).getD t

theorem fire_sound (t : T n) : Mixed.Conv ds.program t (fire ds t) := by
  unfold fire
  split
  · split
    · rename_i h; cases h; exact .red .beta
    · exact .refl _
  · cases e : Mixed.step ds.program t with
    | none => exact .refl _
    | some x => exact .red (.root e)

def sweep (ds : Library width) (k : Nat) {n : Nat} (t : T n) : T n :=
  match k with
  | 0 => t
  | k+1 =>
    match t with
    | .var _ | .univ _ => t
    | .lam q t x => .lam q (sweep ds k t) (sweep ds k (n := n+1) x)
    | .pi q t x => .pi q (sweep ds k t) (sweep ds k (n := n+1) x)
    | .app q t x => fire ds (.app q (sweep ds k t) (sweep ds k x))

theorem sound (t : T n) (k : Nat) : Mixed.Conv ds.program t (sweep ds k t) := by
  induction k generalizing n with
  | zero => exact .refl _
  | succ k ih =>
    cases t <;> rw [sweep]
    · exact .refl _
    · exact .refl _
    · exact .pi _ (ih _) (ih _)
    · exact .lam _ (ih _) (ih _)
    · exact .trans (.app _ (ih _) (ih _)) (fire_sound _)

def run (ds : Library width) : Nat → T n → T n
  | 0, t => t
  | k+1, t => run ds k (sweep ds 64 t)

theorem run_sound (t : T n) (k : Nat) : Mixed.Conv ds.program t (run ds k t) := by
  induction k generalizing t with
  | zero => exact .refl _
  | succ k ih => exact (sound t 64).trans (ih _)

def test (ds : Library width) (k : Nat) (x y : T n) :=
   decide (run ds k x = run ds k y)

theorem test_sound {k : Nat} (e : test ds k t a = true) : Mixed.Conv ds.program t a :=
  (run_sound t k).trans (by rw [of_decide_eq_true e]; exact (run_sound a k).symm)

end Tests.Sorting.Sweeps
