import Linea.Core.Family
import Linea.Core.Row

/-! Compare the direct row with every raw field spine, even before loading.
The inverse laws test the representation. `ctor_direct` and `method_direct` also
compare the terms generated independently on each side. -/
namespace RowReference
open Linea.Core

/-- The original raw grammar, kept only for comparing representations. -/
inductive Original (d : Nat) (indexed : Bool) : Nat → Type where
  | result : Index d indexed k → Original d indexed k
  | field : Grade → Term (d+k) → Original d indexed (k+1) → Original d indexed k
  | child : Grade → Index d indexed k → Original d indexed (k+1) → Original d indexed k

variable {d k n : Nat} {b : Bool}

def toRow {k} : Original d b k → DataRow d b k
  | .result i => .result i
  | .field q a xs => .field q a (toRow xs)
  | .child q i xs => .child q i (toRow xs)

def ofRow {k} : DataRow d b k → Original d b k
  | .result i => .result i
  | .field q a xs => .field q a (ofRow xs)
  | .child q i xs => .child q i (ofRow xs)

theorem ofRow_toRow (fs : Original d b k) : ofRow (toRow fs) = fs := by
  induction fs <;> simp only [toRow, ofRow, *]

theorem toRow_ofRow (xs : DataRow d b k) : toRow (ofRow xs) = xs := by
  induction xs <;> simp only [ofRow, toRow, *]

theorem decode_iff (xs : ResponseRow d b b k) (fs : Original d b k) :
    xs.toData.map ofRow = some fs ↔ xs = (toRow fs).toResponse := by
  rw [Option.map_eq_some_iff, ← ResponseRow.toData_iff]
  constructor
  · rintro ⟨ys, h, rfl⟩
    rwa [toRow_ofRow]
  · exact fun h => ⟨_, h, ofRow_toRow fs⟩

def recursive {k} : DataRow d b k → Bool
  | .result _ => false
  | .field _ _ xs => recursive xs
  | .child .. => true

theorem recursive_direct (fs : Fields d b k) : recursive fs = fs.recursive := by
  induction fs <;> simp only [recursive, Fields.recursive, *]

def ctor {k} (f : Term (d+k)) : DataRow d b k → Term (d+k)
  | .result i => i.applyTo f Term.var
  | .field q a xs => .pi q a (ctor f.weaken xs)
  | .child q i xs => .pi q (i.applyTo f Term.var) (ctor f.weaken xs)

theorem ctor_direct (fs : Fields d b k) (f : Term (d+k)) :
    ctor f fs = fs.ctor f := by
  induction fs <;> simp only [ctor, Fields.ctor, *]

/-- A child extends the constructor application and substitution once.
The method also binds an answer, even for an erased child. Weakening
the suffix skips that binder when interpreting later field types. -/
def method {k n} (g : Grade) (f p c : Term (d+n)) (σ : Subst (d+k) (d+n)) :
    DataRow d b k → Term (d+n)
  | .result i => .app .zero (i.applyTo p σ) c
  | .field q a xs =>
    .pi (g.times q) (a.subst σ)
      (method (k := k+1) (n := n+1) g f.weaken p.weaken (.app q c.weaken (.var 0))
        (Subst.lift σ) xs)
  | .child q i xs =>
    let suffix := method (k := k+1) (n := n+1) g f.weaken p.weaken
      (.app q c.weaken (.var 0)) (Subst.lift σ) xs
    .pi (if g = .many then g.times q else .zero) (i.applyTo f σ)
      (.pi (g.times q) (.app .zero (i.applyTo p σ).weaken (.var 0)) suffix.weaken)

theorem method_direct (D : Family d) (fs : Fields d b k)
    (f p c : Term (d+n)) (σ : Subst (d+k) (d+n)) :
    method D.scrut f p c σ fs = D.method f p c σ fs := by
  induction fs generalizing n <;>
    simp only [method, Family.method, Family.childGrade, Family.fieldGrade, *]

end RowReference
