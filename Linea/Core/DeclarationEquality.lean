import Linea.Core.Family

/-! Structural equality for comparing complete declaration tables in
image validation and tests. Each recursive position uses the equality
decision at its own local depth. -/
namespace Linea.Core

deriving instance DecidableEq for Key, Parameters, Index

private def rowEq {d k : Nat} {b : Bool} {pos : Nat → Type}
    [∀ i, DecidableEq (pos i)] (xs ys : Row d b pos k) : Decidable (xs = ys) :=
  match xs, ys with
  | .result i, .result j => by simp only [Row.result.injEq]; infer_instance
  | .field q a xs, .field r c ys =>
    let _ : Decidable (xs = ys) := rowEq xs ys
    by simp only [Row.field.injEq]; infer_instance
  | .child q i xs, .child r j ys =>
    let _ : Decidable (xs = ys) := rowEq xs ys
    by simp only [Row.child.injEq]; infer_instance
  | .field .., .child .. | .child .., .field ..
  | .result .., .field .. | .result .., .child ..
  | .field .., .result .. | .child .., .result .. => isFalse (by intro h; cases h)

instance {d k : Nat} {b : Bool} {pos : Nat → Type} [∀ i, DecidableEq (pos i)] :
    DecidableEq (Row d b pos k) := rowEq

deriving instance DecidableEq for Constructor, ElimMode, Family

end Linea.Core
