import Linea.Core.Growth
import Linea.Core.Specialize

/-! Specializing universe labels and inserting more declarations
preserve the local depth. Compare both traversals to the common map. -/
namespace RowTraversal
open Linea.Core
variable {d e k : Nat} {b : Bool}

inductive Same : Nat → Nat → Type where
  | here : Same i i

def fixed (f : ∀ {i}, Term (d+i) → Term (e+i)) : ScopeMap d e Same where
  term := fun .here a => f a
  lift := fun .here => .here

def walk (f : ∀ {i}, Term (d+i) → Term (e+i)) (xs : Fields d b k) : Fields e b k :=
  Row.map (fixed f) (fun s i => i.mapTerm ((fixed f).term s)) .here xs

theorem specialize (f : Nat → Nat) (xs : Fields d b k) :
    walk (e := d) (fun x => x.levels f) xs = Specialize.fields f xs := by
  induction xs with
  | result i => cases i <;> rfl
  | field q a xs ih => exact congrArg (Row.field q (a.levels f)) ih
  | child q i xs ih =>
    cases i <;> exact congrArg (Row.child q _) ih

theorem grow (h : d ≤ e) (xs : Fields d b k) :
    walk (e := e) (fun x => x.grow h) xs = xs.grow h := by
  induction xs with
  | result i => cases i <;> rfl
  | field q a xs ih => exact congrArg (Row.field q (a.grow h)) ih
  | child q i xs ih =>
    cases i <;> exact congrArg (Row.child q _) ih

end RowTraversal
