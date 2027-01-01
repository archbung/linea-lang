import Linea.Core.Admission

/-! Generate a maximal block in an already sized declaration table.
The caller allocates the family, constructors and first eliminator.
Only the first eliminator's key is retained from the input modes. -/
namespace Linea.Core.Family
variable {d : Nat} (D : Family d)

/-- Reserve adjacent slots after the linear key. No erased slot or name
is consumed for an ineligible block. Families allocation still checks the
whole table for distinct names and the exact order of levels. -/
def generate (manyName erasedName : Nat) : Option (Family d) :=
  let i := D.elim.level.val
  if h : i + 1 < d then
    let w : Key d := ⟨manyName, i+1, h⟩
    if D.singleton then
      if e : i + 2 < d then
        some {D with primary := .one, additional := [(w,.many),(⟨erasedName,i+2,e⟩,.zero)]}
      else none
    else some {D with primary := .one, additional := [(w,.many)]}
  else none

/-- Exact order and eligibility, independent of names, arity and index. -/
theorem generated {w z : Nat} {E : Family d} (h : D.generate w z = some E) :
    E.rules.map (fun r => (r.key.name,r.key.level.val,r.scrut)) =
      [(D.elim.name,D.elim.level.val,Grade.one),(w,D.elim.level.val+1,.many)] ++
        (if D.singleton then [(z,D.elim.level.val+2,.zero)] else []) := by
  unfold generate at h
  dsimp only at h
  split at h <;> try contradiction
  split at h
  · rename_i s
    split at h <;> try contradiction
    cases h
    rw [ite_eq_left s]
    rfl
  · rename_i s
    cases h
    rw [ite_eq_right s]
    rfl

end Linea.Core.Family
