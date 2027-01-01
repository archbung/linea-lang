import Linea.Core.Mixed.MarkFieldsBase
import Linea.Core.Mixed.MarkDispatch

/-! Keep the erased parameters of each reachable constructor in its
result head. Interpret dependent fields at the expected parameters.
Only marked successors use the separate family of predicates. -/
namespace Linea.Core.Mixed.Marked
open Dispatch (Args applyArgs head pick ctorGrades parameters)
variable {d n k : Nat} {ds : Library d}

def layer (M : Ordinary (program ds)) (X : FamilyAt d n) (b : Bool)
    (L : Layer d k) (D : Family d) (s : Subst (d+k) (d+n)) (R x : Term (d+n)) : Prop :=
  StronglyNormalizing (program ds) x ∧
  ∀ (a : D.Ctor) (ys : Args (d+n)), pick D a.key.level = some a →
    ys.map Prod.fst = ctorGrades D a →
    Steps (program ds) x (applyArgs (head a.key.level) ys) →
    ∀ row, mark b L.carrier D a = some row →
      rowAt M X row (parameters D.arity (L.actuals s R))
        ((D.head D.key).subst (parameters D.arity ys)) (L.apply D s R) (ys.drop D.arity)

/-- Ordinary data inversion and introduction at this particular layer.
Every constructor has a marked description, including empty rows. -/
structure LayerForm (M : Ordinary (program ds)) (I : Indices d n) (b : Bool)
    (L : Layer d k) (D : Family d) (s : Subst (d+k) (d+n)) (R : Term (d+n)) : Prop where
  loaded : Declared ds D
  form : M.Form (L.apply D s R)
  index : ∀ a, D.index = some a → M.Form (a.subst (parameters D.arity (L.actuals s R)))
  bound : L.carrier < D.arity
  len : L.args.length + 1 = D.arity
  sel : L.selector.isSome = D.index.isSome
  marks : ∀ a ∈ D.ctors, ∃ row, mark b L.carrier D a = some row
  rows : ∀ a ∈ D.ctors, ∀ row, mark b L.carrier D a = some row →
    RowForm M I R row (parameters D.arity (L.actuals s R))
  data : ∀ x, M.Comp x (L.apply D s R) ↔
    StronglyNormalizing (program ds) x ∧
    ∀ (a : D.Ctor) (ys : Args (d+n)), pick D a.key.level = some a →
      ys.map Prod.fst = ctorGrades D a →
      Steps (program ds) x (applyArgs (head a.key.level) ys) →
      fieldsAt M a.fields (parameters D.arity (L.actuals s R))
        ((D.head D.key).subst (parameters D.arity ys)) (L.apply D s R) (ys.drop D.arity)

variable {M : Ordinary (program ds)} {I : Indices d n} {b : Bool} {D : Family d}
  {L : Layer d k} {s : Subst (d+k) (d+n)} {R : Term (d+n)}

private theorem first {x y : Term (d+n)} (p : Steps (program ds) x y) :
    x = y ∨ ∃ z, Step (program ds) x z ∧ Steps (program ds) z y := by
  induction p with
  | nil => exact .inl rfl
  | snoc _ e ih =>
    rcases ih with rfl | ⟨z,h,q⟩
    · exact .inr ⟨_,e,.nil⟩
    · exact .inr ⟨z,h,.snoc q e⟩

/-- A safe head cannot already be a constructor. Every test after
expansion therefore starts with one of the assumed immediate steps. -/
theorem layerCandidate (ok : load ds = true) (h : LayerForm M I b L D s R)
    (X : FamilyAt d n) : Candidate (program ds) (layer M X b L D s R) := by
  refine ⟨fun hx => hx.1,?_,?_⟩
  · intro x y hx e
    exact ⟨snCandidate.down hx.1 e,fun a ys ha gs p => hx.2 a ys ha gs (e.trans p)⟩
  · intro x safe ih
    refine ⟨.intro _ (fun y e => (ih y e).1),?_⟩
    intro a ys ha gs p
    rcases first p with rfl | ⟨z,e,q⟩
    · obtain ⟨_,hd,_⟩ := safe.view [] (Dispatch.view_args _ _ _)
      rw [h.loaded.ctor ok (List.mem_of_find?_eq_some ha)] at hd
      contradiction
    · exact (ih z e).2 a ys ha gs q

end Linea.Core.Mixed.Marked
