import Linea.Core.Mixed.MarkLayerBase
import Linea.Core.Mixed.MarkFields

/-! Ordinary data inversion usually checks fields at the parameters of
the reached constructor. Marked fields use the expected parameters so
the carrier is literally the chosen syntax. Rigid head inversion and
ordinary conversion justify this change in both directions. -/
namespace Linea.Core.Mixed.Marked
open Dispatch (Args applyArgs head uniform many parameters pick ctorGrades)
variable {d n k : Nat} {ds : Library d} {M : Ordinary (program ds)}
  {D : Family d} {L : Layer d k} {s : Subst (d+k) (d+n)} {R : Term (d+n)}

private theorem argsAt (D : Family d) (ys : Args (d+n))
    (i : Index d D.index.isSome n) :
    ∃ xs : Args (d+n), i.applyTo ((D.head D.key).subst (parameters D.arity ys)) Term.var =
      applyArgs (head D.key.level)
        (uniform .zero (D.params.values (parameters D.arity ys)) ++ xs) := by
  have fixed : Fixed (parameters D.arity ys) := Subst.preserves_ofLocals _ _
  rw [D.head_sub D.key fixed, many]
  generalize D.index.isSome = c at i
  cases i with
  | none => exact ⟨[], by rw [List.append_nil]; rfl⟩
  | atTerm j => exact ⟨[(.zero,j.subst Term.var)], by rw [Dispatch.append]; rfl⟩

private theorem recoverParameters (ok : load ds = true) (decl : Declared ds D)
    (len : L.args.length + 1 = D.arity) {ys : Args (d+n)}
    (i : Index d D.index.isSome n)
    (e : Conv (program ds) (i.applyTo ((D.head D.key).subst (parameters D.arity ys)) Term.var)
      (L.apply D s R)) :
    Related ds (parameters D.arity ys) (parameters D.arity (L.actuals s R)) := by
  obtain ⟨xs, hi⟩ := argsAt D ys i
  have p : ∃ zs : Args (d+n), L.apply D s R = applyArgs (head D.key.level)
      (uniform .zero (D.params.values (parameters D.arity (L.actuals s R))) ++ zs) := by
    rw [Layer.actual_values D.params len]
    unfold Layer.apply
    cases L.selector with
    | none => exact ⟨[], by rw [List.append_nil]; rfl⟩
    | some j => exact ⟨[(.zero,j.subst s)], by rw [Dispatch.append]; rfl⟩
  obtain ⟨zs, hz⟩ := p
  rw [hi,hz] at e
  have miss := decl.family ok
  exact (Parameters.inject D.params (Subst.preserves_ofLocals _ _) (Subst.preserves_ofLocals _ _)
    (Conv.apps_inj (disjoint ok) miss miss e).2).1

theorem actualFields (ok : load ds = true) (decl : Declared ds D)
    (len : L.args.length + 1 = D.arity) (a : D.Ctor) (ys : Args (d+n)) :
    fieldsAt M a.fields (parameters D.arity ys)
      ((D.head D.key).subst (parameters D.arity ys)) (L.apply D s R) (ys.drop D.arity) ↔
    fieldsAt M a.fields (parameters D.arity (L.actuals s R))
      ((D.head D.key).subst (parameters D.arity ys)) (L.apply D s R) (ys.drop D.arity) := by
  constructor
  · intro h
    obtain ⟨i, e⟩ := fieldsAt_end h
    exact fieldsAt_conv h (recoverParameters ok decl len i e)
  · intro h
    obtain ⟨i, e⟩ := fieldsAt_end h
    exact fieldsAt_conv h fun j => (recoverParameters ok decl len i e j).symm

/-- Supply the ordinary data law in terms of the actual parameters.
No formation assumption on an arbitrary convertible parameter is needed. -/
theorem LayerForm.ofActual {b : Bool} {I : Indices d n} (ok : load ds = true)
    (decl : Declared ds D)
    (form : M.Form (L.apply D s R))
    (index : ∀ a, D.index = some a → M.Form (a.subst (parameters D.arity (L.actuals s R))))
    (bound : L.carrier < D.arity) (len : L.args.length + 1 = D.arity)
    (sel : L.selector.isSome = D.index.isSome)
    (marks : ∀ a ∈ D.ctors, (mark b L.carrier D a).isSome = true)
    (rows : ∀ a ∈ D.ctors, ∀ row, mark b L.carrier D a = some row →
      RowForm M I R row (parameters D.arity (L.actuals s R)))
    (data : ∀ x, M.Comp x (L.apply D s R) ↔
      StronglyNormalizing (program ds) x ∧
      ∀ (a : D.Ctor) (ys : Args (d+n)), pick D a.key.level = some a →
        ys.map Prod.fst = ctorGrades D a →
        Steps (program ds) x (applyArgs (head a.key.level) ys) →
        fieldsAt M a.fields (parameters D.arity ys)
          ((D.head D.key).subst (parameters D.arity ys)) (L.apply D s R) (ys.drop D.arity)) :
    LayerForm M I b L D s R := by
  refine ⟨decl, form, index, bound, len, sel,
    fun a ha => Option.isSome_iff_exists.mp (marks a ha), rows, ?_⟩
  intro x
  rw [data]
  exact ⟨fun h => ⟨h.1, fun a ys ha g p =>
    (actualFields ok decl len a ys).mp (h.2 a ys ha g p)⟩,
    fun h => ⟨h.1, fun a ys ha g p =>
      (actualFields ok decl len a ys).mpr (h.2 a ys ha g p)⟩⟩

end Linea.Core.Mixed.Marked
