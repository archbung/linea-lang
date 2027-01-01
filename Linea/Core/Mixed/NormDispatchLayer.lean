import Linea.Core.Mixed.NormFormationReads
import Linea.Core.Mixed.MarkedData

/-! A marked layer is ordinary data with no recursive constructor fields.
Constructor grades recover the grade checks in `fieldsAt`. Conversion
then transfers the field tests to the layer's expected parameters. -/
namespace Linea.Core.Mixed.Marked
open Dispatch Indexed
variable {d n k : Nat} {ds : Library d} {M : Atoms ds} {b : Bool}
  {s : Subst (d+k) (d+n)} {xs : Args (d+n)} {fs : Fields d b k}

private theorem plainFields {F Y : Term (d+n)} (nr : fs.recursive = false)
    (eq : xs.map Prod.fst = fieldGrades fs) :
    Plain ds (Application.interpret M) F Y s fs xs ↔ fieldsAt (actual M) fs s F Y xs := by
  induction fs generalizing xs with
  | result => cases xs <;> first | contradiction | rfl
  | child => contradiction
  | field q A rest ih =>
    cases xs with
    | nil => contradiction
    | cons p xs =>
      obtain ⟨_,x⟩ := p
      obtain ⟨rfl,h⟩ := List.cons.inj eq
      rw [Plain,fieldsAt,ih nr h,eq_self,true_and]
      rfl

private theorem noChild {j : Index d b n} {x : Term (d+n)} (nr : fs.recursive = false)
    (h : Child j x s fs xs) : False := by
  induction fs generalizing xs with
  | result => cases xs <;> contradiction
  | child => contradiction
  | field q A rest ih =>
    cases xs with
    | nil => contradiction
    | cons p xs =>
      rw [Child] at h
      exact ih nr h

theorem layerRead {L : Layer d k} {D : Family d} {S : Term (d+n)}
    (hd : Declared ds D) (reads : Reads M D)
    (params : ParamComp M D.params (parameters D.arity (L.actuals s S)))
    (len : L.args.length + 1 = D.arity) (sel : L.selector.isSome = D.index.isSome)
    (marks : ∀ a ∈ D.ctors, ∃ row, mark b L.carrier D a = some row) :
    ∀ x, (actual M).Comp x (L.apply D s S) ↔
      StronglyNormalizing (program ds) x ∧
      ∀ (a : D.Ctor) (ys : Args (d+n)), pick D a.key.level = some a →
        ys.map Prod.fst = ctorGrades D a →
        Steps (program ds) x (applyArgs (head a.key.level) ys) →
        fieldsAt (actual M) a.fields (parameters D.arity (L.actuals s S))
          ((D.head D.key).subst (parameters D.arity ys)) (L.apply D s S) (ys.drop D.arity) := by
  have nr (a : D.Ctor) (p : pick D a.key.level = some a) : a.fields.recursive = false := by
    obtain ⟨_,hm⟩ := marks a (List.mem_of_find?_eq_some p)
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp hm
    exact marked_nonrecursive h
  let t := parameters D.arity (L.actuals s S)
  have index : ∃ i : Index d D.index.isSome n, L.apply D s S = indexed (HeadAt D t) i := by
    rw [HeadAt,Layer.head_actual _ _ len]
    unfold Layer.apply
    rw [← sel]
    cases L.selector with
    | none => exact ⟨.none,rfl⟩
    | some j => exact ⟨.atTerm (j.subst s),rfl⟩
  obtain ⟨i,eq⟩ := index
  intro x
  have read := reads t (Subst.preserves_ofLocals _ _) params i x
  rw [← eq] at read
  refine read.trans ⟨?_,?_⟩
  · intro h
    cases h with
    | intro sn plain _ _ =>
      refine ⟨sn,?_⟩
      intro a ys p gs path
      apply (actualFields M.load hd len a ys).mp
      rw [eq]
      exact (plainFields (nr a p) (ctorView gs).1).mp (plain a ys p gs path)
  · rintro ⟨sn,fields⟩
    refine .intro sn ?_ ?_ ?_
    · intro a ys p gs path
      rw [← eq]
      exact (plainFields (nr a p) (ctorView gs).1).mpr
        ((actualFields M.load hd len a ys).mpr (fields a ys p gs path))
    all_goals
      intro a ys p _ _ j y h
      exact (noChild (nr a p) h).elim

end Linea.Core.Mixed.Marked
