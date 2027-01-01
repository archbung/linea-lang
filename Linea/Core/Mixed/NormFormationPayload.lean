import Linea.Core.Mixed.NormFormationReads

/-! Connect constructor fields to the inputs needed by elimination.
changeParams and changeIndex handle conversion before exposeRule. -/
namespace Linea.Core.Mixed.Marked

open Indexed Dispatch

variable {d n k : Nat} {b : Bool} {ds : Library d} {M : Atoms ds}
  {s t : Subst (d+k) (d+n)} {I : Term (d+n) → Pred (d+n)}
  {F G Y : Term (d+n)} {fs : Fields d b k} {xs : Args (d+n)}

private theorem endOfPlain (h : Plain ds I F Y s fs xs) :
    ∃ i : Index d b n, Conv (program ds) (indexed F i) Y := by
  induction fs generalizing xs with
  | result i =>
    cases xs <;> simp only [Plain] at h
    exact ⟨i.eval s, by rw [Index.eval_eq]; exact h⟩
  | field _ _ _ ih =>
    cases xs <;> simp only [Plain] at h
    exact ih h.2
  | child _ _ _ ih =>
    cases xs <;> simp only [Plain] at h
    exact ih h

private theorem changeParams (h : Plain ds (Application.interpret M) F Y s fs xs)
    (rel : Related ds s t) : Plain ds (Application.interpret M) F Y t fs xs := by
  induction fs generalizing xs with
  | result i =>
    cases xs <;> simp only [Plain] at h ⊢
    exact (rel.index i (.refl F)).symm.trans h
  | field _ a _ ih =>
    cases xs <;> simp only [Plain] at h ⊢
    exact ⟨Comp.conv h.1 (rel.sub a), ih h.2 (rel.push (.refl _))⟩
  | child _ _ _ ih =>
    cases xs <;> simp only [Plain] at h ⊢
    exact ih h (rel.push (.refl _))

private theorem changeIndex {i : Index d b n} {x : Term (d+n)}
    (h : Child i x s fs xs) (rel : Related ds s t) :
    ∃ j, Child j x t fs xs ∧ ∀ P, Conv (program ds) (indexed P i) (indexed P j) := by
  induction fs generalizing xs with
  | result => cases xs <;> contradiction
  | field _ _ _ ih =>
    cases xs <;> simp only [Child] at h ⊢
    exact ih h (rel.push (.refl _))
  | child _ j _ ih =>
    cases xs <;> simp only [Child] at h ⊢
    rcases h with ⟨rfl, rfl⟩ | h
    · refine ⟨j.eval t, .inl ⟨rfl, rfl⟩, fun P => ?_⟩
      rw [Index.eval_eq, Index.eval_eq]
      exact rel.index j (.refl P)
    · obtain ⟨u, hu, e⟩ := ih h (rel.push (.refl _))
      exact ⟨u, .inr hu, e⟩

private theorem toPlain (h : Payload ds I F Y s fs xs) :
    Plain ds I F Y s fs xs := by
  induction fs generalizing xs with
  | result => cases xs <;> exact h
  | field _ _ _ ih =>
    cases xs <;> simp only [Payload, Plain] at h ⊢
    exact ⟨h.1, ih h.2⟩
  | child _ _ _ ih =>
    cases xs <;> simp only [Payload, Plain] at h ⊢
    exact ih h.2

private theorem toPayload (h : Plain ds (Application.interpret M) F Y s fs xs)
    (e : Conv (program ds) F G)
    (kids : ∀ i x, Child i x s fs xs → Comp M x (indexed G i)) :
    Payload ds (Application.interpret M) F Y s fs xs := by
  induction fs generalizing xs with
  | result => cases xs <;> exact h
  | field _ _ _ ih =>
    cases xs <;> simp only [Payload, Plain, Child] at h kids ⊢
    exact ⟨h.1, ih h.2 kids⟩
  | child _ i _ ih =>
    cases xs <;> simp only [Payload, Plain, Child] at h kids ⊢
    have hc := kids (i.eval s) _ (.inl ⟨rfl,rfl⟩)
    rw [Index.eval_eq] at hc
    have rel : Related ds s s := fun _ => .refl _
    exact ⟨hc.conv (rel.index i e.symm), ih h fun j x k => kids j x (.inr k)⟩

variable {D : Family d}

/-- Recover the constructor parameters by injectivity at the result.
Each actual child index is separately normalizing. Compute a convertible
representative using the given parameters, leaving the child untouched. -/
theorem expose (hd : Declared ds D) (read : Reads M D) (ix : DataIndices M D) : Exposes M D := by
  intro n s fixed params i x
  rw [read s fixed params]
  constructor
  · intro hx
    induction hx with
    | intro sn plain norm kids ih =>
      refine .intro sn ?_ ?_ ih
      · intro a ys sel gs path
        have h := plain a ys sel gs path
        obtain ⟨_, e⟩ := endOfPlain h
        have fix : Fixed (CEnv D ys) := Subst.preserves_ofLocals _ _
        have rel := (familyInject D M.load (hd.family M.load) fix fixed e).1
        exact toPayload h (rel.sub (D.head D.key)) fun j y child =>
          (read s fixed params j y).mpr (kids a ys sel gs path j y child)
      · intro a ys sel gs path j y child
        have h := plain a ys sel gs path
        obtain ⟨_, e⟩ := endOfPlain h
        have fix : Fixed (CEnv D ys) := Subst.preserves_ofLocals _ _
        have rel := (familyInject D M.load (hd.family M.load) fix fixed e).1
        obtain ⟨j', child', eq⟩ := changeIndex child rel
        exact ⟨norm a ys sel gs path j y child, j',
          ix s fixed params a (List.mem_of_find?_eq_some sel) (changeParams h rel) j' y child',
          eq⟩
  · intro hx
    induction hx with
    | intro sn payload good _ ih =>
      exact .intro sn (fun a ys sel gs path => toPlain (payload a ys sel gs path))
        (fun a ys sel gs path j y child => (good a ys sel gs path j y child).1) ih

/-- Changing the selected rule changes neither the constructor tests nor
the indices in membership. -/
theorem exposeRule {r : Rule d} (hd : Declared ds r.owner) (read : Reads M r.owner)
    (ix : DataIndices M r.owner) : Exposes M r.scheme := by
  intro n s fixed params i x
  refine (expose hd read ix s fixed params i x).trans ?_
  constructor
  · intro hx
    generalize (show Index d r.owner.index.isSome n from i) = j at hx ⊢
    induction hx with
    | intro sn payload good _ ih => exact .intro sn payload good ih
  · intro hx
    induction hx with
    | intro sn payload good _ ih => exact .intro sn payload good ih

end Linea.Core.Mixed.Marked
