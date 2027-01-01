import Linea.Core.Mixed.MarkFieldsBase
import Linea.Core.Mixed.MarkReply

/-! Recover ordinary membership and transport each visible field under
renaming, conversion of its prefix, and compatible reduction. -/
namespace Linea.Core.Mixed.Marked
open Dispatch (Args applyArgs)
variable {d k n m j : Nat} {b c : Bool} {ds : Program d} {M : Ordinary ds}
  {I : Indices d n} {X : FamilyAt d n} {row : ResponseRow d c b k}
  {fs : Fields d c k} {s t : Subst (d+k) (d+n)} {ok : Fin (d+k) → Bool}
  {S T A B A' B' g ctor : Term (d+n)} {r : Ren (d+n) (d+m)} {xs ys : Args (d+n)}

theorem cons_conv (e : ∀ i, Conv ds (s i) (t i)) {x y} (h : Conv ds x y) :
    ∀ i, Conv ds (Slot.cons x s i) (Slot.cons y t i) := by
  intro i
  cases i using Fin.cases
  · exact h
  · exact e _

private theorem result_end {i : Index d c k} (h : Conv ds (i.applyTo A s) B) :
    ∃ z : Index d c n, Conv ds (z.applyTo A Term.var) B := by
  refine ⟨i.subst s, ?_⟩
  cases i <;> simp only [Index.subst, Index.mapTerm, Index.applyTo, Term.subst_var] <;> exact h

theorem fieldsAt_end (h : fieldsAt M fs s A B xs) :
    ∃ i : Index d c n, Conv ds (i.applyTo A Term.var) B := by
  induction fs generalizing xs with
  | result i => cases xs <;> simp only [fieldsAt] at h <;> first | contradiction | exact result_end h
  | child => cases xs <;> simp only [fieldsAt] at h
  | field q a rest ih =>
    cases xs <;> simp only [fieldsAt] at h
    exact ih h.2.2

theorem rowAt_end (h : rowAt M X row s A B xs) :
    ∃ i : Index d c n, Conv ds (i.applyTo A Term.var) B := by
  induction row generalizing xs with
  | result i => cases xs <;> simp only [rowAt] at h <;> first | contradiction | exact result_end h
  | field _ _ _ ih | child _ _ _ ih =>
    cases xs <;> simp only [rowAt] at h
    exact ih h.2.2

private theorem result_conv {i : Index d c k} (h : Conv ds (i.applyTo A s) B)
    (e : ∀ j, Conv ds (s j) (t j)) : Conv ds (i.applyTo A t) B := by
  cases i with
  | none => exact h
  | atTerm j => exact (Conv.app .zero (.refl A) (images_conv e j)).symm.trans h

theorem fieldsAt_conv (hx : fieldsAt M fs s A B xs) (e : ∀ i, Conv ds (s i) (t i)) :
    fieldsAt M fs t A B xs := by
  induction fs generalizing xs with
  | result i =>
    cases xs <;> simp only [fieldsAt] at hx ⊢
    exact result_conv hx e
  | child => cases xs <;> simp only [fieldsAt] at hx
  | field q a rest ih =>
    cases xs <;> simp only [fieldsAt] at hx ⊢
    exact ⟨hx.1, M.conv hx.2.1 (images_conv e a), ih hx.2.2 (cons_conv e (.refl _))⟩

theorem rowAt_transport (h : rowAt M X row s A B xs) (e : Conv ds A A') (f : Conv ds B B') :
    rowAt M X row s A' B' xs := by
  induction row generalizing xs with
  | result i =>
    cases xs <;> simp only [rowAt] at h ⊢
    cases i with
    | none => exact e.symm.trans (h.trans f)
    | atTerm j => exact (Conv.app .zero e.symm (.refl _)).trans (h.trans f)
  | field _ _ _ ih | child _ _ _ ih =>
    cases xs <;> simp only [rowAt] at h ⊢
    exact ⟨h.1,h.2.1,ih h.2.2⟩

theorem rowAt_inter (Y : Nat → FamilyAt d n) :
    rowAt M (inter Y) row s A B xs ↔ ∀ l, rowAt M (Y l) row s A B xs := by
  induction row generalizing xs with
  | result i => cases xs <;> simp only [rowAt] <;> exact ⟨fun h _ => h,fun h => h 0⟩
  | field _ _ _ ih =>
    cases xs <;> simp only [rowAt]
    · exact ⟨fun h _ => h,fun h => h 0⟩
    rw [ih]
    exact ⟨fun h l => ⟨h.1,h.2.1,h.2.2 l⟩,
      fun h => ⟨(h 0).1,(h 0).2.1,fun l => (h l).2.2⟩⟩
  | child _ _ _ ih =>
    cases xs <;> simp only [rowAt]
    · exact ⟨fun h _ => h,fun h => h 0⟩
    rw [ih,replyAt_inter]
    exact ⟨fun h l => ⟨h.1,h.2.1 l,h.2.2 l⟩,
      fun h => ⟨(h 0).1,fun l => (h l).2.1,fun l => (h l).2.2⟩⟩

theorem RowForm.field {rest : ResponseRow d c b (k+1)} {q a x}
    (h : RowForm M I S (.field q a rest) s) (hx : M.Comp x (a.subst s)) :
    RowForm M I S rest (Slot.cons x s) := by
  rw [RowForm] at h
  have u := h.2 id LocalRen.id x (by rw [Term.rename_id]; exact hx)
  simp only [extendAt, Term.rename_id] at u
  exact u

theorem RowForm.child {rest : ResponseRow d c b (k+1)} {q p}
    (h : RowForm M I S (.child q p rest) s) (x) :
    RowForm M I S rest (Slot.cons x s) := by
  rw [RowForm] at h
  have u := h.2 id LocalRen.id x
  simp only [extendAt, Term.rename_id] at u
  exact u

theorem rowAt_conv (h : RowForm M I S row s) (h' : RowForm M I T row t)
    (good : Good ds I X) (hx : rowAt M X row s A B xs) (e : ∀ i, Conv ds (s i) (t i)) :
    rowAt M X row t A B xs := by
  induction row generalizing xs with
  | result i =>
    cases xs <;> simp only [rowAt] at hx ⊢
    exact result_conv hx e
  | field q a rest ih =>
    cases xs <;> simp only [rowAt] at hx ⊢
    have hy := M.conv hx.2.1 (images_conv e a)
    exact ⟨hx.1, hy, ih (h.field hx.2.1) (h'.field hy) hx.2.2 (cons_conv e (.refl _))⟩
  | child q p rest ih =>
    cases xs <;> simp only [rowAt] at hx ⊢
    have tail := ih (h.child _) (h'.child _) hx.2.2 (cons_conv e (.refl _))
    rw [RowForm] at h h'
    exact ⟨hx.1, replyAt_conv h.1 h'.1 good hx.2.1 e, tail⟩

private theorem rename_cons (x : Term (d+n)) (s : Subst (d+k) (d+n))
    (r : Ren (d+n) (d+m)) :
    (fun i => (Slot.cons x s i).rename r) = Slot.cons (x.rename r) (fun i => (s i).rename r) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem rowAt_move (h : RowForm M I S row s) (good : Good ds I X)
    (hx : rowAt M X row s A B xs) (p : LocalRen r) :
    rowAt M (FamilyAt.move X r) row (fun i => (s i).rename r) (A.rename r) (B.rename r)
      (renameArgs r xs) := by
  induction row generalizing xs with
  | result i =>
    cases xs <;> simp only [rowAt, renameArgs, List.map_nil] at hx ⊢
    have u := hx.rename p.fixed
    cases i <;> simp only [Index.applyTo, Term.rename, Term.rename_subst] at u ⊢ <;> exact u
  | field q a rest ih =>
    cases xs <;> simp only [rowAt, renameArgs, List.map_cons] at hx ⊢
    have tail := ih (h.field hx.2.1) hx.2.2
    rw [← rename_cons]
    exact ⟨hx.1, by rw [← Term.rename_subst]; exact M.rename p hx.2.1, tail⟩
  | child q a rest ih =>
    cases xs <;> simp only [rowAt, renameArgs, List.map_cons] at hx ⊢
    have tail := ih (h.child _) hx.2.2
    rw [← rename_cons]
    rw [RowForm] at h
    exact ⟨hx.1, replyAt_move h.1 good hx.2.1 p, tail⟩

private theorem slot_cons (slot : ∀ i : Fin (d+k), i.val = j → s i = S)
    (x : Term (d+n)) : ∀ i : Fin (d+(k+1)), i.val = j+1 → Slot.cons x s i = S := by
  intro i hi
  cases i using Fin.cases
  · contradiction
  · exact slot _ (Nat.succ.inj hi)

theorem rowAt_full (hm : markFields b j ok fs = some row)
    (slot : ∀ i : Fin (d+k), i.val = j → s i = S) (h : RowForm M I S row s) :
    rowAt M (full M S) row s A B xs ↔ fieldsAt M fs s A B xs := by
  induction fs generalizing j xs with
  | child => contradiction
  | result i =>
    rw [markFields] at hm
    split at hm <;> cases hm
    cases xs <;> rfl
  | field q a rest ih =>
    rw [markFields] at hm
    split at hm
    · obtain ⟨tail,good,rfl⟩ := Option.map_eq_some_iff.mp hm
      cases xs with
      | nil => rfl
      | cons v vs =>
        simp only [rowAt, fieldsAt]
        exact ⟨fun x => ⟨x.1,x.2.1,(ih good (slot_cons slot _) (h.field x.2.1)).mp x.2.2⟩,
          fun x => ⟨x.1,x.2.1,(ih good (slot_cons slot _) (h.field x.2.1)).mpr x.2.2⟩⟩
    · obtain ⟨reply,pos,u⟩ := Option.bind_eq_some_iff.mp hm
      obtain ⟨tail,good,v⟩ := Option.bind_eq_some_iff.mp u
      cases v
      cases xs with
      | nil => rfl
      | cons v vs =>
        have suffix := ih (xs := vs) good (slot_cons slot v.2) (h.child _)
        rw [RowForm] at h
        rw [rowAt, fieldsAt, suffix, replyAt_full h.1,
          position_subst pos (s := s) (fun _ _ => rfl) slot]

theorem rowAt_down (h : RowForm M I S row s) (good : Good ds I X)
    (hx : rowAt M X row s A B xs) (path : ArgsRel (Steps ds) xs ys) :
    rowAt M X row s A B ys := by
  induction row generalizing xs ys with
  | result i =>
    cases path with
    | nil => exact hx
    | cons => contradiction
  | field q a rest ih =>
    cases path with
    | nil => contradiction
    | cons v vs =>
      rw [rowAt] at hx ⊢
      have old := h.field hx.2.1
      have hy := (M.cand (show M.Form (a.subst s) by rw [RowForm] at h; exact h.1)).down hx.2.1 v
      exact ⟨hx.1,hy,rowAt_conv old (h.field hy) good (ih old hx.2.2 vs)
        (cons_conv (fun i => Conv.refl (s i)) v.conv)⟩
  | child q p rest ih =>
    cases path with
    | nil => contradiction
    | cons v vs =>
      rw [rowAt] at hx ⊢
      have tail := rowAt_conv (h.child _) (h.child _) good (ih (h.child _) hx.2.2 vs)
        (cons_conv (fun i => Conv.refl (s i)) v.conv)
      rw [RowForm] at h
      exact ⟨hx.1,(replyAt_cand h.1 good).down hx.2.1 v,tail⟩

end Linea.Core.Mixed.Marked
