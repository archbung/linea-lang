import Linea.Core.Mixed.MarkFields
import Linea.Core.Mixed.MarkReductionBeta

/-! Each generated method normalizes under all its binders. At the
actual source spine it rebuilds the target constructor, preserving
ordinary fields and testing each mapped reply at the same index. -/
namespace Linea.Core.Mixed.Marked
open Dispatch (Args applyArgs)
variable {d k n m j : Nat} {b c : Bool} {ds : Program d} {M : Ordinary ds}
  {I : Indices d n} {X : FamilyAt d n} {row : ResponseRow d c b k}
  {fs : Fields d c k} {s t : Subst (d+k) (d+n)} {ok : Fin (d+k) → Bool}
  {S T A B A' B' g ctor : Term (d+n)} {r : Ren (d+n) (d+m)} {xs ys : Args (d+n)}

theorem HeadSN.move (h : HeadSN ds ctor) (hr : LocalRen r) :
    HeadSN ds (ctor.rename r) := by
  intro l u hu ys hy
  rw [Term.rename_rename]
  exact h (u ∘ r) (compose (r := r) (s := u) hr hu) ys hy

theorem HeadSN.app (h : HeadSN ds ctor) (q : Grade) {x : Term (d+n)}
    (hx : StronglyNormalizing ds x) : HeadSN ds (.app q ctor x) := by
  intro m r hr ys hy
  apply h r hr ((q,x.rename r)::ys)
  intro a ha
  cases ha with
  | head => exact hr.sn hx
  | tail _ p => exact hy _ p

private theorem ReplyForm.formed {p : Reply d b k} (h : ReplyForm M I S p s) :
    M.Form (replyType p s S) := by
  rw [ReplyForm.eq_def] at h
  exact h.1

theorem rowAction_sn (h : RowForm M I S row s) (good : Good ds I X)
    (cb : Callback M I S g X) (sn : HeadSN ds ctor) :
    StronglyNormalizing ds (rowAction row s S g ctor) := by
  induction row generalizing n with
  | result i =>
    have u := sn id LocalRen.id [] (by simp)
    rw [Term.rename_id] at u
    exact u
  | field q a rest ih =>
    rw [RowForm] at h
    have fresh := (M.cand (M.move LocalRen.weaken h.1)).loc 0
    exact snLam q (M.sn h.1) (ih (h.2 _ LocalRen.weaken _ fresh) (good.move LocalRen.weaken)
      (cb.move LocalRen.weaken) (HeadSN.app (sn.move LocalRen.weaken) q (snCandidate.loc 0)))
  | child q p rest ih =>
    rw [RowForm] at h
    have hp := h.1.move LocalRen.weaken
    have fresh := (replyAt_full hp).mpr ((M.cand hp.formed).loc 0)
    have mapped := replyAction_act hp (good.move LocalRen.weaken) (cb.move LocalRen.weaken) fresh
    have sx := (replyAt_cand hp (good.move LocalRen.weaken)).sn mapped
    exact snLam q (M.sn h.1.formed) (ih (h.2 _ LocalRen.weaken (.var 0)) (good.move LocalRen.weaken)
      (cb.move LocalRen.weaken) (HeadSN.app (sn.move LocalRen.weaken) q sx))

private theorem rowAt_sn (h : RowForm M I S row s) (hx : rowAt M (full M S) row s A B xs) :
    ∀ z ∈ xs, StronglyNormalizing ds z.2 := by
  induction row generalizing xs with
  | result i => cases xs <;> simp only [rowAt] at hx <;> simp
  | field q a rest ih =>
    cases xs <;> simp only [rowAt] at hx
    have tail := ih (h.field hx.2.1) hx.2.2
    rw [RowForm] at h
    intro z hz
    cases hz with
    | head => exact (M.cand h.1).sn hx.2.1
    | tail _ p => exact tail _ p
  | child q p rest ih =>
    cases xs <;> simp only [rowAt] at hx
    have tail := ih (h.child _) hx.2.2
    rw [RowForm] at h
    intro z hz
    cases hz with
    | head => exact (M.cand h.1.formed).sn ((replyAt_full h.1).mp hx.2.1)
    | tail _ p => exact tail _ p

private theorem agree_cons {keep : Bool} {x y : Term (d+n)}
    (agree : ∀ i, ok i = true → s i = t i) (e : keep = true → x = y) :
    ∀ i, Slot.cons keep ok i = true → Slot.cons x s i = Slot.cons y t i := by
  intro i hi
  cases i using Fin.cases
  · exact e hi
  · exact agree _ hi

/-- The same computable reply extends each substitution. Neither the
reply domains nor the final index can inspect a marked image. -/
private theorem position_agree {n k j} {ok : Fin (d+k) → Bool}
    {s t : Subst (d+k) (d+n)} {X : FamilyAt d n} {a : Term (d+k)} {p : Reply d b k}
    (pos : position b j ok a = some p) (agree : ∀ i, ok i = true → s i = t i) :
    replyAt M X p s = replyAt M X p t := by
  cases a with
  | pi q a body =>
    rw [position] at pos
    split at pos <;> try contradiction
    rename_i fixed
    obtain ⟨tail,good,rfl⟩ := Option.map_eq_some_iff.mp pos
    rw [replyAt, replyAt, scoped_subst fixed agree]
    apply congrArg (fun C : Codomain d n =>
      FunctionAt ds q (fun r y => M.Comp y ((a.subst t).rename r)) C)
    funext m r y
    apply position_agree (n := m) good
    exact agree_cons (fun i hi => congrArg (Term.rename r) (agree i hi)) (fun _ => rfl)
  | var i =>
    cases b <;> rw [position] at pos <;> try contradiction
    split at pos <;> cases pos
    rfl
  | app q f z =>
    rw [position.eq_def] at pos
    split at pos <;> try contradiction
    cases b <;> try contradiction
    dsimp only at pos
    split at pos <;> try contradiction
    rename_i eq
    rw [Bool.and_eq_true] at eq
    cases pos
    simp only [replyAt, indexAt, scoped_subst eq.2 agree]
  | _ => rw [position] at pos <;> intros <;> contradiction
termination_by sizeOf a

private theorem sn_body {q} {a : Term (d+n)} {body : Term (d+(n+1))}
    (sn : StronglyNormalizing ds (.lam q a body)) : StronglyNormalizing ds body := by
  generalize e : Term.lam q a body = u at sn
  induction sn generalizing body with
  | intro u _ ih =>
    subst u
    exact .intro _ (fun y p => ih _ (.lamR p) rfl)

private theorem openRow (x : Term (d+n)) (tail : ResponseRow d c b (k+1))
    (z : Term (d+(n+1))) (q : Grade) :
    (rowAction (n := n+1) tail (Subst.lift s) S.weaken g.weaken
      (.app q ctor.weaken z)).instantiate x =
      rowAction tail (Slot.cons x s) S g (.app q ctor (z.instantiate x)) := by
  have lift : (fun i => (Subst.lift s i).instantiate x) = Slot.cons x s := by
    funext i
    cases i using Fin.cases
    · rfl
    · exact Term.instantiate_weaken _ _
  rw [← lift]
  unfold Term.instantiate
  rw [rowAction_subst (n := n+1) (m := n), Term.subst]
  have weak (u : Term (d+n)) := Term.instantiate_weaken u x
  unfold Term.instantiate at weak
  congr 1
  · exact weak S
  · exact weak g
  · exact congrArg (fun t => Term.app q t (z.instantiate x)) (weak ctor)

private theorem openReply (x : Term (d+n)) (p : Reply d b k) :
    (replyAction (n := n+1) p (fun i => (s i).weaken) g.weaken (.var 0)).instantiate x =
      replyAction p s g x := by
  unfold Term.instantiate
  rw [replyAction_subst (n := n+1) (m := n)]
  congr 1
  · funext i
    exact Term.instantiate_weaken _ _
  · exact Term.instantiate_weaken _ _

private theorem result_agree {i : Index d c k} (hi : fixedIndex ok i = true)
    (agree : ∀ j, ok j = true → s j = t j)
    (hx : Conv ds (i.applyTo A s) B)
    (sel : ∀ i : Index d c n, Conv ds (i.applyTo A Term.var) B →
      Conv ds (i.applyTo A' Term.var) B') : Conv ds (i.applyTo A' t) B' := by
  have u := sel (i.subst s)
  cases i with
  | none => exact u hx
  | atTerm a =>
    simp only [Index.applyTo, Index.subst, Index.mapTerm, Term.subst_var] at u
    rw [Index.applyTo, ← scoped_subst (a := a) hi agree]
    exact u hx

private theorem sn_cons {x : Term (d+n)} {q : Grade} (h : StronglyNormalizing ds x)
    (hs : ∀ z ∈ xs, StronglyNormalizing ds z.2) :
    ∀ z ∈ (q,x)::xs, StronglyNormalizing ds z.2 := by
  intro z hz
  cases hz with
  | head => exact h
  | tail _ p => exact hs _ p

/-- The final candidate handles β expansion with all remaining fields.
The constructor test receives the images in order and their grades. -/
theorem rowAction_act {P : Pred (d+n)} (hm : markFields b j ok fs = some row)
    (agree : ∀ i, ok i = true → s i = t i)
    (h : RowForm M I S row s) (good : Good ds I X) (cb : Callback M I S g X)
    (sn : HeadSN ds ctor) (hx : rowAt M (full M S) row s A B xs)
    (sel : ∀ i : Index d c n, Conv ds (i.applyTo A Term.var) B →
      Conv ds (i.applyTo A' Term.var) B')
    (out : Candidate ds P)
    (intro : ∀ ys : Args (d+n), rowAt M X row t A' B' ys →
      ys.map Prod.fst = row.labels.map Prod.snd →
      (∀ a ∈ ys, StronglyNormalizing ds a.2) → P (applyArgs ctor ys)) :
    P (applyArgs (rowAction row s S g ctor) xs) := by
  induction fs generalizing j xs ctor with
  | child => contradiction
  | result i =>
    rw [markFields] at hm
    split at hm <;> try contradiction
    rename_i fixed
    cases hm
    cases xs with
    | cons => contradiction
    | nil => exact intro [] (result_agree fixed agree hx sel) rfl (by simp)
  | field q a rest ih =>
    have arm := rowAction_sn h good cb sn
    rw [markFields] at hm
    split at hm
    · rename_i fixed
      obtain ⟨tail,valid,rfl⟩ := Option.map_eq_some_iff.mp hm
      cases xs with
      | nil => contradiction
      | cons v vs =>
        obtain ⟨u,x⟩ := v
        rw [rowAt] at hx
        obtain ⟨rfl,hx,hs⟩ := hx
        have seq := h.field hx
        rw [RowForm] at h
        rw [rowAction] at arm ⊢
        have sx := (M.cand h.1).sn hx
        apply out.betaArgs (M.sn h.1) (sn_body arm) sx (rowAt_sn seq hs)
        rw [openRow]
        apply ih valid (agree_cons (keep := true) (x := x) (y := x) agree (fun _ => rfl))
          seq (HeadSN.app sn _ sx) hs
        intro ys hy grades sy
        exact intro ((q,x)::ys) ⟨rfl,by rw [← scoped_subst fixed agree]; exact hx,hy⟩
          (by simp only [Row.labels, List.map_cons, grades]) (sn_cons sx sy)
    · obtain ⟨reply,pos,w⟩ := Option.bind_eq_some_iff.mp hm
      obtain ⟨tail,valid,v⟩ := Option.bind_eq_some_iff.mp w
      cases v
      cases xs with
      | nil => contradiction
      | cons u vs =>
        obtain ⟨u,x⟩ := u
        rw [rowAt] at hx
        obtain ⟨rfl,hx,hs⟩ := hx
        have seq := h.child x
        rw [RowForm] at h
        rw [rowAction] at arm ⊢
        have sx := (M.cand h.1.formed).sn ((replyAt_full h.1).mp hx)
        have mapped := replyAction_act h.1 good cb hx
        have sm := (replyAt_cand h.1 good).sn mapped
        apply out.betaArgs (M.sn h.1.formed) (sn_body arm) sx (rowAt_sn seq hs)
        rw [openRow, openReply]
        apply ih valid (agree_cons (keep := false) (x := x) (y := replyAction reply s g x)
          agree (by simp)) seq (HeadSN.app sn _ sm) hs
        intro ys hy grades sy
        rw [position_agree pos agree] at mapped
        exact intro ((q,replyAction reply s g x)::ys) ⟨rfl,mapped,hy⟩
          (by simp only [Row.labels, List.map_cons, grades]) (sn_cons sm sy)

end Linea.Core.Mixed.Marked
