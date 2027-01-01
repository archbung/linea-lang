import Linea.Core.Mixed.MarkReplyBase

/-! Transport along ordinary substitutions, candidate closure and
recovery at full successor membership. -/
namespace Linea.Core.Mixed.Marked
variable {d k n m : Nat} {b : Bool} {ds : Program d} {M : Ordinary ds}
  {I : Indices d n} {X : FamilyAt d n} {p : Reply d b k}
  {s t : Subst (d+k) (d+n)} {S T x g : Term (d+n)} {r : Ren (d+n) (d+m)}

theorem extend_conv (e : ∀ i, Conv ds (s i) (t i)) (hr : LocalRen r)
    {y z} (f : Conv ds y z) :
    ∀ i, Conv ds (extendAt s r y i) (extendAt t r z i) := by
  intro i
  cases i using Fin.cases
  · exact f
  · exact (e _).rename hr.fixed

theorem images_conv {k n} {s t : Subst (d+k) (d+n)}
    (e : ∀ i, Conv ds (s i) (t i)) (a : Term (d+k)) :
    Conv ds (a.subst s) (a.subst t) := by
  cases a with
  | var => exact e _
  | univ => exact .refl _
  | app q f x => exact .app q (images_conv e f) (images_conv e x)
  | pi q a b =>
    exact .pi q (images_conv e a)
      (images_conv (k := k+1) (n := n+1) (extend_conv e LocalRen.weaken (.refl (.var 0))) b)
  | lam q a b =>
    exact .lam q (images_conv e a)
      (images_conv (k := k+1) (n := n+1) (extend_conv e LocalRen.weaken (.refl (.var 0))) b)
termination_by sizeOf a

theorem replyAt_inter (Y : Nat → FamilyAt d n) :
    replyAt M (inter Y) p s x ↔ ∀ l, replyAt M (Y l) p s x := by
  induction p generalizing n with
  | direct => rfl
  | bind q a more ih =>
    simp only [replyAt, FunctionAt]
    constructor
    · intro h l
      refine ⟨h.1, ?_⟩
      intro m r hr y hy
      exact (ih (fun l => FamilyAt.move (Y l) r)).mp (h.2 r hr y hy) l
    · intro h
      refine ⟨(h 0).1, ?_⟩
      intro m r hr y hy
      exact (ih (fun l => FamilyAt.move (Y l) r)).mpr fun l => (h l).2 r hr y hy

theorem ReplyForm.index {i : Index d b k} (h : ReplyForm M I S (.direct i) s) :
    I id (indexAt i s) := by
  rw [ReplyForm] at h
  have u := h.2 id LocalRen.id
  cases i <;> simp only [indexAt, Option.map, Term.rename_id] at u ⊢ <;> exact u

theorem ReplyForm.move (h : ReplyForm M I S p s) (hr : LocalRen r) :
    ReplyForm M (Indices.move I r) (S.rename r) p (fun i => (s i).rename r) := by
  rw [ReplyForm.eq_def] at h ⊢
  constructor
  · have u := M.move hr h.1
    simp only [Term.rename_eq_subst, replyType_subst] at u ⊢
    exact u
  · cases p with
    | direct i =>
      intro l u hu
      have out := h.2 (u ∘ r) (compose (r := r) (s := u) hr hu)
      cases i <;> simp only [indexAt, Option.map, ← Term.rename_subst, Term.rename_rename] at out ⊢ <;>
        exact out
    | bind q a more =>
      refine ⟨by rw [← Term.rename_subst]; exact M.move hr h.2.1, ?_⟩
      intro l u hu y hy
      simp only [extendAt, ← Term.rename_subst, Term.rename_rename] at hy ⊢
      exact h.2.2 (u ∘ r) (compose (r := r) (s := u) hr hu) y hy

theorem replyAt_conv (h : ReplyForm M I S p s) (h' : ReplyForm M I T p t)
    (good : Good ds I X) (hx : replyAt M X p s x) (e : ∀ i, Conv ds (s i) (t i)) :
    replyAt M X p t x := by
  induction p generalizing n with
  | direct i =>
    cases i with
    | none => exact hx
    | atTerm j =>
      simp only [replyAt, indexAt] at hx ⊢
      rw [← good.conv id LocalRen.id _ _ h.index h'.index (images_conv e j)]
      exact hx
  | bind q a more ih =>
    simp only [ReplyForm, replyAt] at h h' hx ⊢
    refine ⟨hx.1, ?_⟩
    intro m r hr y hy
    have hs := M.conv hy ((images_conv e a).rename hr.fixed).symm
    exact ih (h.2.2 r hr y hs) (h'.2.2 r hr y hy) (good.move hr)
      (hx.2 r hr y hs) (extend_conv e hr (.refl y))

theorem replyAt_cand (h : ReplyForm M I S p s) (good : Good ds I X) :
    Candidate ds (replyAt M X p s) := by
  induction p generalizing n with
  | direct i =>
    exact good.cand id LocalRen.id _ h.index
  | bind q a more ih =>
    simp only [ReplyForm, replyAt] at h ⊢
    apply functionCandidate (fun _ hr => M.cand (M.move hr h.2.1))
    · exact fun r hr y hy => ih (h.2.2 r hr y hy) (good.move hr)
    · intro m r hr y z hy step
      have hz := (M.cand (M.move hr h.2.1)).down hy (.snoc .nil step)
      have fy := h.2.2 r hr y hy
      have fz := h.2.2 r hr z hz
      funext u
      apply propext
      exact ⟨fun a => replyAt_conv fy fz (good.move hr) a
        (extend_conv (fun i => Conv.refl (s i)) hr (.red step)),
        fun a => replyAt_conv fz fy (good.move hr) a
          (extend_conv (fun i => Conv.refl (s i)) hr (.symm (.red step)))⟩

theorem replyAt_move (h : ReplyForm M I S p s) (good : Good ds I X)
    (hx : replyAt M X p s x) (hr : LocalRen r) :
    replyAt M (FamilyAt.move X r) p (fun i => (s i).rename r) (x.rename r) := by
  cases p with
  | direct i =>
    simp only [replyAt] at hx ⊢
    have out := good.rename id r LocalRen.id hr _ h.index x hx
    cases i <;> simp only [indexAt, Option.map_some, Term.rename_subst] at out ⊢ <;> exact out
  | bind q a more =>
    simp only [replyAt] at hx ⊢
    refine ⟨hr.sn hx.1, ?_⟩
    intro l u hu y hy
    simp only [extendAt, ← Term.rename_subst, Term.rename_rename] at hy ⊢
    exact hx.2 (u ∘ r) (compose (r := r) (s := u) hr hu) y hy

/-- Open a renamed body using one substitution, with the same reply
in the first slot and the application of the stored continuation. -/
def openAt (r : Ren (d+n) (d+m)) (y : Term (d+m)) : Subst (d+(n+1)) (d+m) :=
  Slot.cons y (fun i => .var (r i))

theorem openAt_eq (u : Term (d+(n+1))) (y : Term (d+m)) :
    (u.rename (Ren.lift r)).instantiate y = u.subst (openAt r y) := by
  rw [Term.instantiate, Term.subst_rename]
  apply congrArg (fun σ => u.subst σ)
  funext i
  cases i using Fin.cases <;> rfl

theorem openAt_weaken (u : Term (d+n)) (y : Term (d+m)) :
    u.weaken.subst (openAt r y) = u.rename r := by
  rw [Term.weaken, Term.subst_rename, Term.rename_eq_subst]
  rfl

theorem openAt_extend (s : Subst (d+k) (d+n)) (y : Term (d+m)) :
    (fun i => (Subst.lift s i).subst (openAt r y)) = extendAt s r y := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact openAt_weaken (s i) y

theorem replyAt_full (h : ReplyForm M I S p s) :
    replyAt M (full M S) p s x ↔ M.Comp x (replyType p s S) := by
  induction p generalizing n with
  | direct i =>
    simp only [replyAt, full, Term.rename_id, indexAt_apply, replyType]
  | bind q a more ih =>
    simp only [ReplyForm, replyType, replyAt] at h ⊢
    rw [M.pi h.1]
    simp only [FunctionAt, openAt_eq, replyType_subst, openAt_weaken, full_move]
    constructor
    · intro hx
      refine ⟨hx.1, ?_⟩
      intro m r hr y hy
      have u := (ih (h.2.2 r hr y hy)).mp (hx.2 r hr y hy)
      rw [← openAt_extend] at u
      exact u
    · intro hx
      refine ⟨hx.1, ?_⟩
      intro m r hr y hy
      apply (ih (h.2.2 r hr y hy)).mpr
      rw [← openAt_extend]
      exact hx.2 r hr y hy

theorem replyAction_act (h : ReplyForm M I S p s) (good : Good ds I X)
    (cb : Callback M I S g X) (hx : replyAt M (full M S) p s x) :
    replyAt M X p s (replyAction p s g x) := by
  induction p generalizing n with
  | direct i =>
    simp only [replyAt, replyAction] at hx ⊢
    have act := cb id LocalRen.id _ h.index x hx
    rw [Term.rename_id, indexAt_apply] at act
    exact act
  | bind q a more ih =>
    simp only [ReplyForm, replyAt, replyAction] at h hx ⊢
    have body {m} (r : Ren (d+n) (d+m)) (hr : LocalRen r) (y)
        (hy : M.Comp y ((a.subst s).rename r)) :
        replyAt M (FamilyAt.move X r) more (extendAt s r y)
          (replyAction more (extendAt s r y) (g.rename r) (.app q (x.rename r) y)) := by
      have u := hx.2 r hr y hy
      simp only [full_move] at u
      exact ih (h.2.2 r hr y hy) (good.move hr) (cb.move hr) u
    have fresh := (M.cand (M.move LocalRen.weaken h.2.1)).loc 0
    have sn := (replyAt_cand (h.2.2 _ LocalRen.weaken _ fresh) (good.move LocalRen.weaken)).sn
      (body _ LocalRen.weaken _ fresh)
    change StronglyNormalizing ds (replyAction (n := n+1) more (Subst.lift s) g.weaken
      (.app q x.weaken (.var 0))) at sn
    refine ⟨snLam _ (M.sn h.2.1) sn, ?_⟩
    intro m r hr y hy
    apply (replyAt_cand (h.2.2 r hr y hy) (good.move hr)).beta
      (hr.sn (M.sn h.2.1)) (hr.lift.sn sn) ((M.cand (M.move hr h.2.1)).sn hy)
    rw [openAt_eq, replyAction_subst, openAt_weaken, Term.subst, openAt_weaken]
    have u := body r hr y hy
    have eq := congrArg (fun t => replyAction more t (g.rename r) (.app q (x.rename r) y))
      (openAt_extend (r := r) s y)
    rw [← eq] at u
    exact u

end Linea.Core.Mixed.Marked
