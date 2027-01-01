import Linea.Core.Mixed.NormCover

/-! Compare tests on the same payload. Ordinary graph agreement
is needed in both directions for function domains. A separate premise
compares successors at the smaller observation depth. -/
namespace Linea.Core.Mixed.Marked
open Dispatch (Args parameters arg applyArgs)
variable {d k n m : Nat} {ds : Library d} {b c : Bool}
  {M N : Ordinary (program ds)} {R S : Rel d}
  {I J : Indices d n} {X Y : FamilyAt d n} {s t : Subst (d+k) (d+n)}
  {A B F G : Term (d+n)}

def CoverAgreement (ds : Library d) (R S : Rel d) : Prop :=
  ∀ {m} {a b : Term (d+m)} {U V}, R a U → S b V → Conv (program ds) a b → U = V

def SuccessorAgreement (ds : Library d) (I J : Indices d n) (X Y : FamilyAt d n) : Prop :=
  ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → ∀ i j,
    I r i → J r j → IndexConv ds i j → X r i = Y r j

theorem SuccessorAgreement.move {r : Ren (d+n) (d+m)} (h : SuccessorAgreement ds I J X Y)
    (hr : LocalRen r) : SuccessorAgreement ds (Indices.move I r) (Indices.move J r)
      (FamilyAt.move X r) (FamilyAt.move Y r) :=
  fun s hs => h (s ∘ r) (compose (r := r) (s := s) hr hs)

private theorem indexConv (e : Related ds s t) (i : Index d b k) :
    IndexConv ds (indexAt i s) (indexAt i t) := by
  cases i with
  | none => trivial
  | atTerm i => exact e.sub i

private theorem ordinary (h : DomainCover M R A) (g : DomainCover N S B)
    (agree : CoverAgreement ds R S) (e : Conv (program ds) A B) :
    (fun x => M.Comp x A) = (fun x => N.Comp x B) := by
  have ha := h id LocalRen.id
  have hb := g id LocalRen.id
  simp only [Term.rename_id] at ha hb
  exact agree ha hb e

private theorem functions {q : Grade} {U V : Codomain d n}
    (h : DomainCover M R A) (g : DomainCover N S B)
    (agree : CoverAgreement ds R S) (e : Conv (program ds) A B)
    (cont : ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → ∀ y,
      M.Comp y (A.rename r) → N.Comp y (B.rename r) → U r y = V r y) :
    FunctionAt (program ds) q (fun r y => M.Comp y (A.rename r)) U =
    FunctionAt (program ds) q (fun r y => N.Comp y (B.rename r)) V := by
  funext x
  apply propext
  constructor
  · intro hx
    refine ⟨hx.1,?_⟩
    intro l r hr y hy
    have dom := agree (h r hr) (g r hr) (e.rename hr.fixed)
    have hm : M.Comp y (A.rename r) := Eq.mp (congrFun dom y).symm hy
    exact Eq.mp (congrFun (cont r hr y hm hy) _) (hx.2 r hr y hm)
  · intro hx
    refine ⟨hx.1,?_⟩
    intro l r hr y hy
    have dom := agree (h r hr) (g r hr) (e.rename hr.fixed)
    have hn : N.Comp y (B.rename r) := Eq.mp (congrFun dom y) hy
    exact Eq.mp (congrFun (cont r hr y hy hn) _).symm (hx.2 r hr y hn)

private theorem replies {p : Reply d b k} (h : ReplyCover M R I p s) (g : ReplyCover N S J p t)
    (agree : CoverAgreement ds R S) (next : SuccessorAgreement ds I J X Y)
    (e : Related ds s t) : replyAt M X p s = replyAt N Y p t := by
  induction p generalizing n with
  | direct i => exact next id LocalRen.id _ _ h g (indexConv e i)
  | bind q a more ih =>
    simp only [ReplyCover, replyAt] at h g ⊢
    apply functions h.1 g.1 agree (e.sub a)
    intro m r hr y hm hn
    exact ih (h.2 r hr y hm) (g.2 r hr y hn) (next.move hr) (extend_conv e hr (.refl y))

private theorem rows {row : ResponseRow d c b k} {xs : Args (d+n)}
    (h : RowCover M R I row s) (g : RowCover N S J row t)
    (agree : CoverAgreement ds R S) (next : SuccessorAgreement ds I J X Y)
    (e : Related ds s t) (f : Conv (program ds) A B) :
    rowAt M X row s F A xs ↔ rowAt N Y row t F B xs := by
  induction row generalizing xs with
  | result i =>
    cases xs with
    | cons => exact Iff.rfl
    | nil =>
      have u := e.index i (.refl F)
      exact ⟨fun v => u.symm.trans (v.trans f), fun v => u.trans (v.trans f.symm)⟩
  | field q a rest ih =>
    cases xs with
    | nil => exact Iff.rfl
    | cons y ys =>
      obtain ⟨u,x⟩ := y
      simp only [RowCover, rowAt] at h g ⊢
      have dom := congrFun (ordinary h.1 g.1 agree (e.sub a)) x
      have left := h.2 id LocalRen.id x
      have right := g.2 id LocalRen.id x
      simp only [extendAt, Term.rename_id] at left right
      apply and_congr_right
      intro _
      constructor
      · rintro ⟨hm,tail⟩
        have hn := Eq.mp dom hm
        exact ⟨hn,(ih (left hm) (right hn) (e.push (.refl x))).mp tail⟩
      · rintro ⟨hn,tail⟩
        have hm := Eq.mp dom.symm hn
        exact ⟨hm,(ih (left hm) (right hn) (e.push (.refl x))).mpr tail⟩
  | child q p rest ih =>
    cases xs with
    | nil => exact Iff.rfl
    | cons y ys =>
      obtain ⟨u,x⟩ := y
      simp only [RowCover, rowAt] at h g ⊢
      have left := h.2 id LocalRen.id x
      have right := g.2 id LocalRen.id x
      simp only [extendAt, Term.rename_id] at left right
      rw [replies h.1 g.1 agree next e, ih left right (e.push (.refl x))]

/-- Both the ordinary arguments and the carrier may change by conversion.
Track them together in the application and in the field substitution. -/
private theorem layerArguments (L : Layer d k) (D : Family d)
    (e : Related ds s t) (f : Conv (program ds) F G) :
    Related ds (parameters D.arity (L.actuals s F)) (parameters D.arity (L.actuals t G)) ∧
    Conv (program ds) (L.apply D s F) (L.apply D t G) := by
  have rel : ArgsRel (Conv (program ds)) (L.actuals s F) (L.actuals t G) := by
    have append (us : List (Term (d+k))) (xs ys : Args (d+n))
        (h : ArgsRel (Conv (program ds)) xs ys) :
        ArgsRel (Conv (program ds))
          (us.map (fun u => (Grade.zero,u.subst s)) ++ xs)
          (us.map (fun u => (Grade.zero,u.subst t)) ++ ys) := by
      induction us with
      | nil => exact h
      | cons u us ih => exact .cons (e.sub u) ih
    simp only [Layer.actuals, ← List.map_take, ← List.map_drop, List.append_assoc,
      List.singleton_append]
    apply append
    refine .cons f ?_
    simpa only [List.append_nil] using append (L.args.drop L.carrier) [] [] .nil
  constructor
  · have atArg {xs ys : Args (d+n)} (h : ArgsRel (Conv (program ds)) xs ys) (i : Nat) :
        Conv (program ds) (arg xs i) (arg ys i) := by
      induction h generalizing i with
      | nil => exact .refl _
      | cons p _ ih => cases i; exact p; exact ih _
    intro i
    cases i using Slot.cases (d := d) (n := D.arity) with
    | l j =>
      simp only [parameters, Subst.ofLocals_loc]
      exact atArg rel _
    | g j =>
      simp only [parameters, Subst.ofLocals, Slot.split_decl]
      exact .refl _
  · have apps {xs ys : Args (d+n)} {x y : Term (d+n)}
        (h : ArgsRel (Conv (program ds)) xs ys) (p : Conv (program ds) x y) :
        Conv (program ds) (applyArgs x xs) (applyArgs y ys) := by
      induction h generalizing x y with
      | nil => exact p
      | cons r _ ih => exact ih (.app _ p r)
    unfold Layer.apply
    cases L.selector with
    | none => exact apps rel (.refl _)
    | some i => exact .app _ (apps rel (.refl _)) (e.sub i)

theorem resultAgreement {res : Result d b k} (h : ResultCover M R I F s res)
    (g : ResultCover N S J G t res) (agree : CoverAgreement ds R S)
    (next : SuccessorAgreement ds I J X Y) (e : Related ds s t) (f : Conv (program ds) F G) :
    resultAt M none X F s res = resultAt N none Y G t res := by
  induction res generalizing n with
  | fixed a => exact ordinary h g agree (e.sub a)
  | direct i => exact next id LocalRen.id _ _ h g (indexConv e i)
  | layer L =>
    simp only [resultAt]
    cases hd : resolve (catalog ds) L.target with
    | none => rfl
    | some D =>
      obtain ⟨p,u⟩ := layerArguments L D e f
      funext x
      apply propext
      constructor
      · intro hx
        refine ⟨hx.1,?_⟩
        intro a ys ha gs path row hm
        have mem := List.mem_of_find?_eq_some ha
        exact (rows (h D hd a mem row hm) (g D hd a mem row hm) agree next p u).mp
          (hx.2 a ys ha gs path row hm)
      · intro hx
        refine ⟨hx.1,?_⟩
        intro a ys ha gs path row hm
        have mem := List.mem_of_find?_eq_some ha
        exact (rows (h D hd a mem row hm) (g D hd a mem row hm) agree next p u).mpr
          (hx.2 a ys ha gs path row hm)
  | request q a rest ih =>
    simp only [ResultCover, resultAt] at h g ⊢
    apply functions h.1 g.1 agree (e.sub a)
    intro m r hr y hm hn
    exact ih (h.2 r hr y hm) (g.2 r hr y hn) (next.move hr)
      (extend_conv e hr (.refl y)) (f.rename hr.fixed)

end Linea.Core.Mixed.Marked
