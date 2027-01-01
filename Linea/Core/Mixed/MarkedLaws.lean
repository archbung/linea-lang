import Linea.Core.Mixed.MarkLayerLaws
import Linea.Core.Mixed.MarkedResult

/-! Stability, candidacy and recovery of ordinary computability at
a resolved method result. Intersections keep the syntax fixed even if
the family of predicates changes at every depth. -/
namespace Linea.Core.Mixed.Marked
variable {d k n m : Nat} {b : Bool} {ds : Library d} {M : Ordinary (program ds)}
  {I : Indices d n} {X : FamilyAt d n} {v : Option Nat} {res : Result d b k}
  {s t : Subst (d+k) (d+n)} {R x : Term (d+n)} {r : Ren (d+n) (d+m)}

theorem resultAt_inter (Y : Nat → FamilyAt d n) :
    resultAt M v (inter Y) R s res x ↔ ∀ l, resultAt M v (Y l) R s res x := by
  induction res generalizing n with
  | fixed => exact ⟨fun h _ => h, fun h => h 0⟩
  | direct => rfl
  | layer L =>
    simp only [resultAt]
    cases ev : resolve (catalog ds) (match v with | none => L.target | some u => L.source u)
    · exact ⟨fun h _ => h, fun h => h 0⟩
    · exact layerInter Y
  | request q a rest ih =>
    simp only [resultAt, FunctionAt]
    constructor
    · intro h l
      refine ⟨h.1, ?_⟩
      intro m r hr y hy
      exact (ih (fun l => FamilyAt.move (Y l) r)).mp (h.2 r hr y hy) l
    · intro h
      refine ⟨(h 0).1, ?_⟩
      intro m r hr y hy
      exact (ih (fun l => FamilyAt.move (Y l) r)).mpr fun l => (h l).2 r hr y hy

theorem resultAt_move (h : ResultForm M v I R s res) (good : Good (program ds) I X)
    (hx : resultAt M v X R s res x) (hr : LocalRen r) :
    resultAt M v (FamilyAt.move X r) (R.rename r) (fun i => (s i).rename r) res
      (x.rename r) := by
  cases res with
  | fixed a =>
    simp only [resultAt, ← Term.rename_subst]
    exact M.rename hr hx
  | direct i =>
    simp only [resultAt, ResultForm] at h hx ⊢
    have out := good.rename id r LocalRen.id hr _ h.2 x hx
    cases i <;> simp only [indexAt, Option.map_some, Term.rename_subst] at out ⊢ <;> exact out
  | layer L =>
    obtain ⟨D, e, h⟩ := h
    simp only [resultAt, e] at hx ⊢
    exact layerMove h good hx hr
  | request q a rest =>
    simp only [resultAt] at hx ⊢
    refine ⟨hr.sn hx.1, ?_⟩
    intro l u hu y hy
    simp only [extendAt, ← Term.rename_subst, Term.rename_rename] at hy ⊢
    exact hx.2 (u ∘ r) (compose (r := r) (s := u) hr hu) y hy

/-- The ordinary and marked tests coincide when the successor family
itself tests ordinary computability at the given carrier. -/
theorem resultAt_full (h : ResultForm M v I R s res) :
    resultAt M v (full M R) R s res x ↔ M.Comp x (resultType (catalog ds) v R s res) := by
  induction res generalizing n with
  | fixed => rfl
  | direct i =>
    simp only [resultAt, full, Term.rename_id, indexAt_apply, resultType]
  | layer L =>
    obtain ⟨D, e, h⟩ := h
    cases v <;> simp only [resultAt, resultType] at e ⊢ <;> rw [e] <;> exact layerFull h
  | request q a rest ih =>
    simp only [ResultForm, resultAt, resultType, full_move] at h ⊢
    rw [M.pi h.1]
    constructor
    · intro hx
      refine ⟨hx.1, ?_⟩
      intro m r hr y hy
      rw [requestType _ _ _ s R hr y]
      exact (ih (h.2.2 r hr y hy)).mp (hx.2 r hr y hy)
    · intro hx
      refine ⟨hx.1, ?_⟩
      intro m r hr y hy
      have out := hx.2 r hr y hy
      dsimp only at out
      rw [requestType _ _ _ s R hr y] at out
      exact (ih (h.2.2 r hr y hy)).mpr out

theorem resultAt_conv (h : ResultForm M v I R s res) (h' : ResultForm M v I R t res)
    (good : Good (program ds) I X) (hx : resultAt M v X R s res x)
    (e : ∀ i, Conv (program ds) (s i) (t i)) : resultAt M v X R t res x := by
  induction res generalizing n with
  | fixed a => exact M.conv hx (images_conv e a)
  | direct i =>
    cases i with
    | none => exact hx
    | atTerm j =>
      simp only [ResultForm, resultAt, indexAt] at h h' hx ⊢
      rw [← good.conv id LocalRen.id _ _ h.2 h'.2 (images_conv e j)]
      exact hx
  | layer L =>
    obtain ⟨D, ed, h⟩ := h
    obtain ⟨T, et, h'⟩ := h'
    rw [ed] at et
    cases et
    simp only [resultAt, ed] at hx ⊢
    rw [← layerConv h h' good e]
    exact hx
  | request q a rest ih =>
    simp only [ResultForm, resultAt] at h h' hx ⊢
    refine ⟨hx.1, ?_⟩
    intro m r hr y hy
    have hs := M.conv hy ((images_conv e a).rename hr.fixed).symm
    exact ih (h.2.2 r hr y hs) (h'.2.2 r hr y hy) (good.move hr)
      (hx.2 r hr y hs) (extend_conv e hr (.refl y))

/-- In a request the tested argument can reduce. Its reduct remains
computable, so the continuation test transfers along conversion. -/
theorem resultAt_cand (ok : load ds = true) (h : ResultForm M v I R s res)
    (good : Good (program ds) I X) : Candidate (program ds) (resultAt M v X R s res) := by
  induction res generalizing n with
  | fixed => exact M.cand h
  | direct i => exact good.cand id LocalRen.id _ h.2
  | layer L =>
    obtain ⟨D, e, h⟩ := h
    simp only [resultAt, e]
    exact layerCandidate ok h X
  | request q a rest ih =>
    simp only [ResultForm, resultAt] at h ⊢
    apply functionCandidate (fun _ hr => M.cand (M.move hr h.2.1))
    · exact fun r hr y hy => ih (h.2.2 r hr y hy) (good.move hr)
    · intro m r hr y z hy step
      have hz := (M.cand (M.move hr h.2.1)).down hy (.snoc .nil step)
      have fy := h.2.2 r hr y hy
      have fz := h.2.2 r hr z hz
      funext u
      apply propext
      exact ⟨fun a => resultAt_conv fy fz (good.move hr) a
        (extend_conv (fun i => Conv.refl (s i)) hr (.red step)),
        fun a => resultAt_conv fz fy (good.move hr) a
          (extend_conv (fun i => Conv.refl (s i)) hr (.symm (.red step)))⟩

end Linea.Core.Mixed.Marked
