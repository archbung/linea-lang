import Linea.Core.Mixed.NormDispatch

/-! Interpret the selected compiled arm. The generated prefix has exactly
the grades needed for `run_dataArm`, including the optional erased index. -/
namespace Linea.Core.Mixed.Marked.Indexed
open Dispatch
variable {d n : Nat} {ds : Library d} {r : Rule d}
  {P w : Term (d+n)} {ps ms : List (Term (d+n))}
  {I : Term (d+n) → Pred (d+n)}

theorem actionPi (ok : load ds = true) (mem : Declared ds r.owner)
    (M : Interpretation ds I) (methods : Methods r.scheme ps P ms I) :
    Action ds r.scheme ps P ms I := by
  intro a ys j f k h sel payload answers
  obtain ⟨i,e⟩ := payloadEnd payload
  have fix : Fixed (CEnv r.scheme ys) := Subst.preserves_ofLocals _ _
  have rel := (familyInject r.owner ok (mem.family ok) fix (env_fixed ps) e).1
  obtain ⟨gs,eq⟩ := ctorView h
  obtain ⟨i',e',value⟩ := supplyPi M r.scheme gs payload rel (rel.sub (r.scheme.head r.scheme.key))
    (rel.sub (r.scheme.head a.key)) answers (methods a f k sel)
  have indexEq := (familyInject r.owner ok (mem.family ok) fix (env_fixed ps) e').2 P
  rw [eq,result,← M.conv (Conv.app .zero indexEq (.refl _))]
  exact value

/-- Any generated rule, with an optional erased index. -/
theorem eliminate (hd : lookup (program ds) r.key.level = some (dataCode r))
    (hp : ps.length = r.scheme.arity) (hm : ms.length = r.scheme.ctors.length)
    (sp : ∀ p ∈ ps, StronglyNormalizing (program ds) p) (sm : ∀ m ∈ ms, StronglyNormalizing (program ds) m)
    (sP : StronglyNormalizing (program ds) P)
    (coh : ∀ {A B}, Conv (program ds) A B → I A = I B)
    {Gd : Index d r.scheme.index.isSome n → Prop}
    (norm : ∀ i, Gd i → IndexSN ds i)
    (motive : ∀ i x, Gd i →
      Members ds r.scheme I (FamilyAt r.scheme ps) Gd i x → Candidate (program ds) (I (result P i x)))
    (act : Action ds r.scheme ps P ms I)
    {j : Index d r.scheme.index.isSome n}
    (sj : Gd j) (hw : Members ds r.scheme I (FamilyAt r.scheme ps) Gd j w) :
    I (result P j w) (.app r.scrut (indexed (block r.scheme ps P ms) j) w) := by
  induction hw with
  | @intro j w sn payload indices kids ih =>
    have goal := motive j w sj (.intro sn payload indices kids)
    rw [argsEq]
    refine saturated (r := dataCode r) hd (argsLen hp hm j) (argsSn sp sm sP (norm _ sj)) sn goal ?_
    intro arm ys hit h path
    rw [select_dataCode] at hit
    obtain ⟨a,k,rfl⟩ := Option.map_eq_some_iff.mp hit
    change pick r.owner a.key.level = some a at k
    change ys.map Prod.fst = ctorGrades r.owner a at h
    rw [run_dataArm r a _ _ (argsGrades hp hm j) h]
    obtain ⟨f,sel,eq⟩ := contractEq (P := P) hp hm a j ys k
    rw [eq]
    have H := act a ys j f k h sel (payload a ys k h path)
      (fun i x child => ih a ys k h path i x child (indices a ys k h path i x child))
    rw [result,coh (Conv.app .zero (.refl _) path.conv)]
    exact H

theorem eliminatePi (ok : load ds = true) (mem : Declared ds r.owner)
    (hd : lookup (program ds) r.key.level = some (dataCode r))
    (hp : ps.length = r.scheme.arity) (hm : ms.length = r.scheme.ctors.length)
    (sp : ∀ p ∈ ps, StronglyNormalizing (program ds) p) (sm : ∀ m ∈ ms, StronglyNormalizing (program ds) m)
    (sP : StronglyNormalizing (program ds) P) (M : Interpretation ds I)
    {Gd : Index d r.scheme.index.isSome n → Prop}
    (norm : ∀ i, Gd i → IndexSN ds i)
    (motive : ∀ i x, Gd i →
      Members ds r.scheme I (FamilyAt r.scheme ps) Gd i x → Candidate (program ds) (I (result P i x)))
    (methods : Methods r.scheme ps P ms I)
    {j : Index d r.scheme.index.isSome n}
    (sj : Gd j) (hw : Members ds r.scheme I (FamilyAt r.scheme ps) Gd j w) :
    I (result P j w) (.app r.scrut (indexed (block r.scheme ps P ms) j) w) :=
  eliminate hd hp hm sp sm sP M.conv norm motive (actionPi ok mem M methods) sj hw

end Linea.Core.Mixed.Marked.Indexed
