import Linea.Core.Mixed.MarkLayer
import Linea.Core.Mixed.MarkedData
import Linea.Core.Mixed.MarkedLaws
import Linea.Core.Mixed.ActionTypedTemplate
import Linea.Core.Mixed.Reach

/-! Map a fully computable transition result into a separate candidate
at each marked successor. This includes the actual generated contractum
of every loaded method and introduction. -/
namespace Linea.Core.Mixed.Marked
open Dispatch (Args parameters arg applyArgs)
variable {d k n : Nat} {b : Bool} {ds : Library d} {M : Ordinary (program ds)}
  {I : Indices d n} {X : FamilyAt d n} {res : Result d b k}
  {s : Subst (d+k) (d+n)} {S R g x y : Term (d+n)} {j : Intro d}

/-- A generated request binds a fresh argument, even before a fixed
answer. Compute the open body there to establish strong normalization.
Then use safe β expansion for each actual argument. -/
theorem actionAt {u : Nat} {is : List (Intro d)} {boundary : Fin d}
    (ok : load ds = true) (valid : resultOK (catalog ds) boundary u is res = true)
    (hj : j ∈ is)
    (src : ResultForm M (some j.level) I S s res) (dst : ResultForm M none I R s res)
    (good : Good (program ds) I X) (cb : Callback M I S g X)
    (hx : M.Comp x (resultType (catalog ds) (some j.level) S s res))
    (ha : action (catalog ds) j.level res s S R g x = some y) :
    resultAt M none X R s res y := by
  induction res generalizing n with
  | fixed a =>
    rw [action] at ha
    cases ha
    exact hx
  | direct i =>
    rw [action] at ha
    cases ha
    have h : full M S id (indexAt i s) x := by
      rw [full, Term.rename_id, indexAt_apply]
      exact hx
    have out := cb id LocalRen.id _ src.2 x h
    rw [Term.rename_id, indexAt_apply] at out
    exact out
  | layer L =>
    simp only [ResultForm] at src dst
    obtain ⟨D, hd, hs⟩ := src
    obtain ⟨T, ht, hr⟩ := dst
    simp only [resultType, hd] at hx
    simp only [resultOK, layerOK, ht, Bool.and_eq_true, List.all_eq_true] at valid
    have align := valid.2 _ hj
    rw [hd] at align
    simp only [resultAt, ht]
    exact layerAction_act ok hd ht align hs hr good cb hx ha
  | request q a rest ih =>
    rw [action] at ha
    obtain ⟨body, hbody, he⟩ := Option.bind_eq_some_iff.mp ha
    cases he
    simp only [ResultForm, resultType] at src dst hx
    have input := (M.pi src.1).mp hx
    have fresh := (M.cand (M.move LocalRen.weaken dst.2.1)).loc 0
    have openInput := input.2 (m := n+1) Fin.succ LocalRen.weaken _ fresh
    dsimp only at openInput
    rw [requestType _ _ _ s S LocalRen.weaken _] at openInput
    have fs := src.2.2 _ LocalRen.weaken _ fresh
    have ft := dst.2.2 _ LocalRen.weaken _ fresh
    have sn := (resultAt_cand ok ft (good.move LocalRen.weaken)).sn
      (ih (Bool.and_eq_true_iff.mp valid).2 fs ft (good.move LocalRen.weaken)
        (cb.move LocalRen.weaken) openInput hbody)
    rw [resultAt]
    refine ⟨snLam _ (M.sn dst.2.1) sn, ?_⟩
    intro m r hr z hz
    apply (resultAt_cand ok (dst.2.2 r hr z hz) (good.move hr)).beta
      (hr.sn (M.sn dst.2.1)) (hr.lift.sn sn) ((M.cand (M.move hr dst.2.1)).sn hz)
    have arg := input.2 r hr z hz
    dsimp only at arg
    rw [requestType _ _ _ s S hr z] at arg
    exact ih (Bool.and_eq_true_iff.mp valid).2 (src.2.2 r hr z hz) (dst.2.2 r hr z hz)
      (good.move hr) (cb.move hr) arg (requestAction hbody hr z)

/-- On actual matched spines, the transition and receiver see the
producer's parameters and index. Lookup supplies both a template and
a reduction at the observer's assigned slot. -/
theorem observeIntroAt {B : Receiver d}
    {p : Method d B.index.isSome (depth B.arity B.index.isSome) × Nat} {xs ys : Args (d+n)}
    (ok : load ds = true) (hb : Block.codata B ∈ ds) (hp : p ∈ B.methods.zipIdx)
    (hj : j ∈ B.intros)
    (hx : xs.map Prod.fst = observerGrades B) (hy : ys.map Prod.fst = introGrades B)
    (good : Good (program ds) I X)
    (cb : Callback M I (arg ys B.arity) (callback B j ys) X) :
    let env := parameters (d := d) (depth B.arity B.index.isSome)
      (ys.take B.arity ++ currentIndex B ys)
    let carrier := (underMethodIndex (d := d) B.index.isSome
      (B.params.applyTo B.key.term (fun i => .var (Slot.loc i)))).subst env
    ResultForm M (some j.level) I (arg ys B.arity) env p.1.result →
    ResultForm M none I carrier env p.1.result →
    M.Comp (offer B p.2 ys)
      (resultType (catalog ds) (some j.level) (arg ys B.arity) env p.1.result) →
    ∃ y, step (program ds) (.app p.1.grade (applyArgs p.1.key.term xs)
      (applyArgs j.key.term ys)) = some y ∧ resultAt M none X carrier env p.1.result y := by
  intro env carrier src dst input
  obtain ⟨t, ht, hit⟩ := observe_intro_loaded ok hb hp hj hx hy
  have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (receiver_formed ok hb).1).2
    p.1 (List.fst_mem_of_mem_zipIdx hp)
  exact ⟨_, hit, actionAt ok (Bool.and_eq_true_iff.mp valid).2 hj src dst good cb input
    (template_action ht (Subst.preserves_ofLocals _ _) rfl rfl p.2)⟩

end Linea.Core.Mixed.Marked
