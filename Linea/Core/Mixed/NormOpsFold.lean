import Linea.Core.Mixed.NormOpsBase
import Linea.Core.Mixed.MarkDispatchSat
import Linea.Core.Mixed.MarkFieldsBase

/-! Open one method at a time. Each extension carries all preceding
computable arguments into the new local context. -/
namespace Linea.Core.Mixed.Marked
open Dispatch
variable {d n k : Nat} {ds : Library d} {M : Atoms ds}

theorem methodFold {α : Type} (ms : List α) (q : Grade) (A : α → Term (d+k)) (T : Term (d+k))
    {s : Subst (d+k) (d+n)} {f : Term (d+n)} (hf : HeadSN (program ds) f)
    (top : ∃ P, Top M ((ms.foldr (fun m t => Term.pi q (A m) t.weaken) T).subst s) P)
    (body : ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → ∀ fs : Args (d+m),
      fs.map Prod.fst = List.replicate ms.length q →
      (∀ a j, ms[j]? = some a → Comp M (arg fs j) ((A a).subst (fun i => (s i).rename r))) →
      (∃ P, Top M (T.subst (fun i => (s i).rename r)) P) →
      Comp M (applyArgs (f.rename r) fs) (T.subst (fun i => (s i).rename r))) :
    Comp M f ((ms.foldr (fun m t => Term.pi q (A m) t.weaken) T).subst s) := by
  induction ms generalizing n f with
  | nil =>
    rw [List.foldr_nil] at top ⊢
    have h := body id .id [] rfl (by simp) (by simp only [Term.rename_id]; exact top)
    simp only [Term.rename_id] at h
    exact h
  | cons a ms ih =>
    rw [List.foldr_cons,Term.subst] at top ⊢
    have sf := hf id .id [] (by simp)
    rw [Term.rename_id] at sf
    refine introAction top sf ?_
    intro m r hr x hx next
    rw [Term.rename_subst] at hx
    rw [Term.rename_subst,← Subst.lift_rename,Term.open_sub,Term.weaken,
      Term.subst_rename] at next ⊢
    let u : Subst (d+k) (d+m) := fun i => (s i).rename r
    have more : HeadSN (program ds) (.app q (f.rename r) x) := by
      intro j v hv ys sn
      rw [Term.rename,Term.rename_rename]
      apply hf _ (compose hr hv) ((q,x.rename v)::ys)
      intro z hz
      rcases List.mem_cons.mp hz with rfl|h
      · exact hv.sn hx.sn
      · exact sn z h
    refine ih (s := u) more next ?_
    intro l v hv ys gy hys gt
    have env : (fun i => (u i).rename v) = (fun i => (s i).rename (v ∘ r)) := by
      funext i
      exact Term.rename_rename _ _ _
    rw [env] at gt hys ⊢
    rw [Term.rename,Term.rename_rename]
    apply body _ (compose hr hv) ((q,x.rename v)::ys) _ _ gt
    · rw [List.map_cons,gy,List.length_cons,List.replicate_succ]
    · intro b j e
      cases j with
      | zero =>
        cases e
        have h := hx.move hv
        rw [Term.rename_subst,env] at h
        exact h
      | succ j => exact hys b j e

end Linea.Core.Mixed.Marked
