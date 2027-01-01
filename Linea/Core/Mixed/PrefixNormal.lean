import Linea.Core.Mixed.Prefix
import Linea.Core.Mixed.NormGraphNormal

/-! A loaded extension preserves and reflects normalization on arbitrary
prefix syntax. Neither typing nor admission is needed for this argument. -/
namespace Linea.Core.Mixed
variable {d e n : Nat} (h : d ≤ e) {ds : Library d} {es : Library e}
  (old : load ds = true) (full : load (relocate h ds ++ es) = true)
  {x : Term (d+n)} {t : Term (e+n)}

include old full

theorem prefix_old_path (p : Steps (program (relocate h ds ++ es)) (x.grow h) t) :
    ∃ y, Steps (program ds) x y ∧ t = y.grow h := by
  obtain ⟨suffix,eq,fresh⟩ := prefix_program h old full
  rw [eq] at p
  exact p.shrink h fresh

theorem prefix_normal_iff :
    Marked.Normal (program (relocate h ds ++ es)) (x.grow h) ↔ Marked.Normal (program ds) x := by
  obtain ⟨suffix,eq,fresh⟩ := prefix_program h old full
  rw [eq]
  refine ⟨fun nf _ r => nf (r.grow h fresh),?_⟩
  intro nf y r
  obtain ⟨_,s,_⟩ := r.shrink h fresh
  exact nf s

theorem prefix_sn_iff :
    Marked.StronglyNormalizing (program (relocate h ds ++ es)) (x.grow h) ↔
      Marked.StronglyNormalizing (program ds) x := by
  obtain ⟨suffix,eq,fresh⟩ := prefix_program h old full
  rw [eq]
  unfold Marked.StronglyNormalizing
  constructor
  · intro sn
    generalize image : x.grow h = t at sn
    induction sn generalizing x with
    | intro t _ ih =>
      subst t
      exact Acc.intro _ (fun y r => ih _ (Step.grow h fresh r) rfl)
  · intro sn
    induction sn with
    | intro x _ ih =>
      apply Acc.intro
      intro y r
      obtain ⟨_,s,rfl⟩ := Step.shrink h fresh r
      exact ih _ s

end Linea.Core.Mixed
