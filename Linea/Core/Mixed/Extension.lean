import Linea.Core.Mixed.Growth
import Linea.Core.Mixed.Joining

/-! Conservative extension for arbitrary open terms in a prefix.
`Step.shrink` recovers both the step and its target. In `conservative`,
joining first lets us use this fact even when expansions introduce fresh
declarations. -/
namespace Linea.Core.Mixed
variable {d e n : Nat} (h : d ≤ e) {ds : Program d} {es : Program e}
  (fresh : ∀ r ∈ es, d ≤ r.key.val) {x y : Term (d+n)} {t : Term (e+n)}

section
include fresh

theorem Step.grow (r : Step ds x y) :
    Step (Mixed.grow h ds ++ es) (x.grow h) (y.grow h) := by
  induction r with
  | root a => exact .root (by rw [step_grow h ds es fresh,a]; rfl)
  | beta => rw [Term.grow_app,Term.grow_lam,Term.grow_instantiate]; exact .beta
  | piL _ ih => rw [Term.grow_pi,Term.grow_pi]; exact .piL ih
  | piR _ ih => rw [Term.grow_pi,Term.grow_pi]; exact .piR ih
  | lamL _ ih => rw [Term.grow_lam,Term.grow_lam]; exact .lamL ih
  | lamR _ ih => rw [Term.grow_lam,Term.grow_lam]; exact .lamR ih
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih

theorem Conv.grow (r : Conv ds x y) :
    Conv (Mixed.grow h ds ++ es) (x.grow h) (y.grow h) := by
  induction r with
  | red a => exact .red (a.grow h fresh)
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

theorem Step.shrink (r : Step (Mixed.grow h ds ++ es) (x.grow h) t) :
    ∃ y, Step ds x y ∧ t = y.grow h := by
  generalize eq : x.grow h = a at r
  induction r with
  | root s =>
    rw [← eq,step_grow h ds es fresh] at s
    obtain ⟨y,p,q⟩ := Option.map_eq_some_iff.mp s
    exact ⟨_,.root p,q.symm⟩
  | beta =>
    cases x with
    | app q f u =>
      rw [Term.grow_app] at eq
      obtain ⟨rfl,eq,rfl⟩ := Term.app.inj eq
      cases f <;> try contradiction
      rw [Term.grow_lam] at eq
      cases eq
      exact ⟨_,.beta,(Term.grow_instantiate h _ _).symm⟩
    | _ => contradiction
  | piL _ ih | lamL _ ih | appL _ ih | piR _ ih | lamR _ ih | appR _ ih =>
    cases x <;> try contradiction
    all_goals
      first | rw [Term.grow_pi] at eq | rw [Term.grow_lam] at eq | rw [Term.grow_app] at eq
      cases eq
      obtain ⟨_,g,rfl⟩ := ih rfl
      first
        | exact ⟨_,.piL g,(Term.grow_pi h _ _ _).symm⟩
        | exact ⟨_,.piR g,(Term.grow_pi h _ _ _).symm⟩
        | exact ⟨_,.lamL g,(Term.grow_lam h _ _ _).symm⟩
        | exact ⟨_,.lamR g,(Term.grow_lam h _ _ _).symm⟩
        | exact ⟨_,.appL g,rfl⟩
        | exact ⟨_,.appR g,rfl⟩

theorem Steps.shrink (r : Steps (grow h ds ++ es) (x.grow h) t) :
    ∃ y, Steps ds x y ∧ t = y.grow h := by
  induction r with
  | nil => exact ⟨_,.nil,rfl⟩
  | snoc _ s ih =>
    obtain ⟨_,p,rfl⟩ := ih
    obtain ⟨_,g,rfl⟩ := s.shrink h fresh
    exact ⟨_,p.snoc g,rfl⟩

end

/-- Fresh keys suffice for step reflection. Separation of the whole
program is used only to join the two images. Neither endpoint needs a
typing derivation. -/
theorem conservative (ds : Program d) (es : Program e)
    (fresh : ∀ r ∈ es, d ≤ r.key.val) (ok : separated (grow h ds ++ es) = true)
    (x y : Term (d+n)) :
    Conv (grow h ds ++ es) (x.grow h) (y.grow h) ↔ Conv ds x y := by
  refine ⟨?_,Conv.grow h fresh⟩
  intro eq
  obtain ⟨_,a,b⟩ := eq.join ok
  obtain ⟨_,l,u⟩ := Steps.shrink h fresh a
  obtain ⟨_,r,v⟩ := Steps.shrink h fresh b
  cases Term.grow_injective h (u.symm.trans v)
  exact l.conv.trans r.conv.symm

end Linea.Core.Mixed
