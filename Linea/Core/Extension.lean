import Linea.Core.GrowDispatch
import Linea.Core.Shape

/-! Conversion across two differently sized declaration tables.
Recover prefix computation in two stages. First restrict the rules in
the large allocation, then invert insertion of the fresh slots. -/
namespace Linea.Core
open Dispatch
variable {d e n : Nat} {ds : Families d} {es : Families e} {x y : Term (d+n)}
  {t : Term (e+n)} (h : d ≤ e)

theorem Step.grow (r : Step ds x y) : Step (ds.grow h) (x.grow h) (y.grow h) := by
  induction r with
  | root a => exact .root (by rw [step_grow,a]; rfl)
  | beta => rw [Term.grow_app,Term.grow_lam,Term.grow_instantiate]; exact .beta
  | piL _ ih => rw [Term.grow_pi,Term.grow_pi]; exact .piL ih
  | piR _ ih => rw [Term.grow_pi,Term.grow_pi]; exact .piR ih
  | lamL _ ih => rw [Term.grow_lam,Term.grow_lam]; exact .lamL ih
  | lamR _ ih => rw [Term.grow_lam,Term.grow_lam]; exact .lamR ih
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih

theorem Conv.grow (r : Conv ds x y) : Conv (ds.grow h) (x.grow h) (y.grow h) := by
  induction r with
  | red a => exact .red (a.grow h)
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

theorem Step.shrink (r : Step (ds.grow h) (x.grow h) t) :
    ∃ y, Step ds x y ∧ t = y.grow h := by
  generalize eq : x.grow h = a at r
  induction r with
  | root s =>
    rw [← eq,step_grow] at s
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

theorem Steps.shrink (r : Steps (ds.grow h) (x.grow h) t) :
    ∃ y, Steps ds x y ∧ t = y.grow h := by
  induction r with
  | nil => exact ⟨_,.nil,rfl⟩
  | snoc _ s ih =>
    obtain ⟨_,p,rfl⟩ := ih
    obtain ⟨_,g,rfl⟩ := s.shrink h
    exact ⟨_,p.snoc g,rfl⟩

namespace Families
theorem grow_keys (ds : Families d) : (ds.grow h).flatMap keys = ds.flatMap keys := by
  induction ds with
  | nil => rfl
  | cons D ds ih =>
    change ((D.grow h) :: Families.grow h ds).flatMap keys = _
    rw [List.flatMap_cons,List.flatMap_cons,ih,Dispatch.layout,Dispatch.layout,Family.grow_rules]
    cases D with
    | mk key k p i u cs r l more =>
      cases i <;> simp only [Family.grow,List.map_map] <;> rfl

theorem grow_uses (ok : ds.load = true) (x : Term (d+n)) :
    Uses (fun i => i.val ∈ (ds.grow h).flatMap keys) (x.grow h) := by
  have all := Within.scope (p := fun _ => true) (Families.full_scope x _ (fun _ => rfl))
  unfold Uses Term.grow
  apply all.rename
  intro i _
  cases i using Slot.cases (d := d) (n := n) with
  | l i => simp only [Ren.extend,Slot.split_loc,allowed]
  | g j =>
    rw [Ren.extend,Slot.split_decl,allowed,Slot.split_decl,grow_keys]
    change j.val ∈ ds.flatMap keys
    unfold keys
    rw [← List.map_flatMap,show ds.flatMap Family.entries = ds.entries from rfl,
      (Families.layout ok).1]
    exact List.mem_range.mpr j.isLt

end Families

variable {h}

structure Extension (h : d ≤ e) (ds : Families d) (es : Families e) : Prop where
  loaded : ds.load = true
  admitted : (ds.grow h ++ es).admit = true

namespace Extension
variable (ext : Extension h ds es)
include ext

theorem old_path (p : Steps (ds.grow h ++ es) (x.grow h) t) :
    ∃ y, Steps ds x y ∧ t = y.grow h :=
  ((Support.separated (Families.loaded ext.admitted)).path ext.admitted
    (Families.grow_uses h ext.loaded x) p).1.shrink h

/-- Both endpoints are images of arbitrary open prefix terms. A joining
term is recovered from the two forward paths, then compared by injectivity. -/
theorem conservative : Conv (ds.grow h ++ es) (x.grow h) (y.grow h) ↔ Conv ds x y := by
  refine ⟨?_,fun r => (r.grow h).append es⟩
  intro eq
  obtain ⟨_,a,b⟩ := eq.join (Families.loaded ext.admitted)
  obtain ⟨_,l,u⟩ := ext.old_path a
  obtain ⟨_,r,v⟩ := ext.old_path b
  cases Term.grow_injective h (u.symm.trans v)
  exact l.conv.trans r.conv.symm

theorem normal_iff : Normal (ds.grow h ++ es) (x.grow h) ↔ Normal ds x := by
  refine ⟨fun nf _ r => nf ((r.grow h).append es),?_⟩
  intro nf y r
  have g := (Support.separated (Families.loaded ext.admitted)).restrict ext.admitted
    (Families.grow_uses h ext.loaded x) r
  obtain ⟨_,s,_⟩ := g.1.shrink h
  exact nf s

theorem sn_iff : StronglyNormalizing (ds.grow h ++ es) (x.grow h) ↔ StronglyNormalizing ds x := by
  rw [(Support.separated (Families.loaded ext.admitted)).sn_iff ext.admitted
    (Families.grow_uses h ext.loaded x)]
  unfold StronglyNormalizing
  constructor
  · intro sn
    generalize eq : x.grow h = t at sn
    induction sn generalizing x with
    | intro t _ ih =>
      subst t
      exact Acc.intro _ (fun y r => ih _ (Step.grow h r) rfl)
  · intro sn
    induction sn with
    | intro x _ ih =>
      apply Acc.intro
      intro y r
      obtain ⟨_,s,rfl⟩ := Step.shrink h r
      exact ih _ s

end Extension
end Linea.Core
