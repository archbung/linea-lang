import Linea.Core.Mixed.MarkLayerInputs
import Linea.Core.Mixed.MarkFields

/-! A rebuilt constructor remains in the layer after arbitrary
reductions of its erased parameters and all its fields. -/
namespace Linea.Core.Mixed.Marked
open Dispatch (Args applyArgs head head_inj parameters arg pick)
variable {d n k : Nat} {ds : Library d} {j : Fin d} {xs ys zs : Args (d+n)}
  {M : Ordinary (program ds)} {I : Indices d n} {X : FamilyAt d n} {b : Bool}
  {D T : Family d} {L : Layer d k} {s : Subst (d+k) (d+n)} {R : Term (d+n)}

private theorem follow (p : ArgsRel (Steps (program ds)) xs ys)
    (q : ArgsRel (Par (program ds)) ys zs) : ArgsRel (Steps (program ds)) xs zs := by
  induction p generalizing zs with
  | nil => cases q; exact .nil
  | cons h _ ih =>
    cases q with
    | cons e tail => exact .cons (h.trans e.steps) (ih tail)

private theorem rigidPath {y : Term (d+n)} (miss : lookup (program ds) j = none)
    (h : Steps (program ds) (applyArgs (head j) xs) y) :
    ∃ zs, y = applyArgs (head j) zs ∧ ArgsRel (Steps (program ds)) xs zs := by
  induction h with
  | nil =>
    refine ⟨xs,rfl,?_⟩
    induction xs with
    | nil => exact .nil
    | cons p _ ih => exact .cons .nil ih
  | snoc _ e ih =>
    obtain ⟨vs,rfl,r⟩ := ih
    obtain ⟨ws,rfl,p⟩ := (step_par e).spine_inv (by
      intro args _ z t
      obtain ⟨_,hit,_⟩ := step_head t
      rw [miss] at hit
      contradiction)
    exact ⟨_,rfl,follow r p⟩

private theorem splitFields (p : ArgsRel (Steps (program ds)) (xs ++ ys) zs)
    (len : xs.length = k) :
    Related ds (parameters k xs) (parameters k zs) ∧
    ArgsRel (Steps (program ds)) ys (zs.drop k) := by
  constructor
  · have stepAt (i : Nat) : Steps (program ds) (arg (xs ++ ys) i) (arg zs i) := by
      generalize xs ++ ys = vs at p ⊢
      induction p generalizing i with
      | nil => exact .nil
      | cons h _ ih => cases i; exact h; exact ih _
    intro i
    cases i using Slot.cases (d := d) (n := k) with
    | g j =>
      simp only [parameters, Subst.ofLocals, Slot.split_decl]
      exact .refl _
    | l j =>
      simp only [parameters,Subst.ofLocals_loc]
      have e := stepAt (k-1-j.val)
      rw [arg,List.getElem?_append_left (by omega)] at e
      exact e.conv
  · subst k
    induction xs generalizing zs with
    | nil => exact p
    | cons a xs ih =>
      cases a
      cases p with
      | cons _ tail => exact ih tail

theorem layerIntro (ok : load ds = true) (ht : LayerForm M I b L T s R)
    (good : Good (program ds) I X) {a : T.Ctor} (ha : a ∈ T.ctors)
    {row : ResponseRow d T.index.isSome b T.arity} (hm : mark b L.carrier T a = some row)
    (hx : rowAt M X row (parameters T.arity (L.actuals s R))
      (applyArgs T.key.term (L.actuals s R)) (L.apply T s R) ys)
    (sn : ∀ z ∈ ys, StronglyNormalizing (program ds) z.2) :
    layer M X b L T s R (applyArgs (applyArgs a.key.term (L.actuals s R)) ys) := by
  have miss := ht.loaded.ctor ok ha
  constructor
  · have h := ht.headSN (key := a.key) miss id .id ys sn
    rwa [Term.rename_id] at h
  · intro c zs hit _ path r mr
    rw [← Dispatch.append] at path
    obtain ⟨ws,eq,p⟩ := rigidPath (j := a.key.level) miss path
    obtain ⟨key,rfl⟩ := head_inj eq
    rw [key,ht.loaded.pick ok ha] at hit
    cases hit
    rw [hm] at mr
    cases mr
    have len : (L.actuals s R).length = T.arity := by
      simpa only [List.length_map,List.length_replicate] using congrArg List.length ht.actualGrades
    obtain ⟨conv,tail⟩ := splitFields p len
    have heads := conv.sub (T.head T.key)
    rw [Layer.head_actual _ _ ht.len] at heads
    exact rowAt_transport (rowAt_down (ht.rows a ha row hm) good hx tail) heads (.refl _)

end Linea.Core.Mixed.Marked
