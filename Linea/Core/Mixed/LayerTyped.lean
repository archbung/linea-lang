import Linea.Core.Mixed.LayerTypedMethods
import Linea.Core.Mixed.LayerTypedFinish

/-! Typing the generated elimination at the source instance, including
the answer universe chosen by the target instance. -/
namespace Linea.Core.Mixed
open Dispatch
variable {d n k : Nat} {ds : Library d} {Γ : Context (d+n)} {L : Layer d k}
  {s : Subst (d+k) (d+n)} {S R : Term (d+n)} {D T : Family d}

namespace Layer

private theorem typeHead (w : Ready ds Γ) (mem : ∀ x ∈ D.entries, x ∈ entries ds)
    (len : L.args.length + 1 = D.arity) (h : Has ds Γ (L.apply D s S)) :
    Typed ds Γ (applyArgs D.key.term (L.actuals s S))
      (sortAt D.universeLevel (D.index.map (Term.subst (parameters D.arity (L.actuals s S))))) := by
  have e : (D.key, D.familyType) ∈ entries ds := mem _ (by simp [Family.entries])
  have ty := supply w (D := D) e len h e
  cases i : D.index <;> rw [i] at ty <;> exact ty

private theorem beginMethods (w : Ready ds Γ) (mem : (D.key, D.familyType) ∈ entries ds)
    (len : L.args.length + 1 = D.arity) (h : Has ds Γ (L.apply D s S))
    (elim : (D.elim, D.eliminatorType) ∈ entries ds)
    (hA : Typed ds Γ (applyArgs D.key.term (L.actuals s S))
      (sortAt D.universeLevel (D.index.map (Term.subst (parameters D.arity (L.actuals s S))))))
    {B : Term (d+n)} (hB : Typed ds Γ B
      (sortAt D.resultLevel (D.index.map (Term.subst (parameters D.arity (L.actuals s S)))))) :
    let p := motive (D.index.map (Term.subst (parameters D.arity (L.actuals s S))))
      (applyArgs D.key.term (L.actuals s S)) B
    Typed ds Γ (.app .zero (applyArgs D.elim.term (L.actuals s S)) p)
      (D.methods (parameters D.arity (L.actuals s S)) p D.ctors) := by
  have ht := supply w (D := D) mem len h elim
  rw [Term.subst] at ht
  have mp : Typed ds Γ (motive (D.index.map (Term.subst (parameters D.arity (L.actuals s S))))
      (applyArgs D.key.term (L.actuals s S)) B)
      (D.motive.subst (parameters D.arity (L.actuals s S))) := by
    unfold Family.motive
    cases e : D.index <;> rw [e] at hA hB <;>
      simp only [Term.subst, Term.subst_weaken, head_actual D D.key len s S] <;> exact motive_typed w hA hB
  have hm := w.apply ht mp (.refl _)
  rw [Family.open_methods] at hm
  exact hm

private theorem index_shape {a : Nat} (m : Match a D T) : T.index.isSome = D.index.isSome := by
  obtain ⟨ha,hi,_⟩ := m
  cases D
  cases T
  simp only at ha
  subst_vars
  rfl

private theorem beta_at {j : Nat} (a : Option (Term (d+j))) (r : Subst (d+j) (d+n))
    (A B : Term (d+n)) {m k'} (ρ : Ren (d+n) (d+m)) (i : Index d a.isSome k')
    (z : Subst (d+k') (d+m)) (y : Term (d+m)) :
    Conv (program ds) (i.applyTo (B.rename ρ) z)
      (.app .zero (i.applyTo ((motive (a.map (Term.subst r)) A B).rename ρ) z) y) := by
  cases a with
  | none => exact motive_beta none A B ρ i z y
  | some t => exact motive_beta (some (t.subst r)) A B ρ i z y

end Layer
open Layer

/-- A layer action maps the offer at the seed level to the declaration's
response. It uses the slot selected in the original parameter telescope,
including when the two actual carriers coincide. -/
theorem layerAction_typed {b : Bool} {g x y J : Term (d+n)} {I : Intro d} {u w : Nat}
    {is : List (Intro d)} {boundary : Fin d}
    (W : Ready ds Γ) (hl : layerOK (catalog ds) boundary b u is L = true)
    (hi : I ∈ is) (ha : layerAction b (catalog ds) I.level L s S R g x = some y)
    (TS : Typed ds Γ S (seedTy b J I.level)) (TG : Typed ds Γ g (callbackTy b J S R))
    (TX : Typed ds Γ x (resultType (catalog ds) (some I.level) S s (.layer (indexed := b) L)))
    (TR : Typed ds Γ (resultType (catalog ds) none R s (.layer (indexed := b) L)) (.univ w)) :
    Typed ds Γ y (resultType (catalog ds) none R s (.layer (indexed := b) L)) := by
  unfold layerAction at ha
  obtain ⟨D, src, ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨T, dst, ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨r, mode, ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨f, methods, out⟩ := Option.bind_eq_some_iff.mp ha
  cases out
  simp only [resultType, src, dst] at TX TR ⊢
  simp only [layerOK, dst, Bool.and_eq_true, List.all_eq_true] at hl
  have align := hl.2 _ hi
  rw [src] at align
  have m := matching align
  have len := Nat.eq_of_beq_eq_true hl.1.1.1.1.2
  have sel := eq_of_beq hl.1.1.1.2
  have l := len.trans m.arity
  have hD := resolved_entries src
  have hT := resolved_entries dst
  obtain ⟨_,hX⟩ := TX.regular W.valid
  have hs : Has ds Γ (L.apply D s S) := ⟨_,hX⟩
  have ht : Has ds Γ (L.apply T s R) := ⟨_,TR⟩
  have hA := typeHead W hD l hs
  have hB := typeHead W hT len ht
  rw [index_agrees m l s S R] at hB
  have mr : r ∈ D.rules := List.mem_of_find?_eq_some mode
  have q := List.find?_some mode
  obtain ⟨grade,level⟩ := Bool.and_eq_true_iff.mp q
  have hq := eq_of_beq grade
  have answer := Nat.eq_of_beq_eq_true level
  have owner := D.owns mr
  obtain ⟨F, key⟩ := r
  change F = D at owner
  subst F
  let E := (Rule.mk D key).scheme
  have entry : (E.elim,E.eliminatorType) ∈ entries ds :=
    hD _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, mr, rfl⟩))
  rw [← answer] at hB
  have data : (D.key,D.familyType) ∈ entries ds := hD _ (by simp [Family.entries])
  have same : E.familyType = D.familyType := by
    obtain ⟨_,_,_,idx,_,_,_,_,_⟩ := D
    cases idx <;> rfl
  rw [← same] at data
  have init := beginMethods (D := E) W data l hs entry hA hB
  have result := methodActions_typed (s := s) (y := f) W align key hq hT len ht TS TG
    (beta_at D.index (parameters D.arity (L.actuals s S)) (applyArgs D.key.term (L.actuals s S))
      (applyArgs T.key.term (L.actuals s R))) (fun _ h => h) m.rows init (by
        cases eq : D.index <;> rw [eq] at methods <;> exact methods)
  have done := finish (D := E) (s := s) W l (sel.trans (index_shape (D := D) m)) hq hA result TX TR
  cases eq : L.selector <;> rw [eq] at done <;> exact done

end Linea.Core.Mixed
