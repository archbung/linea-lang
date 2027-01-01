import Linea.Core.Mixed.NormResultIndices
import Linea.Core.Mixed.NormResultParams

/-! A source specialization changes the carrier level. Its marked
telescope still agrees with a target constructor. In particular the
ordinary domains retain the bounds proved at the target level. -/
namespace Linea.Core.Mixed.Marked
open Dispatch (parameters)
variable {d k n : Nat} {ds : Library d} {M : Atoms ds} {B : Receiver d}
  {b : Bool} {D T : Family d} {L : Layer d k}
  {J S : Term (d+n)} {e : Subst (d+k) (d+n)}

theorem sourceBefore (ok : receiverOK (catalog ds) B = true)
    (need : Mixed.Real.Needs B (.layer L)) {i : Intro d} (hi : i ∈ B.intros)
    (hd : resolve (catalog ds) (L.source i.level) = some D) :
    D.key.level.val < B.key.level.val := by
  obtain ⟨s,t,hr,early⟩ := demand_resolved ok
    (need i hi ⟨L.target,L.source i.level,L.carrier⟩ rfl)
  unfold resolveDemand at hr
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨U,hu,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,hmode,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,hst⟩ := Option.bind_eq_some_iff.mp rest
  have eq : U = D := Option.some.inj (hu.symm.trans hd)
  subst U
  cases hst
  have own := D.owns (List.mem_of_find?_eq_some hmode)
  exact early D (List.mem_cons.mpr (.inl own.symm)) (D.key,D.familyType)
    (List.mem_append_left _ List.mem_cons_self)


theorem selfPair (h : Layer.Match L.carrier D T) : Layer.Match L.carrier T T := by
  obtain ⟨arity,idx, bound,fixed,_⟩ := h
  cases D
  obtain ⟨_,l,_,j,_,_,_,_,_⟩ := T
  simp only at arity
  subst l
  simp only at idx
  have eq := eq_of_heq idx
  subst j
  exact ⟨rfl,HEq.rfl,bound,fixed,HEq.rfl⟩

theorem pairSelector (h : Layer.Match L.carrier D T)
    (sel : L.selector.isSome = T.index.isSome) : L.selector.isSome = D.index.isSome := by
  obtain ⟨arity,idx,_⟩ := h
  cases D
  obtain ⟨_,l,_,j,_,_,_,_,_⟩ := T
  simp only at arity
  subst l
  simp only at idx sel ⊢
  exact sel.trans (congrArg Option.isSome (eq_of_heq idx))

theorem transferRows (pair : Layer.Match L.carrier D T)
    (marks : ∀ t ∈ T.ctors, ∃ row, mark b L.carrier T t = some row)
    (rows : ∀ t ∈ T.ctors, ∀ row, mark b L.carrier T t = some row →
      RowForm (actual M) (indexDomain M b J) S row (parameters T.arity (L.actuals e S))) :
    ∀ a ∈ D.ctors, ∀ row, mark b L.carrier D a = some row →
      RowForm (actual M) (indexDomain M b J) S row (parameters D.arity (L.actuals e S)) := by
  intro a ha row hm
  obtain ⟨arity,idx,_,_,eq⟩ := pair
  cases D
  obtain ⟨_,l,_,j,_,_,_,_,_⟩ := T
  simp only at arity
  subst l
  simp only at idx
  have same := eq_of_heq idx
  subst j
  have shapes := eq_of_heq eq
  unfold Layer.shapes at shapes
  have mem := List.mem_map_of_mem (f := fun c => c.fields.ctor (.univ 0)) ha
  rw [shapes] at mem
  obtain ⟨t,ht,shape⟩ := List.mem_map.mp mem
  obtain ⟨r,hr⟩ := marks t ht
  have info := rows t ht r hr
  obtain ⟨_,_,src⟩ := Option.bind_eq_some_iff.mp hm
  obtain ⟨_,_,dst⟩ := Option.bind_eq_some_iff.mp hr
  have fields := marked_inj dst src shape
  simp only at src dst fields
  rw [fields] at dst
  cases Option.some.inj (dst.symm.trans src)
  exact info

end Linea.Core.Mixed.Marked
