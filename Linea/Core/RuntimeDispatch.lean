import Linea.Core.ErasedDispatch

/-! Erasure keeps each declaration head and its argument grades. When
scrutiny is live, this recovers both spines of the source redex. -/
namespace Linea.Core.Runtime
open Dispatch

variable {d n : Nat} {ds : Library d} {f x y : Term (d+n)} {q : Grade}
  {j : Fin d} {xs : Args (d+n)}

private theorem recoverView (f : Term (d+n)) (us vs : Args (d+n))
    (grades : us.map Prod.fst = vs.map Prod.fst)
    (e : view (erase f) vs = some (j,xs)) :
    ∃ ys, view f us = some (j,ys) ∧ ys.map Prod.fst = xs.map Prod.fst := by
  cases f with
  | var i =>
    cases i using Slot.cases (d := d) (n := n) with
    | l i => simp [erase,view,spine,Slot.split_loc] at e
    | g i =>
      simp [erase,view,spine,Slot.split_decl] at e
      obtain ⟨rfl,rfl⟩ := e
      exact ⟨us,by simp [view,spine,Slot.split_decl],grades⟩
  | app q f t =>
    exact recoverView f ((q,t)::us) ((q,mask q (erase t))::vs)
      (by simp only [List.map_cons,grades]) e
  | _ => simp [erase,dummy,view,spine] at e
termination_by sizeOf f

/-- A visible declaration spine has the same head and grades before erasure. -/
theorem viewEraseInv (e : view (erase f) [] = some (j,xs)) :
    ∃ ys, view f [] = some (j,ys) ∧ ys.map Prod.fst = xs.map Prod.fst :=
  recoverView f [] [] rfl e

/-- A live root contraction lifts to a single step on the original source.
The library may also contain rules with erased scrutiny. -/
theorem liveRootLift (ok : ds.admit = true) (live : q ≠ .zero)
    (e : root ds (erase (.app q f x)) = some y) :
    ∃ t, Step ds (.app q f x) t ∧ erase t = y := by
  obtain ⟨_,h,_⟩ := Option.map_eq_some_iff.mp e
  have same : patch ds (erase (.app q f x)) = .app q (erase f) (erase x) := by
    cases q <;> first | rfl | contradiction
  rw [same,Dispatch.step] at h
  split at h <;> try contradiction
  rename_i i us j vs hf hx
  split at h <;> try contradiction
  rename_i r hr
  rw [fire] at h
  split at h <;> try contradiction
  rename_i c hc
  split at h <;> try contradiction
  rename_i grades
  obtain ⟨xs,vf,gf⟩ := viewEraseInv hf
  obtain ⟨ys,vx,gx⟩ := viewEraseInv hx
  have step : Dispatch.step ds (.app q f x) = some (contract r c xs ys) := by
    rw [Dispatch.step,vf,vx]
    simp only [hr,fire,hc,gf,gx,ite_eq_left grades]
  exact ⟨_,.root step,Option.some.inj ((forwardRoot ok step).symm.trans e)⟩

end Linea.Core.Runtime
