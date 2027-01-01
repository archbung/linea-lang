import Linea.Core.ErasedDispatch

/-! Erasure retains the head and argument grades of a declaration spine. -/
namespace Linea.Core.Runtime
open Dispatch

variable {d n : Nat} {f : Term (d+n)} {j : Fin d} {xs : Args (d+n)}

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

end Linea.Core.Runtime
