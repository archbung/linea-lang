import Linea.Core.TotalEvaluation
import Linea.Core.RuntimeDispatch

/-! Recover an erased scrutiny outside binders. A closed scrutinee can
be reduced to a constructor even when it is a deferred computation.
This argument does not apply to a neutral proof under a lambda. -/
namespace Linea.Core.Runtime
open Dispatch Canonical

variable {d : Nat} {ds : Library d} {f x y A : Term d}

/-- Follow the principal type through parameters, motive, methods and
optional index. The next operand must belong to the declared family. -/
private theorem scrutinee {D : Family d} {xs : Args d}
    (w : Ready ds (n := 0) ds.types) (pr : Principal ds (n := 0) ds.types f A)
    (sh : Shape (n := 0) (.scrut D) (xs.map Prod.fst) A)
    (h : Has ds (n := 0) ds.types (.app D.scrut (applyArgs f xs) x)) :
    ∃ us : Args d, Typed ds (n := 0) ds.types x (applyArgs (head D.key.level) us) := by
  induction xs generalizing f A with
  | nil =>
    cases sh with
    | scrut => exact ⟨_, (pr.advance w h).1⟩
  | cons p xs ih =>
    obtain ⟨q,t⟩ := p
    cases sh with
    | more k =>
      change Has ds (n := 0) ds.types (.app D.scrut (applyArgs (.app q f t) xs) x) at h
      exact ih (pr.advance w h.fn.head).2 (k.sub (Subst.preserves_instantiate (n := 0) t)) h

private theorem expose {r : Rule d} {xs : Args d}
    (ok : ds.admit = true) (found : find ds r.key.level = some r)
    (grades : xs.map Prod.fst = elimGrades r.owner)
    (ty : Typed ds (n := 0) ds.types (.app r.scrut (applyArgs (head r.key.level) xs) x) A) :
    ∃ v t, Steps ds (n := 0) x v ∧
      Dispatch.step ds (n := 0) (.app r.scrut (applyArgs (head r.key.level) xs) v) = some t := by
  have load := Library.loaded ok
  have w : Ready ds (n := 0) ds.types :=
    Locals.Valid.ready (l := .empty) trivial load
  have row : ds.types (Slot.decl (n := 0) r.key.level) = r.scheme.eliminatorType :=
    Library.selected_type load found
  have pr : Principal ds (n := 0) ds.types (head r.key.level) r.scheme.eliminatorType := by
    rw [← row]
    exact ⟨.var,fun h => h.var_inv⟩
  obtain ⟨_,hx⟩ := scrutinee (D := r.scheme) (xs := xs) w pr
    (by rw [grades]; exact eliminator _) ⟨_,ty⟩
  have mem := (selected found).1
  obtain ⟨v,path,_,⟨c,hc,ys,rfl,hy⟩,_⟩ := Library.closedData ok mem hx
  have m : Match ds (n := 0) r c xs ys := ⟨found,picked load mem hc,grades,hy⟩
  exact ⟨_,_,path,m.step⟩

/-- An erased root contraction on a closed typed call lifts to a nonempty
source path. Preparatory steps occur inside the erased argument alone. -/
theorem erasedRootLift (ok : ds.admit = true)
    (ty : Typed ds (n := 0) ds.types (.app .zero f x) A)
    (e : root ds (n := 0) (erase (.app .zero f x)) = some y) :
    ∃ m t, Steps ds (n := 0) (.app .zero f x) m ∧ Step ds (n := 0) m t ∧ erase t = y := by
  obtain ⟨_,h,_⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨r,c,xs,ys,matchCall,callEq,_⟩ := parts h
  obtain ⟨(z : .zero = r.scrut), (ef : erase f = applyArgs (head r.key.level) xs), _⟩ :=
    Term.app.inj callEq
  have vf := view_args r.key.level xs []
  rw [← ef,List.append_nil] at vf
  obtain ⟨us,source,grades⟩ := viewEraseInv vf
  have fs : f = applyArgs (head r.key.level) us := from_view source
  subst f
  rw [z] at ty
  obtain ⟨v,t,path,step⟩ := expose ok matchCall.elim (grades.trans matchCall.methods) ty
  rw [← z] at step
  refine ⟨_,_,path.map (Term.app .zero _) Step.appR,.root step,?_⟩
  exact Option.some.inj ((forwardRoot ok step).symm.trans e)

end Linea.Core.Runtime
