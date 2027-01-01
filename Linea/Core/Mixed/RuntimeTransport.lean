import Linea.Core.Mixed.TotalEvaluation
import Linea.Core.Mixed.ErasedRoot

/-! Recover an erased scrutiny outside binders. A closed scrutinee can
be reduced to a constructor even when it is a deferred computation.
This argument does not apply to a neutral proof under a lambda. -/
namespace Linea.Core.Mixed.Runtime
open Dispatch (Args applyArgs head view_args from_view elimGrades)
open Linea.Core.Runtime (erase viewEraseInv)
open Core.Canonical (Shape eliminator)

variable {d : Nat} {ds : Library d} {f x y A : Term d}

/-- Follow the principal type through parameters, motive, methods and
optional index. The next operand must belong to the declared family. -/
private theorem scrutinee {D : Family d} {xs : Args d}
    (w : Ready ds (n := 0) (types ds)) (pr : Principal ds (n := 0) (types ds) f A)
    (sh : Shape (n := 0) (.scrut D) (xs.map Prod.fst) A)
    (h : Has ds (n := 0) (types ds) (.app D.scrut (applyArgs f xs) x)) :
    ∃ us : Args d, Typed ds (n := 0) (types ds) x (applyArgs (head D.key.level) us) := by
  induction xs generalizing f A with
  | nil =>
    cases sh with
    | scrut => exact ⟨_, (pr.advance w h).1⟩
  | cons p xs ih =>
    obtain ⟨q,t⟩ := p
    cases sh with
    | more k =>
      change Has ds (n := 0) (types ds) (.app D.scrut (applyArgs (.app q f t) xs) x) at h
      exact ih (pr.advance w h.fn.head).2 (k.sub (Subst.preserves_instantiate (n := 0) t)) h

private theorem expose {a : Instance d} {r : Rule d} {xs : Args d}
    (ok : admit ds = true) (ha : Block.data a ∈ ds) (hr : r ∈ a.family.rules)
    (grades : xs.map Prod.fst = elimGrades r.owner)
    (ty : Typed ds (n := 0) (types ds) (.app r.scrut (applyArgs (head r.key.level) xs) x) A) :
    ∃ v t, Steps (program ds) (n := 0) x v ∧
      Mixed.step (program ds) (n := 0) (.app r.scrut (applyArgs (head r.key.level) xs) v) = some t := by
  have load := loaded ok
  have w := Ready.ofValid (ds := ds) (l := .empty) trivial load
  have row : types ds (Slot.decl (n := 0) r.key.level) = r.scheme.eliminatorType := by
    apply entry (ordered load) (key := r.key)
    exact List.mem_flatMap.mpr ⟨_,ha,List.mem_append_right _ (List.mem_map_of_mem hr)⟩
  have pr : Principal ds (n := 0) (types ds) (head r.key.level) r.scheme.eliminatorType := by
    rw [← row]
    exact ⟨.var,fun h => h.var_inv⟩
  obtain ⟨us,hx⟩ := scrutinee (D := r.scheme) (xs := xs) w pr
    (by rw [grades]; exact eliminator _) ⟨_,ty⟩
  have hd : Marked.Declared ds r.owner := ⟨a,ha,(a.family.owns hr).symm⟩
  change Typed ds (n := 0) (types ds) x (applyArgs r.owner.key.term us) at hx
  rw [a.family.owns hr] at hx
  obtain ⟨v,path,_,val,_⟩ := closedData ok ha hx
  rw [← a.family.owns hr] at val
  obtain ⟨c,hc,ys,rfl,hy⟩ := val
  have arm : select (dataCode r) c.key.level = some (dataArm r c) := by
    rw [select_dataCode,hd.pick load hc]
    rfl
  have m : Match (program ds) (n := 0) (dataCode r) (dataArm r c) xs ys :=
    ⟨hd.rule load (by rw [a.family.owns hr]; exact hr),arm,grades,hy⟩
  exact ⟨_,_,path,m.step⟩

/-- Observer grades are live, so only a data rule can be selected by
an erased application. -/
theorem erasedData {r : Code d} (ok : load ds = true)
    (sel : lookup (program ds) r.key = some r) (zero : .zero = r.grade) :
    ∃ (a : Instance d) (u : Rule d), Block.data a ∈ ds ∧ u ∈ a.family.rules ∧ r = dataCode u := by
  obtain ⟨b,hb,rs,hr,mem⟩ := compiled_from (generated ok) (List.mem_of_find?_eq_some sel)
  cases b with
  | data a =>
    rw [compileBlock] at hr
    cases hr
    obtain ⟨rule,hu,rfl⟩ := List.mem_map.mp mem
    exact ⟨a,rule,hb,hu,rfl⟩
  | codata B =>
    rw [compileBlock] at hr
    have hit := List.mem_map_of_mem (f := some) mem
    rw [mapM_keys _ some (fun _ _ eq => eq.symm) hr] at hit
    obtain ⟨p,hp,compiled⟩ := List.mem_map.mp hit
    unfold compileMethod at compiled
    obtain ⟨arms,_,eq⟩ := Option.bind_eq_some_iff.mp compiled
    cases eq
    have formed := (receiver_formed ok hb).1
    simp only [receiverOK,Bool.and_eq_true,List.all_eq_true] at formed
    have h := (formed.2 _ (List.fst_mem_of_mem_zipIdx hp)).1
    change Grade.zero = p.1.grade at zero
    rw [← zero] at h
    contradiction

/-- An erased root contraction on a closed typed call lifts to a nonempty
source path. Preparatory steps occur inside the erased argument alone. -/
theorem erasedRootLift (ok : admit ds = true)
    (ty : Typed ds (n := 0) (types ds) (.app .zero f x) A)
    (e : root ds (n := 0) (erase (.app .zero f x)) = some y) :
    ∃ m t, Steps (program ds) (n := 0) (.app .zero f x) m ∧
      Step (program ds) (n := 0) m t ∧ erase t = y := by
  obtain ⟨_,h,_⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨r,c,xs,ys,matchCall,callEq,_⟩ := parts h
  obtain ⟨(z : .zero = r.grade), (ef : erase f = applyArgs (head r.key) xs), _⟩ :=
    Term.app.inj callEq
  obtain ⟨a,u,ha,hu,rfl⟩ := erasedData (loaded ok) matchCall.elim z
  rw [dataCode_key] at ef
  have vf := view_args u.key.level xs []
  rw [← ef,List.append_nil] at vf
  obtain ⟨us,source,grades⟩ := viewEraseInv vf
  have fs : f = applyArgs (head u.key.level) us := from_view source
  subst f
  change Grade.zero = u.scrut at z
  rw [z] at ty
  obtain ⟨v,t,path,step⟩ := expose ok ha hu (grades.trans matchCall.methods) ty
  rw [← z] at step
  refine ⟨_,_,path.map (Term.app .zero _) Step.appR,.root step,?_⟩
  exact Option.some.inj ((forwardRoot ok step).symm.trans e)

end Linea.Core.Mixed.Runtime
