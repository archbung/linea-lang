import Linea.Core.Mixed.MarkLayerMethods
import Linea.Core.Mixed.MarkLayerLaws
import Linea.Core.Mixed.MarkFieldsAction

/-! Computability of the emitted layer elimination, at an arbitrary
candidate on the marked successors. The ordinary source and target
interpretations are needed only at their own formed input spines. -/
namespace Linea.Core.Mixed.Marked
open Dispatch (Args applyArgs many parameters head pick ctorGrades)
variable {d k n u v : Nat} {ds : Library d} {b : Bool} {D T : Family d} {L : Layer d k}
  {M : Ordinary (program ds)} {I : Indices d n} {X : FamilyAt d n}
  {s : Subst (d+k) (d+n)} {S R f g x y : Term (d+n)}

private def selectArgs (L : Layer d k) (s : Subst (d+k) (d+n)) : Args (d+n) :=
  match L.selector with
  | none => []
  | some i => [(.zero,i.subst s)]

private theorem selectedSN (h : LayerForm M I b L D s S) :
    ∀ z ∈ selectArgs L s, StronglyNormalizing (program ds) z.2 := by
  have sn := M.sn h.form
  unfold Layer.apply at sn
  unfold selectArgs
  cases e : L.selector with
  | none => simp
  | some i =>
    rw [e] at sn
    intro z hz
    cases List.mem_singleton.mp hz
    exact sn.right

private theorem branch (ok : load ds = true) (pair : Layer.Match L.carrier D T)
    (hs : LayerForm M I b L D s S) (ht : LayerForm M I b L T s R)
    (good : Good (program ds) I X) (cb : Callback M I S g X)
    (hx : layer M (full M S) b L D s S x)
    {i : Nat} {a : D.Ctor} {t : T.Ctor} {ys : Args (d+n)}
    (ha : D.ctors[i]? = some a) (tt : T.ctors[i]? = some t)
    {row : ResponseRow d D.index.isSome b D.arity} (hm : mark b L.carrier D a = some row)
    (hit : pick D a.key.level = some a) (grades : ys.map Prod.fst = ctorGrades D a)
    (path : Steps (program ds) x (applyArgs (head a.key.level) ys)) :
    layer M X b L T s R (applyArgs (rowAction row (parameters D.arity (L.actuals s S)) S g
      (applyArgs t.key.term (L.actuals s R))) (ys.drop D.arity)) := by
  have src := hx.2 a ys hit grades path row hm
  obtain ⟨i,conv⟩ := rowAt_end src
  have payload := rowAt_transport src (recoverHead ok hs i conv) (.refl _)
  obtain ⟨_,_,markRow⟩ := Option.bind_eq_some_iff.mp hm
  have form := hs.rows a (List.mem_of_getElem? ha) row hm
  have sn : HeadSN (program ds) (applyArgs t.key.term (L.actuals s R)) :=
    ht.headSN (key := t.key) (ht.loaded.ctor ok (List.mem_of_getElem? tt))
  exact rowAction_act markRow (Layer.actual_pair hs.len hs.bound s S R).1 form good cb sn
    payload (transferSelector (T := T) (R := R) ok hs) (layerCandidate ok ht X)
    (fun _ h _ sy => pairedIntro ok ht good pair ha tt hm h sy)

private theorem finish (ok : load ds = true) (align : aligned b L.carrier D T v u = true)
    (hs : LayerForm M I b L D s S) (ht : LayerForm M I b L T s R)
    (good : Good (program ds) I X) (cb : Callback M I S g X)
    (hx : layer M (full M S) b L D s S x)
    {slot : Key d × ElimMode} (mem : Rule.mk D slot ∈ D.rules) (grade : slot.2.grade = .one)
    {mot : Term (d+n)} (sm : StronglyNormalizing (program ds) mot)
    (methods : methodActions b L.carrier D T (parameters D.arity (L.actuals s S))
      (L.actuals s R) S g D.ctors T.ctors
      (.app .zero (applyArgs slot.1.term (L.actuals s S)) mot) = some f) :
    layer M X b L T s R (.app .one (applyArgs f (selectArgs L s)) x) := by
  obtain ⟨ms,len,rfl,atM⟩ := methodList methods
  let pre := L.actuals s S ++ [(Grade.zero,mot)]
  have e : Term.app .zero (applyArgs slot.1.term (L.actuals s S)) mot =
      applyArgs slot.1.term pre := by rw [show pre = L.actuals s S ++ _ from rfl,Dispatch.append]; rfl
  rw [e]
  refine dispatchData (D := D) (slot := slot) (hs.loaded.rule ok mem) grade
    (Layer.linear_grade align) ?_ ?_ len ?_ ?_ ?_ (selectedSN hs) hx.1 (layerCandidate ok ht X) ?_
  · intro a ha
    obtain ⟨row,hm⟩ := hs.marks a ha
    obtain ⟨_,_,hm⟩ := Option.bind_eq_some_iff.mp hm
    exact marked_nonrecursive hm
  · unfold pre
    rw [List.map_append,hs.actualGrades,List.replicate_succ']
    rfl
  · rw [← hs.sel]
    unfold selectArgs
    cases L.selector <;> rfl
  · intro z hz
    rcases List.mem_append.mp hz with h|h
    · exact (snSpine hs.head).2 _ h
    · cases List.mem_singleton.mp h; exact sm
  · intro m hm
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hm
    obtain ⟨a,t,row,ha,tt,mk,rfl⟩ := atM i m hi
    exact rowAction_sn (hs.rows a (List.mem_of_getElem? ha) row mk) good cb
      (ht.headSN (key := t.key) (ht.loaded.ctor ok (List.mem_of_getElem? tt)))
  · intro i a m ys ha hm hit grades path
    obtain ⟨a',t,row,ha',tt,mk,rfl⟩ := atM i m hm
    rw [ha] at ha'
    cases ha'
    exact branch ok (Layer.matching align) hs ht good cb hx ha tt mk hit grades path

/-- Map the actual offer by the rule selected in the loaded table.
Only a reachable complete source constructor incurs a branch test.
The motive, selector and every branch normalize even on a neutral input. -/
theorem layerAction_act (ok : load ds = true)
    (src : resolve (catalog ds) (L.source v) = some D)
    (dst : resolve (catalog ds) L.target = some T)
    (align : aligned b L.carrier D T v u = true)
    (hs : LayerForm M I b L D s S) (ht : LayerForm M I b L T s R)
    (good : Good (program ds) I X) (cb : Callback M I S g X)
    (hx : M.Comp x (L.apply D s S))
    (ha : layerAction b (catalog ds) v L s S R g x = some y) :
    layer M X b L T s R y := by
  unfold layerAction at ha
  obtain ⟨_,src',ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨_,dst',ha⟩ := Option.bind_eq_some_iff.mp ha
  rw [src] at src'
  rw [dst] at dst'
  cases src'
  cases dst'
  obtain ⟨r,mode,ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨f,methods,out⟩ := Option.bind_eq_some_iff.mp ha
  cases out
  have mem : r ∈ D.rules := List.mem_of_find?_eq_some mode
  have modeOK := List.find?_some mode
  have grade : r.scrut = .one := eq_of_beq (Bool.and_eq_true_iff.mp modeOK).1
  have owner := D.owns mem
  obtain ⟨F,slot⟩ := r
  change F = D at owner
  subst F
  have done := finish (f := f) ok align hs ht good cb ((layerFull hs).mpr hx)
    mem grade (motiveSN ok hs ht) (by
      cases eq : D.index <;> rw [eq] at methods <;> exact methods)
  unfold selectArgs at done
  cases eq : L.selector <;> rw [eq] at done <;> exact done

end Linea.Core.Mixed.Marked
