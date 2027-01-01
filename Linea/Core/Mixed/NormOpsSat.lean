import Linea.Core.Mixed.MarkDispatchSat
import Linea.Core.Mixed.Marked
import Linea.Core.Mixed.Roots

/-! Observation at a complete receiver. A reduction in a producer's spine
can be replayed in every copy of the argument in the generated result. -/
namespace Linea.Core.Mixed.Marked
open Dispatch (Args head applyArgs)
variable {d n : Nat} {ds : Library d} {B : Receiver d} {I : Intro d}
  {xs ys : Args (d+n)} {X : Pred (d+n)} {x : Term (d+n)}
  {a : Method d B.index.isSome (depth B.arity B.index.isSome)}

theorem rollRigid (ok : load ds = true) (hb : Block.codata B ∈ ds) :
    lookup (program ds) B.roll.level = none :=
  rigid ok (r := .roll B.id) (List.mem_flatMap.mpr ⟨_,hb,List.mem_cons_of_mem _
    (List.mem_append_right _ List.mem_cons_self)⟩) rfl

theorem introRigid (ok : load ds = true) (hb : Block.codata B ∈ ds) (hi : I ∈ B.intros) :
    lookup (program ds) I.key.level = none :=
  rigid ok (r := .intro B.id I.level) (List.mem_flatMap.mpr ⟨_,hb,List.mem_cons_of_mem _
    (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,hi,rfl⟩)))⟩) rfl

theorem observeSat (ok : load ds = true) (hb : Block.codata B ∈ ds) (ha : a ∈ B.methods)
    (hx : xs.map Prod.fst = observerGrades B)
    (sn : ∀ z ∈ xs, StronglyNormalizing (program ds) z.2)
    (sw : StronglyNormalizing (program ds) x) (cx : Candidate (program ds) X)
    (roots : ∀ y, Steps (program ds) x y → ∀ z,
      step (program ds) (.app a.grade (applyArgs a.key.term xs) y) = some z → X z) :
    X (.app a.grade (applyArgs a.key.term xs) x) := by
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ha
  have mem : (a,j) ∈ B.methods.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hj
  obtain ⟨r,_,hd,key,grade,grades,_⟩ := lookup_method ok hb mem
  change r.key = a.key.level at key
  change r.grade = a.grade at grade
  rw [← key] at hd
  rw [← grade, Key.term, ← key]
  have he := hx.trans grades.symm
  refine saturated hd (by simpa using congrArg List.length he) sn sw cx ?_
  intro arm ys hit fields path
  apply roots _ path
  have h : Match (program ds) r arm xs ys := ⟨hd,hit,he,fields⟩
  have e := h.step
  rw [call,grade,key] at e
  exact e

private theorem producerPath {j : Fin d} {y : Term (d+n)}
    (miss : lookup (program ds) j = none) (path : Steps (program ds) (applyArgs (head j) ys) y) :
    ∃ vs, y = applyArgs (head j) vs ∧ ys.map Prod.fst = vs.map Prod.fst ∧
      ∀ arm : Arm d, Steps (program ds) (arm.run xs ys) (arm.run xs vs) := by
  induction path with
  | nil => exact ⟨_,rfl,rfl,fun _ => .nil⟩
  | snoc _ e ih =>
    obtain ⟨us,rfl,grades,h⟩ := ih
    obtain ⟨vs,rfl,p⟩ := (step_par e).spine_inv (by
      intro zs _ z step
      obtain ⟨_,hit,_⟩ := step_head step
      rw [miss] at hit
      contradiction)
    have fixed : ArgsRel (Par (program ds)) xs xs := by
      clear h
      induction xs with
      | nil => exact .nil
      | cons x _ ih => exact .cons (.refl x.2) ih
    have same : ∀ {us vs : Args (d+n)}, ArgsRel (Par (program ds)) us vs →
        us.map Prod.fst = vs.map Prod.fst := by
      intro us vs rel
      induction rel <;> simp_all only [List.map_cons,List.map_nil]
    exact ⟨_,rfl,grades.trans (same p), fun arm =>
      (h arm).trans (arm.run_par fixed p).steps⟩

/-- Test the original producer at the actual method. Arbitrary steps in
the producer and arbitrary erased arguments on the observer are allowed. -/
theorem producerSat {key : Key d} {y z : Term (d+n)}
    (ok : load ds = true) (hb : Block.codata B ∈ ds) (ha : a ∈ B.methods)
    (miss : lookup (program ds) key.level = none) (cx : Candidate (program ds) X)
    (path : Steps (program ds) (applyArgs key.term ys) y)
    (step : step (program ds) (.app a.grade (applyArgs a.key.term xs) y) = some z)
    (test : ∀ j, (a,j) ∈ B.methods.zipIdx → xs.map Prod.fst = observerGrades B →
      ∃ u, Mixed.step (program ds) (.app a.grade (applyArgs a.key.term xs)
        (applyArgs key.term ys)) = some u ∧ X u) : X z := by
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ha
  have mem : (a,j) ∈ B.methods.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hj
  obtain ⟨r,_,hd,_,_,grades,_⟩ := lookup_method ok hb mem
  obtain ⟨vs,rfl,eq,follow⟩ := producerPath (xs := xs) miss path
  change lookup (program ds) a.key.level = some r at hd
  simp only [Mixed.step,Key.term,Dispatch.view_args,List.append_nil,hd,fire] at step
  split at step <;> try contradiction
  rename_i arm hit
  split at step <;> try contradiction
  rename_i matched
  cases step
  obtain ⟨u,root,h⟩ := test j mem (matched.2.1.trans grades)
  simp only [Mixed.step,Key.term,Dispatch.view_args,List.append_nil,hd,fire,hit,eq,
    ite_eq_left matched] at root
  cases root
  exact cx.down h (follow arm)

end Linea.Core.Mixed.Marked
