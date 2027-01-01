import Linea.Core.Mixed.DataTyped
import Linea.Core.Mixed.ObserveTyped

/-! Invert the compiled block at an actual dispatch. Only the shape
and grades come from the matcher. The types of all arguments come
from typing the entire redex, including the observer application. -/
namespace Linea.Core.Mixed
variable {d n : Nat} {ds : Library d} {Γ : Context (d+n)} {x y A : Term (d+n)}

theorem Ready.root (w : Ready ds Γ) (h : Typed ds Γ x A)
    (e : step (program ds) x = some y) : Typed ds Γ y A := by
  obtain ⟨r,c,xs,ys,m,rfl,rfl⟩ := parts e
  obtain ⟨b,hb,rs,hr,mem⟩ := compiled_from (generated w.load) (List.mem_of_find?_eq_some m.elim)
  cases b with
  | data a =>
    rw [compileBlock] at hr
    cases hr
    obtain ⟨rule,hu,rfl⟩ := List.mem_map.mp mem
    have arm : c ∈ rule.owner.ctors.map (dataArm rule) := List.mem_of_find?_eq_some m.ctor
    obtain ⟨ctor,hc,rfl⟩ := List.mem_map.mp arm
    rw [run_dataArm rule ctor xs ys m.methods m.fields]
    exact w.dataTyped hb hu hc m.methods m.fields h
  | codata B =>
    rw [compileBlock] at hr
    have hit := List.mem_map_of_mem (f := some) mem
    rw [mapM_keys _ some (fun _ _ eq => eq.symm) hr] at hit
    obtain ⟨p,hp,compiled⟩ := List.mem_map.mp hit
    have props : r.key = p.1.key.level ∧ r.grade = p.1.grade ∧ r.grades = observerGrades B := by
      unfold compileMethod at compiled
      obtain ⟨arms,_,eq⟩ := Option.bind_eq_some_iff.mp compiled
      cases eq
      exact ⟨rfl,rfl,rfl⟩
    have hx := m.methods.trans props.2.2
    rw [call, props.1, props.2.1] at h
    rcases observe_method compiled m with ⟨rfl,_⟩ | ⟨i,t,hi,ht,rfl,_⟩
    · rw [run_rollArm B p.2 xs ys hx m.fields]
      exact w.rollTyped hb hp hx m.fields h
    · rw [run_introArm B p.2 i t xs ys hx m.fields]
      exact w.introTyped hb hp hi hx m.fields ht h

/-- All compatible paths in valid open contexts, including reductions
inside binder annotations and inside erased arguments. -/
theorem preserve (ok : load ds = true) {l : Locals d n}
    (v : l.Valid (signature ds) (Conv (program ds)))
    (h : Typed ds (l.context (signature ds)) x A) (e : Steps (program ds) x y) :
    Typed ds (l.context (signature ds)) y A := by
  have w := Ready.ofValid v ok
  induction e with
  | nil => exact h
  | snoc _ s ih => exact w.preserve (fun z => z.root) ih s

end Linea.Core.Mixed
