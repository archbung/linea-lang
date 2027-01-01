import Linea.Core.Semantics.Stability
import Linea.Core.Mixed.Graph
import Linea.Core.Mixed.ArmScope

/-! Changing the supplied type codes at later levels cannot change an
earlier operation. An introduction can refer to itself, so compare
the packed tables at each stage before passing to the limit. -/
namespace Linea.Core.Mixed.Real
open Semantics Domain Operations
variable {d : Nat} {ds : Library d} {A C : Val d} {l : Nat} {w v : D}

private theorem introduce_eq (ok : load ds = true)
    (hw : ∀ j : Fin d, j.val < l → Graph.project j.val w = Graph.project j.val v)
    {B : Receiver d} (hb : Block.codata B ∈ ds) {i : Intro d} (hi : i ∈ B.intros)
    (lt : i.key.level.val < l) :
    Graph.introduce (program ds) B i w = Graph.introduce (program ds) B i v := by
  unfold Graph.introduce
  apply congrArg (bundle _)
  funext args
  unfold Graph.results
  apply congrArg Graph.store
  apply congrArg pack
  apply List.map_congr_left
  intro m hm
  rw [← List.zipIdx_map_fst 0 B.methods] at hm
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
  obtain ⟨r,_,hr,_,_,_,_,arms⟩ := lookup_method ok hb hp
  obtain ⟨t,ht,ha⟩ := arms i hi
  simp only [Graph.response,hr,Option.bind_some,ha]
  apply GraphStable.termEq (introArm_scope ok hb hp hi ht)
  intro j hj
  cases j using Slot.cases (d := d) (n := (introArm B p.2 i t).arity) with
  | l k => rw [Graph.environment,Graph.environment,Slot.split_loc,Slot.split_loc]
  | g k =>
    rw [allowed,Slot.split_decl] at hj
    rw [Graph.environment,Graph.environment,Slot.split_decl,Slot.split_decl]
    exact hw k (Nat.lt_of_lt_of_le hj lt)

private theorem op_eq (ok : load ds = true)
    (h : ∀ b ∈ ds, (Graph.typeLevel b).val < l → A (Graph.typeLevel b) = C (Graph.typeLevel b))
    (hw : ∀ j : Fin d, j.val < l → Graph.project j.val w = Graph.project j.val v)
    {s : Nat × Graph.Op d} (hs : s ∈ Graph.slots ds) (lt : s.1 < l) : s.2 A w = s.2 C v := by
  obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp hs
  cases b with
  | data a =>
    rw [Graph.block,List.mem_cons,List.mem_append] at hm
    rcases hm with rfl | hc | hr
    · exact h _ hb lt
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
      rfl
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
      rfl
  | codata B =>
    rw [Graph.block,List.mem_cons,List.mem_append,List.mem_cons] at hm
    rcases hm with rfl | hm | rfl | hi
    · exact h _ hb lt
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm
      rfl
    · rfl
    · obtain ⟨i,hmem,rfl⟩ := List.mem_map.mp hi
      exact introduce_eq ok hw hb hmem lt

private theorem stages_eq (ok : load ds = true)
    (h : ∀ b ∈ ds, (Graph.typeLevel b).val < l → A (Graph.typeLevel b) = C (Graph.typeLevel b))
    (n : Nat) : ∀ i : Fin d, i.val < l →
      Graph.project i.val (Graph.stage (Graph.update ds A) n) =
      Graph.project i.val (Graph.stage (Graph.update ds C) n) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro i hi
    have key := congrArg (fun xs => xs[i.val]?) (Graph.levels ok)
    simp only [List.getElem?_map,List.getElem?_eq_getElem
      (show i.val < (List.range d).length by rw [List.length_range]; exact i.isLt),
      List.getElem_range] at key
    obtain ⟨s,hs,eq⟩ := Option.map_eq_some_iff.mp key
    rw [Graph.stage,Graph.stage,Graph.update,Graph.update]
    refine (Graph.project_pack (by rw [List.getElem?_map,hs]; rfl)).trans ?_
    refine Eq.trans ?_ (Graph.project_pack (by rw [List.getElem?_map,hs]; rfl)).symm
    exact op_eq ok h ih (List.mem_of_getElem? hs) (eq.symm ▸ hi)

theorem globals_eq (ok : load ds = true) {A C : Val d} {l : Nat}
    (h : ∀ b ∈ ds, (Graph.typeLevel b).val < l → A (Graph.typeLevel b) = C (Graph.typeLevel b)) :
    ∀ i : Fin d, i.val < l → Graph.globals ds A i = Graph.globals ds C i := by
  intro i hi
  funext t
  apply propext
  rw [Graph.globals,Graph.globals,Graph.project_limit,Graph.project_limit]
  exact exists_congr fun n => iff_of_eq (congrFun (stages_eq ok h n i hi) t)

end Linea.Core.Mixed.Real
