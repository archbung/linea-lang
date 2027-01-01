import Linea.Core.Mixed.RealSorted
import Linea.Core.Mixed.Graph
import Linea.Core.Semantics.Declarations

/-! Interpret data in a mixed table. A data slot can mention earlier
receivers. Its literal derivation and earlier support suffice for the
same smallness argument as in a library consisting entirely of data. -/
namespace Linea.Core.Mixed.Real
open Semantics GraphBase GraphCode GraphBuild Operations
open Domain (Val)
variable {d : Nat} {ds : Library d} {codes g : Val d} {a : Instance d}

def world (ds : Library d) (codes : Val d) : Val d :=
  Slot.split (n := 0) Fin.elim0 (Graph.globals ds codes)

theorem pinned : Graph.Pinned (n := 0) ds codes (world ds codes) :=
  fun j => Slot.split_decl _ _ j

def DataCodes (ds : Library d) (g : Val d) :=
  ∀ a ∈ catalog ds, g (Slot.decl (n := 0) a.family.key.level) = interp a.family g

theorem data_mem (m : a ∈ catalog ds) : Block.data a ∈ ds := by
  obtain ⟨b,hb,eq⟩ := List.mem_filterMap.mp m
  cases b <;> cases eq
  exact hb

theorem data_admitted (ok : admit ds = true) (m : a ∈ catalog ds) :
    a.family.annotations = true ∧ a.family.small (types ds) = true := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ (data_mem m)
  simp only [admissible,Bool.and_eq_true] at h
  exact ⟨h.1.1.1,h.1.2⟩

theorem body_level (ok : admit ds = true) (m : a ∈ catalog ds)
    {c : a.family.Ctor} (mc : c ∈ a.family.ctors) :
    Literal.Derives d (a.family.params.context (types ds)) (a.family.constructorBody c)
      (.univ a.family.universeLevel) :=
  Literal.derives (of_decide_eq_true (List.all_eq_true.mp (data_admitted ok m).2 _ mc))

theorem independent (ok : admit ds = true) (m : a ∈ catalog ds)
    {c : a.family.Ctor} (mc : c ∈ a.family.ctors) :
    c.fields.independent (allowed (fun j => j.val < a.family.key.level.val)) :=
  Fields.independent_of_literal (fun i => (sorted_entry (loaded ok) i).1)
    (data_admitted ok m).1 mc (body_level ok m mc)

theorem small (ok : admit ds = true) (m : a ∈ catalog ds)
    (p : Prior (types ds) g a.family.key.level) {v : Val (d+a.family.arity)}
    (fit : Fits g a.family.params v) : Small a.family.universeLevel a.family.ctors v :=
  fun _ mc => GraphTypes.fields (body_level ok m mc) (Nat.le_refl _) (independent ok m mc)
    (GraphTypes.opened p fit)

theorem positions (ok : load ds = true) (m : a ∈ catalog ds)
    (c : a.family.Ctor) (j : Nat) (h : a.family.ctors[j]? = some c) : pos a.family c = j := by
  have nd : (a.family.ctors.map (fun z => z.key.level.val)).Nodup := by
    have t := (block_order (ordered ok) (data_mem m)).imp (fun lt => Nat.ne_of_lt lt)
    simp only [Block.roles,List.map_cons,List.map_append,List.map_map,Function.comp_def,
      List.pairwise_cons,List.pairwise_append] at t
    exact t.2.1
  obtain ⟨hj,eq⟩ := List.getElem?_eq_some_iff.mp h
  -- Keep the tag lookup independent of the default equality instance.
  letI : LawfulBEq Nat := { rfl := Nat.beq_refl _, eq_of_beq := Nat.eq_of_beq_eq_true }
  have tag := nd.idxOf_getElem j (by rw [List.length_map]; exact hj)
  rw [List.getElem_map,eq,List.idxOf,List.findIdx_map] at tag
  exact tag

end Linea.Core.Mixed.Real
