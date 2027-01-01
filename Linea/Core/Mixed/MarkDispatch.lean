import Linea.Core.Mixed.MarkReduction
import Linea.Core.Mixed.Roots
import Linea.Core.Mixed.LayerTypedMethods

/-! Lookup of data rules in a mixed table. -/
namespace Linea.Core.Mixed.Marked
variable {d : Nat} {ds : Library d} {D : Family d}

def Declared (ds : Library d) (D : Family d) : Prop :=
  ∃ i : Instance d, Block.data i ∈ ds ∧ i.family = D

theorem declaredResolve {id : InstanceId} (h : resolve (catalog ds) id = some D) :
    Declared ds D := by
  obtain ⟨i,found,e⟩ := Option.map_eq_some_iff.mp h
  refine ⟨i,?_,e⟩
  obtain ⟨blk,mem,eq⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some found)
  cases blk <;> cases eq
  exact mem

theorem Declared.family (h : Declared ds D) (ok : load ds = true) :
    lookup (program ds) D.key.level = none := by
  obtain ⟨_,mem,rfl⟩ := h
  exact family_rigid ok mem

theorem Declared.ctor (h : Declared ds D) (ok : load ds = true)
    {a : D.Ctor} (ha : a ∈ D.ctors) :
    lookup (program ds) a.key.level = none := by
  obtain ⟨i,mem,rfl⟩ := h
  apply rigid ok (k := a.key) (r := .ctor i.id) _ rfl
  exact List.mem_flatMap.mpr ⟨_,mem,.tail _ (List.mem_append_left _
    (List.mem_map.mpr ⟨_,ha,rfl⟩))⟩

theorem Declared.pick (h : Declared ds D) (ok : load ds = true)
    {a : D.Ctor} (ha : a ∈ D.ctors) : Dispatch.pick D a.key.level = some a := by
  obtain ⟨i,mem,rfl⟩ := h
  have order := block_order (ordered ok) mem
  simp only [Block.roles, List.map_cons, List.map_append, List.map_map, Function.comp_def,
    List.pairwise_cons, List.pairwise_append] at order
  exact find_unique_nat _ (order.2.1.imp fun h => Nat.ne_of_lt h) ha

theorem Declared.rule (h : Declared ds D) (ok : load ds = true)
    {a : Rule d} (ha : a ∈ D.rules) :
    lookup (program ds) a.key.level = some (dataCode a) := by
  obtain ⟨_,mem,rfl⟩ := h
  obtain ⟨_,hb,hit⟩ := compiled_block (generated ok) mem
  rw [compileBlock] at hb
  cases hb
  exact find_unique_nat _ (program_nodup ok) (hit _ (List.mem_map_of_mem ha))

end Linea.Core.Mixed.Marked
