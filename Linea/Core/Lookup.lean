import Linea.Core.Spine

/-! A loaded table gives every closed slot a type from exactly one block.
The two lookups used by dispatch recover the actual block and constructor. -/
namespace Linea.Core
namespace Dispatch
variable {d : Nat} {ds : Families d} {D E : Family d}

theorem owner (ok : ds.load = true) (hd : D ∈ ds) (he : E ∈ ds)
    {i : Nat} (p : i ∈ keys D) (r : i ∈ keys E) : D = E := by
  have nd := nodup ok
  clear ok
  induction ds with
  | nil => contradiction
  | cons F ds ih =>
    rw [List.flatMap_cons, List.nodup_append] at nd
    rcases List.mem_cons.mp hd with h|h <;> rcases List.mem_cons.mp he with u|u <;> subst_vars
    · rfl
    · exact (nd.2.2 _ p _ (List.mem_flatMap.mpr ⟨_,u,r⟩) rfl).elim
    · exact (nd.2.2 _ r _ (List.mem_flatMap.mpr ⟨_,h,p⟩) rfl).elim
    · exact ih h u nd.2.1

private theorem blockKeys (ok : ds.load = true) (hd : D ∈ ds) : (keys D).Nodup := by
  have nd := nodup ok
  clear ok
  induction ds with
  | nil => contradiction
  | cons F ds ih =>
    rw [List.flatMap_cons,List.nodup_append] at nd
    rcases List.mem_cons.mp hd with rfl|t
    · exact nd.1
    · exact ih t nd.2.1

private theorem uniqueRule {rs : List (Rule d)} (nd : (rs.map fun r => r.key.level.val).Nodup)
    {r s : Rule d} (hr : r ∈ rs) (hs : s ∈ rs) (eq : r.key.level = s.key.level) : r = s := by
  induction rs with
  | nil => contradiction
  | cons a rs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp hr with rfl|h <;> rcases List.mem_cons.mp hs with rfl|k
    · rfl
    · exact (nd.1 (List.mem_map.mpr ⟨_,k,congrArg Fin.val eq.symm⟩)).elim
    · exact (nd.1 (List.mem_map.mpr ⟨_,h,congrArg Fin.val eq⟩)).elim
    · exact ih nd.2 h k

theorem found (ok : ds.load = true) (hd : D ∈ ds) {r : Rule d} (hr : r ∈ D.rules) :
    find ds r.key.level = some r := by
  cases h : find ds r.key.level with
  | none => exact (find_none.mp h D hd r hr (Nat.beq_refl _)).elim
  | some s =>
    obtain ⟨E,he,hs⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some h)
    have eq := (selected h).2.1
    have same := owner ok he hd (i := r.key.level.val)
      (by rw [layout,← eq]; exact List.mem_append_right _ (List.mem_map_of_mem hs))
      (by rw [layout]; exact List.mem_append_right _ (List.mem_map_of_mem hr))
    subst E
    have u := blockKeys ok hd
    rw [layout,List.nodup_append] at u
    exact congrArg some (uniqueRule u.2.1 hs hr eq)

theorem picked (ok : ds.load = true) (hd : D ∈ ds) {c : D.Ctor} (hc : c ∈ D.ctors) :
    pick D c.key.level = some c := by
  have u := blockKeys ok hd
  rw [layout,List.nodup_append,List.nodup_cons] at u
  have h := u.1.2
  clear u
  unfold pick
  generalize D.ctors = cs at *
  induction cs with
  | nil => contradiction
  | cons a cs ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rw [List.find?_cons]
    rcases List.mem_cons.mp hc with rfl|t
    · rw [show (c.key.level.val == c.key.level.val) = true from Nat.beq_refl _]
    · have ne : ¬ (a.key.level.val == c.key.level.val) = true :=
        fun e => h.1 (List.mem_map.mpr ⟨_,t,(Nat.eq_of_beq_eq_true e).symm⟩)
      rw [Bool.eq_false_iff.mpr ne]
      exact ih t h.2

end Dispatch

theorem Families.covers {d : Nat} {ds : Families d} (ok : ds.load = true) (i : Fin d) :
    ∃ (key : Key d) (U : Term d), (key,U) ∈ ds.entries ∧ i = Slot.decl (n := 0) key.level := by
  have m : i.rev.val ∈ ds.entries.map (fun e => e.1.level.val) := by
    rw [(Families.layout ok).1]
    exact List.mem_range.mpr i.rev.isLt
  obtain ⟨⟨key,U⟩,mem,h⟩ := List.mem_map.mp m
  refine ⟨key,U,mem,?_⟩
  have eq : key.level = i.rev := Fin.ext h
  rw [eq]
  apply Fin.ext
  simp only [Slot.decl,Fin.rev]
  omega

end Linea.Core
