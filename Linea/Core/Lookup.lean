import Linea.Core.Spine

/-! A loaded table gives every closed slot a type from exactly one block.
The two lookups used by dispatch recover the actual block and constructor. -/
namespace Linea.Core
namespace Dispatch
variable {d : Nat} {ds : Library d} {D E : Family d}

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

theorem found (ok : ds.load = true) (hd : D ∈ ds) : find ds D.elim.level = some D := by
  unfold find
  cases h : ds.find? (fun B => B.elim.level.val == D.elim.level.val) with
  | none => exact (List.find?_eq_none.mp h D hd (Nat.beq_refl _)).elim
  | some E =>
    have beq := List.find?_some h
    have eq : E.elim.level.val = D.elim.level.val := Nat.eq_of_beq_eq_true beq
    exact congrArg some (owner ok (List.mem_of_find?_eq_some h) hd (i := D.elim.level.val)
      (by simp [layout,eq]) (by simp [layout]))

theorem picked (ok : ds.load = true) (hd : D ∈ ds) {c : D.Ctor} (hc : c ∈ D.ctors) :
    pick D c.key.level = some c := by
  have nd := nodup ok
  have u : (keys D).Nodup := by
    clear ok
    induction ds with
    | nil => contradiction
    | cons F ds ih =>
      rw [List.flatMap_cons,List.nodup_append] at nd
      rcases List.mem_cons.mp hd with rfl|t
      · exact nd.1
      · exact ih t nd.2.1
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

theorem Library.covers {d : Nat} {ds : Library d} (ok : ds.load = true) (i : Fin d) :
    ∃ (key : Key d) (U : Term d), (key,U) ∈ ds.entries ∧ i = Slot.decl (n := 0) key.level := by
  have m : i.rev.val ∈ ds.entries.map (fun e => e.1.level.val) := by
    rw [(Library.layout ok).1]
    exact List.mem_range.mpr i.rev.isLt
  obtain ⟨⟨key,U⟩,mem,h⟩ := List.mem_map.mp m
  refine ⟨key,U,mem,?_⟩
  have eq : key.level = i.rev := Fin.ext h
  rw [eq]
  apply Fin.ext
  simp only [Slot.decl,Fin.rev]
  omega

end Linea.Core
