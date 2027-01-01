import Linea.Core.Mixed.NormFormationParams
import Linea.Core.Mixed.GraphPrefix

/-! The type of a slot may refer to all preceding entries. To interpret
the block itself we retain only the entries before its type declaration. -/
namespace Linea.Core.Mixed.Marked
variable {d : Nat} {ds : Library d}

private theorem firstLevel (ok : load ds = true) {b : Block d} (hb : b ∈ ds)
    {k : Key d} {T : Term d} (row : (k,T) ∈ b.entries (catalog ds)) :
    (Graph.typeLevel b).val ≤ k.level.val := by
  have order := block_order (ordered ok) hb
  have keys := congrArg (List.map (fun k => k.level.val)) (Block.roles_keys (catalog ds) b)
  simp only [List.map_map, Function.comp_def] at keys
  rw [keys] at order
  have lower {x y : Nat} {xs : List Nat} (ord : (x :: xs).Pairwise (· < ·))
      (mem : y ∈ x :: xs) : x ≤ y := by
    rcases List.mem_cons.mp mem with rfl | h
    · exact Nat.le_refl _
    · exact Nat.le_of_lt ((List.pairwise_cons.mp ord).1 _ h)
  have hit : k.level.val ∈ (b.entries (catalog ds)).map (fun e => e.1.level.val) :=
    List.mem_map_of_mem row
  cases b <;> exact lower order hit

theorem declarationsByBlock (M : Atoms ds)
    (act : ∀ b ∈ ds, ∀ k A, (k,A) ∈ b.entries (catalog ds) →
      Prior M (Graph.typeLevel b) → (∃ P, Top M (n := 0) A P) →
      Comp M (n := 0) k.term A) : Declarations M := by
  apply declarationsByLevel
  intro i prior j formed
  have ok := ordered M.load
  have hit : i.rev.val ∈ (entries ds).map (fun e => e.1.level.val) := by
    rw [(layout ok).1]
    exact List.mem_range.mpr i.rev.isLt
  obtain ⟨⟨k,A⟩,mem,eq⟩ := List.mem_map.mp hit
  have he : Slot.decl (n := 0) k.level = i := by
    have h : k.level = i.rev := Fin.ext eq
    rw [h]
    apply Fin.ext
    simp only [Slot.decl,Fin.rev]
    omega
  subst i
  have atKey : types ds (Slot.decl (n := 0) k.level) = A := entry ok mem
  rw [atKey] at formed ⊢
  rw [Slot.decl_rev] at prior
  obtain ⟨b,hb,row⟩ := List.mem_flatMap.mp mem
  exact act b hb k A row
    (fun l lt => prior l (Nat.lt_of_lt_of_le lt (firstLevel M.load hb row)))
    ⟨_,formed.graph.raise (fun _ _ => trivial)⟩

end Linea.Core.Mixed.Marked
