import Linea.Core.Mixed.Integration
import Linea.Core.Recovery

/-! Reuse the data spine decomposition for a rule in a mixed table.
Allocation ensures the two lookups agree with the selected entries even
when we restrict the search to their block. This restriction is only
for the raw match. Typing and conversion still use the whole table. -/
namespace Linea.Core.Mixed
open Dispatch
variable {d n : Nat} {ds : Library d}

private theorem findLevel {α : Type} (level : α → Nat) {xs : List α}
    (ordered : (xs.map level).Pairwise (· < ·)) {x : α} (h : x ∈ xs) :
    xs.find? (fun a => level a == level x) = some x := by
  exact find_unique_nat level (ordered.imp fun lt => Nat.ne_of_lt lt) h

theorem dataMatch (ok : load ds = true) {a : Instance d} (ha : Block.data a ∈ ds)
    {r : Rule d} (hr : r ∈ a.family.rules) {c : r.owner.Ctor} (hc : c ∈ r.owner.ctors)
    {xs ys : Args (d+n)} (hx : xs.map Prod.fst = elimGrades r.owner)
    (hy : ys.map Prod.fst = ctorGrades r.owner c) :
    Dispatch.Match [a.family] r c xs ys := by
  have order := block_order (ordered ok) ha
  simp only [Block.roles, List.map_cons, List.map_append, List.map_map, Function.comp_def,
    List.pairwise_cons, List.pairwise_append] at order
  refine ⟨?_, ?_, hx, hy⟩
  · rw [Dispatch.find, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact findLevel (fun u : Rule d => u.key.level.val) order.2.2.1 hr
  · have ctors : (r.owner.ctors.map (fun u => u.key.level.val)).Pairwise (· < ·) := by
      rw [a.family.owns hr]
      exact order.2.1
    exact findLevel (fun u : r.owner.Ctor => u.key.level.val) ctors hc

end Linea.Core.Mixed
