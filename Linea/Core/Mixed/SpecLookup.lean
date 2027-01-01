import Linea.Core.Mixed.SpecBase

/-! `lookup_stable` recovers each symbolic lookup from the specialized
entry's membership and the uniqueness of its evaluated key. No global
injectivity of the level assignment is needed. -/
namespace Linea.Core.Mixed.Spec
variable {d : Nat} {f : Nat → Nat}

private theorem find_unique {α β : Type} {xs : List α} {x : α} {p : α → Bool}
    (key : α → β) (nd : (xs.map key).Nodup) (mem : x ∈ xs)
    (test : ∀ y, p y = true ↔ key y = key x) : xs.find? p = some x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rw [List.find?_cons]
    rcases List.mem_cons.mp mem with rfl | tail
    · rw [(test x).mpr rfl]
    · have miss : ¬ p y = true := fun hit =>
        nd.1 (List.mem_map.mpr ⟨x, tail, ((test y).mp hit).symm⟩)
      rw [Bool.eq_false_iff.mpr miss]
      exact ih nd.2 tail

private theorem catalog_ids (ds : Library d) :
    ((catalog ds).map Instance.id).Sublist (ds.map Block.id) := by
  induction ds with
  | nil => exact .slnil
  | cons b ds ih =>
    cases b with
    | data a => exact .cons_cons a.id ih
    | codata B => exact .cons B.id ih

theorem lookup_stable {ds : Library d} (zero : f 0 = 0)
    (ids : ((table f ds).map Block.id).Nodup)
    (md : ∀ D ∈ (catalog ds).map Instance.family, (Specialize.family f D).modesOK = true) :
    Stable f (catalog ds) := by
  refine ⟨zero, ?_, ?_⟩
  · intro x D h
    obtain ⟨a, hit, rfl⟩ := Option.map_eq_some_iff.mp h
    have found := List.find?_some hit
    have eq : a.id = x := of_decide_eq_true found
    have nd := ids.sublist (catalog_ids (table f ds))
    rw [catalog_table] at nd
    refine Option.map_eq_some_iff.mpr ⟨inst f a, ?_, rfl⟩
    refine find_unique Instance.id nd (List.mem_map_of_mem (List.mem_of_find?_eq_some hit)) ?_
    intro y
    rw [decide_eq_true_iff, ← eq]
    rfl
  · intro D u r mem h
    have nd := of_decide_eq_true (md D mem)
    have rule : Specialize.rule f r ∈ (Specialize.family f D).rules := by
      rw [Specialize.rules]
      exact List.mem_map_of_mem (List.mem_of_find?_eq_some h)
    have found := List.find?_some h
    obtain ⟨grade, level⟩ := Bool.and_eq_true_iff.mp found
    refine find_unique (fun s => (s.scrut, s.scheme.resultLevel)) nd rule ?_
    intro s
    rw [Bool.and_eq_true, beq_iff_eq, Nat.beq_eq_true_eq, Prod.mk.injEq,
      Specialize.scheme, Specialize.resultLevel, Nat.eq_of_beq_eq_true level]
    rw [← eq_of_beq grade]
    rfl

end Linea.Core.Mixed.Spec
