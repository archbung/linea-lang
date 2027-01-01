import Linea.Core.Mixed.RealOpsReceiver
import Linea.Core.Mixed.RealStable

/-! The first slot of a block fixes its code. Its remaining entries
may use that code, but the definition of the code itself may use
only earlier levels. The two inductions reflect this distinction. -/
namespace Linea.Core.Mixed.Real
open Semantics GraphBase GraphBuild GraphCode Operations
open Domain (D Val H emp)
variable {d : Nat} {ds : Library d} {g u : Val d}

theorem interp_eq (ok : admit ds = true) {a : Instance d} (m : a ∈ catalog ds)
    (h : GraphStable.Agree (allowed (n := 0) (fun j => j.val < a.family.key.level.val)) g u) :
    interp a.family g = interp a.family u := by
  apply GraphStable.bindEq _ _ h
  intro e f eq
  have agree := GraphStable.codeEq (fun c mc => independent ok m (c := c) mc) eq
  unfold fork
  split
  · exact congrArg Domain.lam (funext agree)
  · exact agree _

private theorem type_nodup (ok : load ds = true) :
    (ds.map (fun b => (Graph.typeLevel b).val)).Nodup := by
  apply List.Nodup.sublist _ (role_nodup (ordered ok))
  unfold roles
  clear ok
  induction ds with
  | nil => exact .slnil
  | cons b ds ih =>
    rw [List.flatMap_cons,List.map_append,List.map_cons]
    have merge (x : Nat) (xs : List Nat) :=
      ((ih.trans (List.sublist_append_right xs _)).cons_cons x)
    cases b <;> exact merge _ _

def interpret (cat : Catalog d) : Block d → Val d → D
  | .data a => GraphBuild.interp a.family
  | .codata B => receiverInterp cat B

/-- A pass computes only family and receiver codes. The actual operation
slots always come from the graph fixed point at the current codes. -/
def approx (ds : Library d) : Nat → Val d
  | 0 => fun _ => emp
  | n+1 => fun i =>
    match ds.find? (fun b => (Graph.typeLevel b).val == i.val) with
    | none => emp
    | some b => interpret (catalog ds) b (world ds (approx ds n))

theorem pass (ok : load ds = true) {b : Block d}
    (hb : b ∈ ds) (n : Nat) :
    approx ds (n+1) (Graph.typeLevel b) = interpret (catalog ds) b (world ds (approx ds n)) := by
  simp only [approx,find_unique_nat _ (type_nodup ok) hb]

def codes (ds : Library d) : Val d := approx ds d

def vals (ds : Library d) : Val d := world ds (codes ds)

/-- Each pass fixes all codes one level further. Earlier operation
graphs agree by comparing their finite stages, even for recursive
introductions. -/
theorem fixedBelow (ok : admit ds = true) :
    ∀ n, ∀ b ∈ ds, (Graph.typeLevel b).val < n →
      approx ds n (Graph.typeLevel b) = approx ds (n+1) (Graph.typeLevel b) := by
  intro n
  induction n with
  | zero => exact fun _ _ lt => False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    intro b hb lt
    rw [pass (loaded ok) hb,pass (loaded ok) hb (n+1)]
    have support : ∀ {g u : Val d}, GraphStable.Agree
        (allowed (n := 0) (fun j => j.val < (Graph.typeLevel b).val)) g u →
        interpret (catalog ds) b g = interpret (catalog ds) b u := by
      intro g u eq
      cases b with
      | data a => exact interp_eq ok (a := a) (List.mem_filterMap.mpr ⟨_,hb,rfl⟩) eq
      | codata B => exact receiverInterp_eq ok hb eq
    apply support
    intro j hj
    cases j using Slot.cases (d := d) (n := 0) with
    | l j => exact Fin.elim0 j
    | g j =>
      rw [allowed,Slot.split_decl] at hj
      rw [pinned,pinned]
      exact globals_eq (loaded ok) (l := (Graph.typeLevel b).val) (fun a ha earlier =>
        ih a ha (Nat.lt_of_lt_of_le earlier (Nat.le_of_lt_succ lt))) j hj

theorem stable (ok : admit ds = true) {b : Block d} (hb : b ∈ ds) :
    codes ds (Graph.typeLevel b) = interpret (catalog ds) b (vals ds) := by
  exact (fixedBelow ok d b hb (Graph.typeLevel b).isLt).trans (pass (loaded ok) hb d)

theorem dataCodes (ok : admit ds = true) : DataCodes ds (vals ds) := by
  intro a ha
  have mem := data_mem ha
  exact (pinned _).trans ((Graph.get_family (loaded ok) mem).trans (stable ok mem))

theorem receiver (ok : admit ds = true) {B : Receiver d} (hb : Block.codata B ∈ ds) :
    vals ds (Slot.decl (n := 0) B.key.level) = receiverInterp (catalog ds) B (vals ds) :=
  (pinned _).trans ((Graph.get_receiver (loaded ok) hb).trans (stable ok hb))

private theorem first (ok : load ds = true) {b : Block d} (hb : b ∈ ds)
    {k : Key d} {T : Term d} (row : (k,T) ∈ b.entries (catalog ds)) :
    (Graph.typeLevel b).val ≤ k.level.val := by
  have order := block_order (ordered ok) hb
  have hit : k ∈ b.roles.map Prod.fst := by
    rw [Block.roles_keys (catalog ds)]
    exact List.mem_map_of_mem (f := Prod.fst) row
  have mem : k.level.val ∈ b.roles.map (fun r => r.1.level.val) := by
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp hit
    exact List.mem_map.mpr ⟨_,hr,congrArg (fun z => z.level.val) eq⟩
  have lower {x y : Nat} {xs : List Nat} (ord : (x :: xs).Pairwise (· < ·))
      (mem : y ∈ x :: xs) : x ≤ y := by
    rcases List.mem_cons.mp mem with rfl | h
    · exact Nat.le_refl _
    · exact Nat.le_of_lt ((List.pairwise_cons.mp ord).1 _ h)
  cases b <;> exact lower order mem

/-- Sort the next generated type using earlier realized slots, then
apply its block proof with the smaller prefix preceding the block. -/
theorem allReal (ok : load ds = true)
    (rowReal : ∀ b ∈ ds, ∀ k T, (k,T) ∈ b.entries (catalog ds) →
      Prior (types ds) g (Graph.typeLevel b) → Sorted (den T g) →
      H (g (Slot.decl (n := 0) k.level)) (den T g)) : Operations.Real (types ds) g := by
  suffices ∀ n, ∀ i : Fin d, i.rev.val < n → H (g i) (den (types ds i) g) from
    fun i => this d i i.rev.isLt
  intro n
  induction n with
  | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    intro i less
    have p : Prior (types ds) g i.rev :=
      fun j lt => ih j (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ less))
    obtain ⟨scope,_,h⟩ := sorted_entry ok i
    have formed := GraphTypes.literal (d := d) (n := 0) h (Within.scope scope)
      (e := g) (fun k hk => p k ((Families.earlier_slot _ _).mp hk))
    have s : Sorted (den (types ds i) g) := Domain.raiseG formed.graph (fun _ _ => trivial)
    have hit : i.rev.val ∈ (entries ds).map (fun e => e.1.level.val) := by
      rw [(layout (ordered ok)).1]
      exact List.mem_range.mpr i.rev.isLt
    obtain ⟨⟨k,T⟩,mem,eq⟩ := List.mem_map.mp hit
    have he : Slot.decl (n := 0) k.level = i := by
      have h : k.level = i.rev := Fin.ext eq
      rw [h]
      apply Fin.ext
      simp only [Slot.decl,Fin.rev]
      omega
    subst i
    have atKey : types ds (Slot.decl (n := 0) k.level) = T := entry (ordered ok) mem
    rw [atKey] at s ⊢
    rw [Slot.decl_rev] at p
    obtain ⟨b,hb,row⟩ := List.mem_flatMap.mp mem
    exact rowReal b hb k T row (fun j lt => p j (Nat.lt_of_lt_of_le lt (first ok hb row))) s

end Linea.Core.Mixed.Real
