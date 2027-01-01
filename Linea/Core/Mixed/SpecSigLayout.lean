import Linea.Core.Mixed.SpecBase

/-! Specialization changes universe labels but leaves slot order and
choice groups fixed. Consequently `scan_map` requires no sorting or
resolution premise. -/
namespace Linea.Core.Mixed.Spec
variable {d n : Nat} (f : Nat → Nat)

private theorem keys (cat cat' : Catalog d) (b : Block d) :
    ((block f b).entries cat').map Prod.fst = (b.entries cat).map Prod.fst := by
  cases b with
  | data a =>
    simp only [block, inst, Block.entries, Specialize.entries, List.map_map, Function.comp_def]
  | codata B =>
    obtain ⟨_,_,_,_,ix,_,_,_,_⟩ := B
    cases ix <;> simp only [block, receiver, Block.entries, List.map_cons, List.map_append,
      List.map_map, Function.comp_def, method, introSlot] <;> rfl

theorem allocated_map (ds : Library d) : allocated (table f ds) = allocated ds := by
  have eq : (entries (table f ds)).map Prod.fst = (entries ds).map Prod.fst := by
    simp only [entries, table, List.flatMap_map, List.map_flatMap,
      keys f (catalog ds)]
  have proj (g : Key d → Nat) := congrArg (List.map g) eq
  simp only [List.map_map, Function.comp_def] at proj
  rw [allocated, allocated, proj (fun k => k.level.val), proj Key.name]

private theorem choices_map (b : Block d) : (block f b).choices = b.choices := by
  cases b with
  | data a =>
    simp only [block, inst, Block.choices, Specialize.rules, List.map_map, Function.comp_def,
      Specialize.rule, Specialize.group]
    rfl
  | codata B =>
    obtain ⟨_,_,_,_,ix,_,_,_,_⟩ := B
    cases ix <;> simp only [block, Block.choices, receiver, Receiver.group, List.length_map] <;> rfl

theorem choice_map (ds : Library d) : choice (table f ds) = choice ds := by
  funext j
  simp only [choice, table, List.flatMap_map, choices_map]

theorem scan_map (ds : Library d) (t : Term (d+n)) :
    Usage.scan (n := n) (signature (table f ds)) (t.levels f) =
      Usage.scan (n := n) (signature ds) t := by
  have start {n : Nat} : Usage.start (n := n) (signature (table f ds)) =
      Usage.start (n := n) (signature ds) := by
    funext c
    simp only [Usage.start, signature, choice_map]
  induction n, t using Usage.scan.induct with
  | case1 n i => rw [Term.levels, Usage.scan, Usage.scan, start]
  | _ => simp only [Term.levels, Usage.scan, *]

end Linea.Core.Mixed.Spec
