import Linea.Core.Mixed.Integration

/-! Reach the generated equations at the actual declaration slots.
`observe_roll_loaded` and `observe_intro_loaded` leave both spines open.
Only their grade vectors are checked. -/
namespace Linea.Core.Mixed
open Dispatch (Args applyArgs arg)
variable {d n : Nat} {ds : Table d} {cat : Catalog d} {rs : Program d}

private theorem block_keys {b : Block d} (h : compileBlock cat b = some rs) :
    (rs.map (fun r => r.key.val)).Sublist (b.roles.map (fun p => p.1.level.val)) := by
  cases b with
  | data D =>
    rw [compileBlock] at h
    cases h
    simp only [Block.roles, List.map_cons, List.map_append, List.map_map, Function.comp_def,
      dataCode_key]
    exact List.Sublist.cons _ (List.sublist_append_right _ _)
  | codata B =>
    rw [compileBlock] at h
    have keys := mapM_keys (fun p => p.1.key.level.val) (fun r => r.key.val)
      (fun _ _ e => congrArg Fin.val (compileMethod_keys e).1) h
    have ms := congrArg (List.map (fun m => m.key.level.val)) (List.zipIdx_map_fst 0 B.methods)
    simp only [List.map_map, Function.comp_def] at ms
    rw [keys, ms]
    simp only [Block.roles, List.map_cons, List.map_append, List.map_map, Function.comp_def]
    exact List.Sublist.cons _ (List.sublist_append_left _ _)

private theorem compiled_keys (h : compile cat ds = some rs) :
    (rs.map (fun r => r.key.val)).Sublist ((roles ds).map (fun p => p.1.level.val)) := by
  induction ds generalizing rs with
  | nil =>
    rw [compile] at h
    cases h
    exact .slnil
  | cons b tail ih =>
    rw [compile] at h
    obtain ⟨first,hb,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨last,ht,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    rw [roles, List.flatMap_cons, List.map_append, List.map_append]
    exact List.Sublist.append (block_keys hb) (ih ht)

private theorem compiled_block (h : compile cat ds = some rs) {b : Block d} (hb : b ∈ ds) :
    ∃ xs, compileBlock cat b = some xs ∧ ∀ r ∈ xs, r ∈ rs := by
  induction ds generalizing rs with
  | nil => contradiction
  | cons a tail ih =>
    rw [compile] at h
    obtain ⟨first,ha,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨last,ht,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    rcases List.mem_cons.mp hb with rfl | later
    · exact ⟨first, ha, fun _ hx => List.mem_append_left _ hx⟩
    · obtain ⟨xs, hx, mem⟩ := ih ht later
      exact ⟨xs, hx, fun _ hr => List.mem_append_right _ (mem _ hr)⟩

private theorem mapM_mem {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) {x : α} (hx : x ∈ xs) :
    ∃ y ∈ ys, f x = some y := by
  have hit := List.mem_map_of_mem (f := f) hx
  rw [← mapM_keys f some (fun _ _ e => e.symm) h] at hit
  obtain ⟨y, hy, e⟩ := List.mem_map.mp hit
  exact ⟨y, hy, e.symm⟩

private theorem find_unique {α : Type} (f : α → Nat) {xs : List α}
    (nd : (xs.map f).Nodup) {x : α} (mem : x ∈ xs) :
    xs.find? (fun y => f y == f x) = some x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rw [List.find?_cons]
    rcases List.mem_cons.mp mem with rfl | tail
    · rw [show (f x == f x) = true from Nat.beq_refl _]
    · have ne : ¬ (f y == f x) = true := fun e =>
        nd.1 (List.mem_map.mpr ⟨_, tail, (Nat.eq_of_beq_eq_true e).symm⟩)
      rw [Bool.eq_false_iff.mpr ne]
      exact ih nd.2 tail

private theorem program_nodup (ok : load ds = true) :
    ((program ds).map (fun r => r.key.val)).Nodup := by
  apply List.Nodup.sublist (compiled_keys (generated ok))
  rw [role_levels (ordered ok)]
  suffices ∀ k : Nat, (List.range k).Nodup from this d
  intro k
  induction k with
  | zero => exact .nil
  | succ k ih =>
    rw [List.range_succ, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro i hi j hj eq
    have lt := List.mem_range.mp hi
    have same := List.mem_singleton.mp hj
    omega

variable {B : Receiver d}
  {p : Method d B.index.isSome (depth B.arity B.index.isSome) × Nat}

private theorem arms_nodup (ok : load ds = true) (hb : Block.codata B ∈ ds)
    {r : Code d} (hc : compileMethod (catalog ds) B p = some r) :
    (r.arms.map (fun a => a.key.val)).Nodup := by
  have keys := congrArg (List.map Fin.val) (compileMethod_keys hc).2
  simp only [List.map_map, Function.comp_def, List.map_cons] at keys
  rw [keys]
  have order := block_order (ordered ok) hb
  simp only [Block.roles, List.map_cons, List.map_append, List.map_map, Function.comp_def,
    List.pairwise_cons, List.pairwise_append] at order
  exact (List.pairwise_cons.mpr order.2.2.1).imp fun h => Nat.ne_of_lt h

/-- Every declared method is reachable at its own slot. Its roll arm
uses the declaration ordinal, and every specialized intro has the
template generated for that method and seed level. -/
theorem lookup_method (ok : load ds = true) (hb : Block.codata B ∈ ds)
    (hp : p ∈ B.methods.zipIdx) :
    ∃ r, compileMethod (catalog ds) B p = some r ∧
      lookup (program ds) p.1.key.level = some r ∧ r.key = p.1.key.level ∧
      r.grade = p.1.grade ∧ r.grades = observerGrades B ∧
      select r B.roll.level = some (rollArm B p.2) ∧
      ∀ I ∈ B.intros, ∃ t, template (catalog ds) B p.1.result I = some t ∧
        select r I.key.level = some (introArm B p.2 I t) := by
  obtain ⟨xs, hx, mem⟩ := compiled_block (generated ok) hb
  rw [compileBlock] at hx
  obtain ⟨r, hr, hc⟩ := mapM_mem hx hp
  have found : lookup (program ds) r.key = some r :=
    find_unique _ (program_nodup ok) (mem r hr)
  have nd := arms_nodup ok hb hc
  refine ⟨r, hc, ?_⟩
  unfold compileMethod at hc
  let make := fun i => (template (catalog ds) B p.1.result i).map (introArm B p.2 i)
  obtain ⟨arms, h, eq⟩ := Option.bind_eq_some_iff.mp hc
  change B.intros.mapM make = some arms at h
  cases eq
  refine ⟨found, rfl, rfl, rfl, ?_, ?_⟩
  · exact find_unique _ nd List.mem_cons_self
  · intro I hi
    obtain ⟨a, ha, image⟩ := mapM_mem h hi
    unfold make at image
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp image
    exact ⟨t, ht, find_unique _ nd (List.mem_cons_of_mem _ ha)⟩

variable {xs ys : Args (d+n)}

/-- Observing a roll returns the stored term literally, even on
neutral offers and when the two spines disagree at erased slots. -/
theorem observe_roll_loaded (ok : load ds = true) (hb : Block.codata B ∈ ds)
    (hp : p ∈ B.methods.zipIdx)
    (hx : xs.map Prod.fst = observerGrades B) (hy : ys.map Prod.fst = rollGrades B) :
    step (program ds) (.app p.1.grade (applyArgs p.1.key.term xs) (applyArgs B.roll.term ys)) =
      some (arg ys ((observerGrades B).length+p.2)) := by
  obtain ⟨r, _, found, key, grade, grades, roll, _⟩ := lookup_method ok hb hp
  rw [← key] at found
  have hit : Match (program ds) r (rollArm B p.2) xs ys :=
    ⟨found, roll, hx.trans grades.symm, hy⟩
  have eq := observe_roll grades hit
  rw [call, grade, key] at eq
  exact eq

/-- The selected intro supplies the callback, index and offer.
The mapper exists for every loaded method and declared specialization. -/
theorem observe_intro_loaded (ok : load ds = true) (hb : Block.codata B ∈ ds)
    (hp : p ∈ B.methods.zipIdx) {I : Intro d} (hi : I ∈ B.intros)
    (hx : xs.map Prod.fst = observerGrades B) (hy : ys.map Prod.fst = introGrades B) :
    ∃ t, template (catalog ds) B p.1.result I = some t ∧
      step (program ds) (.app p.1.grade (applyArgs p.1.key.term xs) (applyArgs I.key.term ys)) =
        some (introContract B p.2 I t ys) := by
  obtain ⟨r, _, found, key, grade, grades, _, intro⟩ := lookup_method ok hb hp
  obtain ⟨t, ht, arm⟩ := intro I hi
  rw [← key] at found
  have hit : Match (program ds) r (introArm B p.2 I t) xs ys :=
    ⟨found, arm, hx.trans grades.symm, hy⟩
  have eq := observe_intro grades hit
  rw [call, grade, key] at eq
  exact ⟨t, ht, eq⟩

end Linea.Core.Mixed
