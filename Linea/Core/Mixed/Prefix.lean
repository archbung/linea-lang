import Linea.Core.Mixed.Integration
import Linea.Core.Mixed.MoveCompile

/-! Recompile an open prefix in the extended declaration table.
A successful old mapper still resolves the same two instances.
Ordered allocation excludes new rules for any earlier key. -/
namespace Linea.Core.Mixed
variable {d e n : Nat} (h : d ≤ e)

theorem compile_relocate (cat : Catalog d) (extra : Catalog e)
    {ds : Library d} {p : Program d} (ok : compile cat ds = some p) :
    compile (cat.map (Instance.grow h) ++ extra) (relocate h ds) = some (grow h p) := by
  induction ds generalizing p with
  | nil => rw [compile] at ok; cases ok; rfl
  | cons b ds ih =>
    rw [compile] at ok
    obtain ⟨rs,hr,hrest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ps,hp,he⟩ := Option.bind_eq_some_iff.mp hrest
    cases he
    have first : compileBlock (cat.map (Instance.grow h) ++ extra) (b.grow h) =
        some (grow h rs) := by
      cases b with
      | data a =>
        rw [compileBlock] at hr
        cases hr
        simp only [Block.grow, Instance.grow, compileBlock, Family.grow_rules, grow,
          List.map_map, Function.comp_def, dataCode_grow]
      | codata B => exact compileReceiver_grow h cat extra B rs hr
    change compile _ (b.grow h :: relocate h ds) = _
    rw [compile, first, ih hp]
    simp [grow]

private theorem compile_append (cat : Catalog d) (ds es : Library d) :
    compile cat (ds ++ es) = (do
      let xs ← compile cat ds
      let ys ← compile cat es
      return xs ++ ys) := by
  induction ds with
  | nil => simp [compile]
  | cons b ds ih =>
    rw [List.cons_append, compile, ih, compile]
    cases compileBlock cat b <;> cases compile cat ds <;> cases compile cat es <;>
      simp [List.append_assoc]

private theorem relocated_roles (ds : Library d) :
    (roles (relocate h ds)).map (fun p => p.1.level.val) =
    (roles ds).map (fun p => p.1.level.val) := by
  suffices ∀ b : Block d, (b.grow h).roles.map (fun p => p.1.level.val) =
      b.roles.map (fun p => p.1.level.val) by
    simp only [roles, relocate, List.flatMap_map, List.map_flatMap, this]
  intro a
  cases a with
  | data i =>
    obtain ⟨_,⟨_,_,_,idx,_,_,_,_,_⟩⟩ := i
    cases idx <;> simp only [Block.grow, Instance.grow, Block.roles,
      List.map_cons, List.map_append, List.map_map, Function.comp_def, Family.grow,
      Family.rules, Rule.key, growSlot, Constructor.grow, Key.grow] <;> rfl
  | codata B =>
    obtain ⟨_,_,_,_,idx,_,_,_,_⟩ := B
    cases idx <;> simp only [Block.grow, Receiver.grow, Block.roles, List.map_cons,
      List.map_append, List.map_map, Function.comp_def, Intro.grow, Method.grow, Key.grow] <;> rfl

variable {ds : Library d} {es : Library e}

theorem prefix_program (old : load ds = true) (full : load (relocate h ds ++ es) = true) :
    ∃ suffix, program (relocate h ds ++ es) = grow h (program ds) ++ suffix ∧
      ∀ r ∈ suffix, d ≤ r.key.val := by
  have both := generated full
  have cat : catalog (relocate h ds ++ es) =
      (catalog ds).map (Instance.grow h) ++ catalog es := by
    rw [← catalog_relocate]
    simp only [catalog, List.filterMap_append]
  rw [compile_append, cat, compile_relocate h _ _ (generated old)] at both
  obtain ⟨suffix,hs,eq⟩ := Option.bind_eq_some_iff.mp (show
    (compile ((catalog ds).map (Instance.grow h) ++ catalog es) es).bind
      (fun ys => some (grow h (program ds) ++ ys)) = _ from both)
  refine ⟨suffix, (Option.some.inj eq).symm, ?_⟩
  intro r hr
  have mem := compiled_key hs hr
  have levels := role_levels (ordered full)
  rw [show roles (relocate h ds ++ es) = roles (relocate h ds) ++ roles es from
      List.flatMap_append, List.map_append, relocated_roles, role_levels (ordered old)] at levels
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
  have atIndex := congrArg (fun xs => xs[(List.range d).length + i]?) levels
  simp only [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hi, eq] at atIndex
  simp only [List.length_range] at atIndex
  have lt : d + i < e := by
    have lens := congrArg List.length levels
    simp only [List.length_append, List.length_range] at lens
    omega
  rw [List.getElem?_eq_getElem (by simpa only [List.length_range] using lt),
    List.getElem_range] at atIndex
  exact (Option.some.inj atIndex).symm ▸ Nat.le_add_right d i

theorem prefix_conservative (old : load ds = true) (full : admit (relocate h ds ++ es) = true)
    (x y : Term (d+n)) :
    Conv (program (relocate h ds ++ es)) (x.grow h) (y.grow h) ↔ Conv (program ds) x y := by
  obtain ⟨suffix, eq, fresh⟩ := prefix_program h old (loaded full)
  rw [eq]
  apply conservative h _ _ fresh
  rw [← eq]
  exact disjoint (loaded full)

end Linea.Core.Mixed
