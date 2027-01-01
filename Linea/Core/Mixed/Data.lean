import Linea.Core.Mixed.Code

/-! Compile data rules to scoped arms. `step_dataProgram` recovers the
original first-match dispatcher on every library, including failed loads. -/
namespace Linea.Core.Mixed
open Dispatch
variable {d n : Nat}

/-- Put the first argument in the oldest local slot, as in `parameters`. -/
def variables (d : Nat) (gs : List Grade) : Args (d+gs.length) :=
  List.ofFn fun i : Fin gs.length => (gs[i.val], .var (Slot.loc i.rev))

theorem replace_variables {gs : List Grade} (xs : Args (d+n)) (h : xs.map Prod.fst = gs) :
    replace (parameters gs.length xs) (variables d gs) = xs := by
  subst gs
  apply List.ext_getElem
  · simp [replace, variables]
  · intro i hi hx
    simp only [replace, variables, List.getElem_map, List.getElem_ofFn, Term.subst,
      parameters, Subst.ofLocals_loc, Fin.rev, List.length_map]
    rw [show xs.length - 1 - (xs.length - (i+1)) = i by omega]
    simp [arg, List.getElem?_eq_getElem hx]

def dataArm (r : Rule d) (c : r.owner.Ctor) : Arm d :=
  let es := elimGrades r.owner
  let cs := ctorGrades r.owner c
  let args := variables d (es ++ cs)
  ⟨c.key.level, cs, (es ++ cs).length,
    contract r c (args.take es.length) (args.drop es.length)⟩

theorem run_dataArm (r : Rule d) (c : r.owner.Ctor) (xs ys : Args (d+n))
    (hx : xs.map Prod.fst = elimGrades r.owner)
    (hy : ys.map Prod.fst = ctorGrades r.owner c) :
    (dataArm r c).run xs ys = contract r c xs ys := by
  have len : (elimGrades r.owner).length = xs.length := by rw [← hx, List.length_map]
  have grades : (xs ++ ys).map Prod.fst = elimGrades r.owner ++ ctorGrades r.owner c := by
    rw [List.map_append, hx, hy]
  dsimp only [Arm.run, dataArm]
  rw [contract_subst (by exact Subst.preserves_ofLocals _ _)]
  simp only [replace, List.map_take, List.map_drop]
  have images := replace_variables (xs ++ ys) grades
  unfold replace at images
  rw [images, len, List.take_left, List.drop_left]

def dataCode (r : Rule d) : Code d :=
  ⟨r.key.level, r.scrut, elimGrades r.owner, r.owner.ctors.map (dataArm r)⟩

@[simp] theorem dataCode_key (r : Rule d) : (dataCode r).key = r.key.level := rfl

@[simp] theorem dataCode_keys (r : Rule d) :
    (dataCode r).arms.map Arm.key = r.owner.ctors.map (fun c => c.key.level) := by
  rw [dataCode, List.map_map]
  rfl

def dataProgram (ds : Families d) : Program d :=
  (ds.flatMap Family.rules).map dataCode

theorem lookup_dataProgram (ds : Families d) (j : Fin d) :
    lookup (dataProgram ds) j = (Dispatch.find ds j).map dataCode := by
  rw [lookup, dataProgram, List.find?_map]
  rfl

theorem select_dataCode (r : Rule d) (j : Fin d) :
    select (dataCode r) j = (pick r.owner j).map (dataArm r) := by
  rw [select, dataCode, List.find?_map]
  rfl

theorem fire_dataCode (r : Rule d) (a : Fin d) (q : Grade) (xs ys : Args (d+n)) :
    Mixed.fire (dataCode r) a q xs ys = Dispatch.fire r a q xs ys := by
  rw [Mixed.fire, select_dataCode, Dispatch.fire]
  cases pick r.owner a with
  | none => rfl
  | some c =>
    simp only [Option.map_some]
    change (if q = r.scrut ∧ xs.map Prod.fst = elimGrades r.owner ∧
      ys.map Prod.fst = ctorGrades r.owner c then some ((dataArm r c).run xs ys) else none) = _
    split
    · rename_i h
      exact congrArg some (run_dataArm r c xs ys h.2.1 h.2.2)
    · rfl

theorem step_dataProgram (ds : Families d) (x : Term (d+n)) :
    Mixed.step (dataProgram ds) x = Dispatch.step ds x := by
  cases x with
  | app q f x =>
    rw [Mixed.step, Dispatch.step]
    cases view (d := d) f [] with
    | none => rfl
    | some p =>
      obtain ⟨e, xs⟩ := p
      cases view (d := d) x [] with
      | none => rfl
      | some p =>
        obtain ⟨a, ys⟩ := p
        simp only [lookup_dataProgram]
        cases Dispatch.find ds e with
        | none => rfl
        | some r => exact fire_dataCode r a q xs ys
  | _ => rfl

theorem separated_dataProgram {ds : Families d} (h : ds.load = true) :
    separated (dataProgram ds) = true := by
  apply List.all_eq_true.mpr
  intro code hc
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
  obtain ⟨D, hd, hr⟩ := List.mem_flatMap.mp hr
  apply List.all_eq_true.mpr
  intro arm ha
  have key := List.mem_map_of_mem (f := Arm.key) ha
  rw [dataCode_keys, D.owns hr] at key
  rw [lookup_dataProgram, disjoint h hd (List.mem_cons_of_mem _ key)]
  rfl

end Linea.Core.Mixed
