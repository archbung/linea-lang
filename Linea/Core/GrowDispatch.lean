import Linea.Core.Growth

namespace Linea.Core.Dispatch
variable {d e n : Nat} (h : d ≤ e)

theorem view_grow (t : Term (d+n)) (xs : Args (d+n)) :
    view (d := e) (t.grow h) (argsGrow h xs) =
      (view (d := d) t xs).map (fun a => (a.1.castLE h,argsGrow h a.2)) := by
  cases t with
  | var i =>
    cases i using Slot.cases (d := d) (n := n) <;>
      simp only [Term.grow_loc,Term.grow_decl,view,spine,Slot.split_loc,Slot.split_decl,
        Option.map_none,Option.map_some]
  | app q f x => exact view_grow f ((q,x)::xs)
  | _ => rfl
termination_by sizeOf t

theorem method_grow (D : Family d) : (D.grow h).methodGrade = D.methodGrade := by
  cases D with
  | mk key k p i u cs r l more =>
    cases i <;> simp only [Family.grow,Family.methodGrade,Family.recursive,List.any_map,
      Function.comp_def,Constructor.grow,Fields.grow_recursive] <;> rfl

theorem elim_grow (D : Family d) : elimGrades (D.grow h) = elimGrades D := by
  rw [elimGrades,method_grow]
  cases D with
  | mk key k p i u cs r l more =>
    cases i <;> simp only [elimGrades,Family.grow,List.length_map] <;> rfl

private theorem fire_grow (D : Family d) (slot : Key d × Bool) (a : Fin d) (q : Grade) (xs ys : Args (d+n)) :
    fire ((Rule.mk D slot).grow h) (a.castLE h) q (argsGrow h xs) (argsGrow h ys) =
      (fire (Rule.mk D slot) a q xs ys).map (Term.grow h) := by
  have grades (us : Args (d+n)) : (argsGrow h us).map Prod.fst = us.map Prod.fst := by
    rw [argsGrow,List.map_map]; rfl
  have live : ((Rule.mk D slot).grow h).scheme.live = (Rule.mk D slot).scheme.live := rfl
  simp only [fire,Rule.grow,Rule.scrut,grades,elim_grow]
  have lift : ∃ g : D.Ctor → (D.grow h).Ctor, pick (D.grow h) (a.castLE h) = (pick D a).map g ∧
      ∀ c, ctorGrades (D.grow h) (g c) = ctorGrades D c ∧
        contract ((Rule.mk D slot).grow h) (g c) (argsGrow h xs) (argsGrow h ys) = (contract (Rule.mk D slot) c xs ys).grow h := by
    cases D with
    | mk key k p i u cs r l more =>
      cases i <;> refine ⟨Constructor.grow h,?_,?_⟩
      all_goals first
        | (simp only [pick,Family.grow,List.find?_map] <;> rfl)
        | (intro c
           constructor
           · simp only [ctorGrades,Family.grow,Constructor.grow,grow_grades] <;> rfl
           · dsimp only [contract,Rule.key,Rule.grow,growSlot]
             rw [grow_supply h live _ _ _ (show Fixed (parameters k ys) from Subst.preserves_ofLocals _ _),grow_args,grow_arg,
               grow_parameters,Key.grow_term]
             simp only [Family.grow,Constructor.grow,List.length_map,List.findIdx_map,
               argsGrow,List.map_take,List.map_drop]
             rfl)
  obtain ⟨g,r,p⟩ := lift
  rw [r]
  cases pick D a with
  | none => rfl
  | some c =>
    have eq := (p c).2
    have sq : (Rule.mk (D.grow h) (growSlot h slot)).scheme.scrut =
        (Rule.mk D slot).scheme.scrut := rfl
    simp only [Option.map_some,(p c).1,sq]
    dsimp only [Rule.grow] at eq
    rw [eq]
    split <;> rfl

theorem find_grow (ds : Library d) (j : Fin d) :
    find (ds.grow h) (j.castLE h) = (find ds j).map (Rule.grow h) := by
  have fs : (ds.grow h).flatMap Family.rules = (ds.flatMap Family.rules).map (Rule.grow h) := by
    induction ds with
    | nil => rfl
    | cons D ds ih =>
      change ((D.grow h) :: Library.grow h ds).flatMap Family.rules = _
      rw [List.flatMap_cons,List.flatMap_cons,Family.grow_rules,ih,List.map_append]
  rw [find,fs,List.find?_map,find]
  rfl

/-- Dispatch commutes with insertion, including failure on a neutral term.
The prefix alone supplies computation rules on both sides. -/
theorem step_grow (ds : Library d) (x : Term (d+n)) :
    step (ds.grow h) (x.grow h) = (step ds x).map (Term.grow h) := by
  cases x with
  | app q f x =>
    have g (t : Term (d+n)) := view_grow h t []
    rw [step,Term.grow_app,step]
    simp only [show argsGrow (n := n) h [] = [] from rfl] at g
    rw [g,g]
    cases view (d := d) f [] with
    | none => rfl
    | some a =>
      cases view (d := d) x [] with
      | none => rfl
      | some b =>
        dsimp only [Option.map_some]
        rw [find_grow]
        cases find ds a.1 with
        | none => rfl
        | some r => exact fire_grow h r.owner r.slot b.1 q a.2 b.2
  | _ => rfl

end Linea.Core.Dispatch
