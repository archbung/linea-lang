import Linea.Core.Mixed.Observe

/-! Name evaluation may demand the scrutinee only after the eliminator
has received its entire method group. This matters when an arm spends
an external linear slot also needed by another arm. An observer head has
no choice group and can safely demand its receiver. -/
namespace Linea.Core.Mixed.Runtime
open Dispatch Usage
variable {d n : Nat} {ds : Library d} {S : Signature d}
  {f : Term (d+n)} {xs : Args (d+n)}

private theorem finishRunning (run : Running S f) (ys : Args (d+n)) :
    Running S (applyArgs f ys) := by
  induction ys generalizing f with
  | nil => exact run
  | cons p _ ih => exact ih (run.app p.1 p.2)

private theorem finishGroup {k} {v : Cost (d+n)} {rest : List Grade}
    (start : scan S f = .collecting k v)
    (grades : xs.map Prod.fst = List.replicate (k+1) .one ++ rest) :
    Running S (applyArgs f xs) := by
  induction k generalizing f xs v with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons a ys =>
      obtain ⟨q,x⟩ := a
      obtain ⟨rfl,_⟩ := List.cons.inj grades
      apply finishRunning (f := .app .one f x)
      unfold Running
      rw [scan,start]
      rfl
  | succ k ih =>
    cases xs with
    | nil => contradiction
    | cons a ys =>
      obtain ⟨q,x⟩ := a
      rw [List.replicate_succ,List.cons_append] at grades
      obtain ⟨rfl,g⟩ := List.cons.inj grades
      exact ih (f := .app .one f x) (v := .alt v (scan S x).out)
        (by rw [scan,start]; rfl) g

private theorem passGroup {k m} {rest : List Grade}
    (start : scan S f = .pending m k)
    (grades : xs.map Prod.fst =
      List.replicate m .zero ++ (List.replicate (k+2) .one ++ rest)) :
    Running S (applyArgs f xs) := by
  induction m generalizing xs f with
  | zero =>
    rw [List.replicate_zero,List.nil_append,List.replicate_succ,List.cons_append] at grades
    cases xs with
    | nil => contradiction
    | cons a ys =>
      obtain ⟨q,x⟩ := a
      obtain ⟨rfl,g⟩ := List.cons.inj grades
      exact finishGroup (f := .app .one f x) (v := (scan S x).out)
        (by rw [scan,start]; rfl) g
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append] at grades
    cases xs with
    | nil => contradiction
    | cons a ys =>
      obtain ⟨q,x⟩ := a
      obtain ⟨rfl,g⟩ := List.cons.inj grades
      exact ih (f := .app .zero f x) (by rw [scan,start]; rfl) g

private theorem runningMethods {r : Rule d} (choice : S.choice r.key.level = r.owner.group)
    (grades : xs.map Prod.fst = elimGrades r.owner) :
    Running S (applyArgs (head r.key.level) xs) := by
  by_cases h : r.owner.recursive || r.owner.ctors.length < 2
  · apply finishRunning
    unfold Running
    simp [head,scan,Slot.split_decl,start,choice,Family.group,h,State.out]
  · have recEq : r.owner.recursive = false := by simp at h; exact h.1
    have len : 2 ≤ r.owner.ctors.length := by simp at h; exact h.2
    rw [elimGrades,List.append_assoc,Family.methodGrade,ite_eq_right (by simp [recEq])] at grades
    apply passGroup (m := r.owner.arity + 1) (k := r.owner.ctors.length - 2)
      (rest := if r.owner.index.isSome then [.zero] else [])
    · simp [head,scan,Slot.split_decl,start,choice,Family.group,h]
    · rw [Nat.sub_add_cancel len]
      exact grades

theorem runningCode {r : Code d} (ok : load ds = true) (sel : lookup (program ds) r.key = some r)
    (grades : xs.map Prod.fst = r.grades) :
    Running (signature ds) (applyArgs (head r.key) xs) := by
  obtain ⟨b,hb,rs,hr,mem⟩ := compiled_from (generated ok) (List.mem_of_find?_eq_some sel)
  cases b with
  | data a =>
    rw [compileBlock] at hr
    cases hr
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
    have choice := choice_elim (ordered ok) hb hu
    rw [← a.family.owns hu] at choice
    exact runningMethods (r := u) choice grades
  | codata B =>
    rw [compileBlock] at hr
    have hit := List.mem_map_of_mem (f := some) mem
    rw [mapM_keys _ some (fun _ _ eq => eq.symm) hr] at hit
    obtain ⟨p,hp,compiled⟩ := List.mem_map.mp hit
    have choice := choice_observer (ordered ok) hb (List.fst_mem_of_mem_zipIdx hp)
    apply finishRunning
    unfold Running
    simp [head,scan,Slot.split_decl,start,(compileMethod_keys compiled).1,choice,State.out]

theorem force_name_running (ok : load ds = true) (h : force ds .name f = true) :
    Running (signature ds) f := by
  simp only [force] at h
  split at h <;> try contradiction
  rename_i j ys v
  split at h <;> try contradiction
  rename_i r sel
  have e := List.find?_some sel
  have key : r.key = j := Fin.ext (Nat.eq_of_beq_eq_true e)
  subst j
  have eq : f = applyArgs (head r.key) ys := from_view v
  rw [eq]
  exact runningCode ok sel (eq_of_beq h)

/-- A complete method group is running even if the raw data declarations
fail allocation. Only the selected eliminator determines the group. -/
theorem runningElim {as : Catalog d} {r : Rule d}
    (sel : find (as.map Instance.family) r.key.level = some r)
    (grades : xs.map Prod.fst = elimGrades r.owner) :
    Running (signature (as.map Block.data)) (applyArgs (head r.key.level) xs) := by
  rw [signature_data]
  exact runningMethods (r := r) (by simp [Families.signature,sel]) grades

/-- Even on malformed data tables the scanner and machine select
the first eliminator with the requested slot. -/
theorem force_name_running_data (as : Catalog d)
    (h : force (as.map Block.data) .name f = true) :
    Running (signature (as.map Block.data)) f := by
  simp only [force,program,compile_data,Option.getD_some,lookup_dataProgram] at h
  split at h <;> try contradiction
  rename_i j ys v
  cases e : find (as.map Instance.family) j with
  | none => simp [e] at h
  | some r =>
    obtain ⟨_,rfl,_⟩ := selected e
    have spine : f = applyArgs (head r.key.level) ys := from_view v
    rw [spine]
    exact runningElim e (by simpa [e,dataCode] using h)

end Linea.Core.Mixed.Runtime
