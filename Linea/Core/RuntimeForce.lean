import Linea.Core.Observe

/-! Name evaluation may demand the scrutinee only after the eliminator
has received its entire method group. This matters when an arm spends
an external linear slot also needed by another arm. -/
namespace Linea.Core.Runtime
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

theorem runningElim {r : Rule d} (sel : find ds r.key.level = some r)
    (grades : xs.map Prod.fst = elimGrades r.owner) :
    Running ds.signature (applyArgs (head r.key.level) xs) := by
  have choice : ds.signature.choice r.key.level = r.owner.group := by
    simp [Library.signature,sel]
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

theorem force_name_running (h : force ds .name f = true) : Running ds.signature f := by
  simp only [force] at h
  split at h <;> try contradiction
  rename_i j ys v
  split at h <;> try contradiction
  rename_i r sel
  obtain ⟨_,rfl,_⟩ := selected sel
  have eq : f = applyArgs (head r.key.level) ys := from_view v
  rw [eq]
  exact runningElim sel (eq_of_beq h)

end Linea.Core.Runtime
