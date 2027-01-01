import Linea.Core.Shape
import Linea.Core.Mixed.ObserveTypedObserver
import Linea.Core.Mixed.ObserveTypedTransition

/-! Record a generated slot's remaining grades and the carrier it
produces or consumes. The observer and eliminator stop just before
the distinguished input. A well-typed application to a closed normal
argument computes on a loaded table. -/
namespace Linea.Core.Mixed.Canonical
open Dispatch (Args applyArgs head apply_subst)
open Observation
variable {d n m : Nat}

inductive End (d : Nat) where
  | sort
  | output (j : Fin d)
  | input (j : Fin d) (q : Grade)

inductive Shape : End d → List Grade → {n : Nat} → Term (d+n) → Prop where
  | more {n q z qs} {A : Term (d+n)} {T : Term (d+(n+1))} :
      Shape z qs T → Shape z (q :: qs) (.pi q A T)
  | sort {n i : Nat} : Shape (n := n) .sort [] (.univ i)
  | output {n : Nat} {j : Fin d} {xs : Args (d+n)} :
      Shape (.output j) [] (applyArgs (head j) xs)
  | input {n : Nat} {j : Fin d} {q} {xs : Args (d+n)} {T : Term (d+(n+1))} :
      Shape (.input j q) [] (.pi q (applyArgs (head j) xs) T)

variable {z : End d} {qs : List Grade} {x : Term (d+n)}

theorem Shape.sub (h : Shape z qs x) {s : Subst (d+n) (d+m)} (p : Fixed s) :
    Shape z qs (x.subst s) := by
  induction h generalizing m with
  | more _ ih => exact .more (ih p.lift)
  | sort => exact .sort
  | @output _ j xs =>
    rw [apply_subst,head,Term.subst,p j]
    exact .output
  | @input _ j _ xs =>
    rw [Term.subst,apply_subst,head,Term.subst,p j]
    exact .input

theorem Shape.weaken (h : Shape z qs x) : Shape (n := n+1) z qs x.weaken := by
  rw [Term.weaken,Term.rename_eq_subst]
  exact h.sub Ren.fixed_succ.images

theorem Shape.bind (p : Parameters d n) (h : Shape z qs x) :
    Shape (n := 0) z (List.replicate n .zero ++ qs) (p.bind x) := by
  induction p generalizing qs with
  | nil => exact h
  | snoc p a ih =>
    rw [List.replicate_succ',List.append_assoc]
    exact ih (.more h)

def endpoint : Core.Canonical.End d → End d
  | .sort => .sort
  | .data D => .output D.key.level
  | .scrut D => .input D.key.level D.scrut

/-- Reuse the data signatures, including their dependent field shapes. -/
theorem ofData {e : Core.Canonical.End d} (h : Core.Canonical.Shape e qs x) :
    Shape (endpoint e) qs x := by
  induction h with
  | more _ ih => exact .more ih
  | sort => exact .sort
  | data => exact .output
  | scrut => exact .input

private theorem methods {α : Type} (ms : List α) (q : Grade) (A : α → Term (d+n))
    (h : Shape z qs x) :
    Shape z (List.replicate ms.length q ++ qs)
      (ms.foldr (fun a t => Term.pi q (A a) t.weaken) x) := by
  induction ms with
  | nil => exact h
  | cons _ _ ih =>
    rw [List.length_cons,List.replicate_succ,List.cons_append,List.foldr_cons]
    exact .more ih.weaken

theorem receiver (B : Receiver d) :
    Shape (n := 0) (d := d) .sort (observerGrades B) (receiverType B) := by
  rw [receiverEq,observerGrades,← List.append_nil (List.replicate _ _)]
  exact Shape.bind _ .sort

theorem observer (cat : Catalog d) (B : Receiver d)
    (a : Method d B.index.isSome (depth B.arity B.index.isSome)) :
    Shape (n := 0) (.input B.key.level a.grade) (observerGrades B) (observerType cat B a) := by
  rw [observerEq,observerGrades,← List.append_nil (List.replicate _ _)]
  apply Shape.bind
  have e := domainApply (B := B) Subst.preserves_id
  rw [Term.subst_var] at e
  rw [e]
  exact .input

theorem roll (cat : Catalog d) (B : Receiver d) :
    Shape (n := 0) (.output B.key.level) (rollGrades B) (rollType cat B) := by
  rw [rollEq,rollGrades]
  apply Shape.bind
  rw [← List.append_nil (List.replicate _ _)]
  apply methods
  have e := domainApply (B := B) Subst.preserves_id
  rw [Term.subst_var] at e
  rw [e]
  exact .output

private theorem finishShape (B : Receiver d) (a : Option (Term (d+B.arity))) :
    Shape (n := B.arity+1) (.output B.key.level)
      ((if a.isSome then [.zero] else []) ++ [.one]) (finish (d := d) B.head a) := by
  have base : Shape (n := B.arity) (.output B.key.level) [] B.head := by
    have e := Parameters.applied B.params B.key.term (s := Term.var)
    rw [Receiver.head]
    rw [Term.subst_var] at e
    rw [e]
    exact .output
  cases a with
  | none =>
    rw [finish,Term.subst_var]
    exact .more base.weaken.weaken
  | some J =>
    rw [finish,← Term.rename_eq_subst B.head.weaken]
    apply Shape.more
    apply Shape.more
    apply Shape.weaken (d := d) (n := B.arity+2)
    have applied {k : Nat} {j : Fin d} {R : Term (d+k)}
        (h : Shape (.output j) [] R) (t : Term (d+k)) :
        Shape (.output j) [] (.app .zero R t) := by
      cases h with
      | @output _ _ xs =>
        have g := Shape.output (j := j) (xs := xs ++ [(.zero,t)])
        rw [Dispatch.append] at g
        exact g
    exact applied base.weaken.weaken _

theorem intro (cat : Catalog d) (B : Receiver d) (i : Intro d) :
    Shape (n := 0) (.output B.key.level) (introGrades B) (introType cat B i) := by
  rw [introEq,introGrades,List.replicate_succ',List.append_assoc,List.append_assoc,
    List.append_assoc,List.singleton_append]
  exact Shape.bind _ (.more (methods _ _ _ (finishShape B B.index)))

end Linea.Core.Mixed.Canonical
