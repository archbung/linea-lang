import Linea.Core.Lookup
import Linea.Core.Recovery

/-! Follow the remaining binder grades in the generated types. For an
eliminator the last binder is special. At that point the argument must
be data for the same family, so a closed normal call cannot continue. -/
namespace Linea.Core
open Dispatch
variable {d n k m : Nat} {D : Family d} {b : Bool}

/-- No compatible step anywhere, including annotations and binder bodies. -/
def Normal (ds : Families d) (x : Term (d+n)) := ∀ ⦃y⦄, Step ds x y → False

theorem Normal.stop {ds : Families d} {x y : Term (d+n)} (h : Normal ds x) (e : Steps ds x y) :
    x = y := by
  induction e with
  | nil => rfl
  | snoc _ r ih => subst ih; exact (h r).elim

/-- All arguments are present, including erased parameters and fields. -/
def Value (D : Family d) (x : Term (d+n)) :=
  ∃ c ∈ D.ctors, ∃ xs : Args (d+n), x = applyArgs (head c.key.level) xs ∧
    xs.map Prod.fst = ctorGrades D c

namespace Canonical

inductive End (d : Nat) where
  | sort
  | data (D : Family d)
  | scrut (D : Family d)

inductive Shape : End d → List Grade → {n : Nat} → Term (d+n) → Prop where
  | more {n q z qs} {A : Term (d+n)} {B : Term (d+(n+1))} :
      Shape z qs B → Shape z (q :: qs) (.pi q A B)
  | sort {n i : Nat} : Shape (n := n) .sort [] (.univ i)
  | data {n : Nat} {D : Family d} {xs : Args (d+n)} :
      Shape (.data D) [] (applyArgs (head D.key.level) xs)
  | scrut {n : Nat} {D : Family d} {xs : Args (d+n)} {B : Term (d+(n+1))} :
      Shape (.scrut D) [] (.pi D.scrut (applyArgs (head D.key.level) xs) B)

variable {z : End d} {qs : List Grade} {x : Term (d+n)}

theorem Shape.sub (h : Shape z qs x) {s : Subst (d+n) (d+m)} (p : Fixed s) :
    Shape z qs (x.subst s) := by
  induction h generalizing m with
  | more _ ih => exact .more (ih p.lift)
  | sort => exact .sort
  | @data _ D xs =>
    rw [apply_subst,head,Term.subst,p D.key.level]
    exact .data
  | @scrut _ D xs =>
    rw [Term.subst,apply_subst,head,Term.subst,p D.key.level]
    exact .scrut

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

theorem base (D : Family d) : Shape (.data D) [] (D.head D.key) := by
  have e := D.head_sub D.key (n := D.arity) Subst.preserves_id
  rw [Term.subst_var] at e
  rw [e]
  exact .data

theorem constructor (fs : Fields d b k) {F : Term (d+k)} (h : Shape (.data D) [] F) :
    Shape (.data D) (fieldGrades fs) (fs.ctor F) := by
  induction fs with
  | result i =>
    cases h with
    | @data _ _ xs =>
      cases i with
      | none => exact .data
      | atTerm a =>
        rw [Fields.ctor,Index.applyTo,Term.subst_var]
        have r := Shape.data (D := D) (xs := xs ++ [(.zero,a)])
        rw [Dispatch.append] at r
        exact r
  | field _ _ _ ih | child _ _ _ ih => exact .more (ih h.weaken)

theorem methods (D : Family d) (cs : List D.Ctor)
    {s : Subst (d+D.arity) (d+n)} (p : Fixed s) (P : Term (d+n)) :
    Shape (.scrut D) (List.replicate cs.length D.methodGrade ++
      (if D.index.isSome then [.zero] else [])) (D.methods s P cs) := by
  induction cs with
  | nil =>
    have h := (base D).sub p
    rw [Family.methods,Family.result_eq]
    generalize (D.head D.key).subst s = G at h ⊢
    cases h with
    | @data _ _ xs =>
      cases D.index with
      | none => exact .scrut
      | some i =>
        have w := (Shape.data (D := D) (xs := xs)).weaken
        generalize eq : (applyArgs (head D.key.level) xs).weaken = G at w
        simp only [List.length_nil,List.replicate_zero,List.nil_append,Option.isSome_some,
          ite_true,resultAt,eq]
        apply Shape.more
        cases w with
        | @data _ _ ys =>
          rw [show Term.app .zero (applyArgs (head D.key.level) ys) (.var 0) =
            applyArgs (head D.key.level) (ys ++ [(.zero,.var 0)]) by rw [Dispatch.append]; rfl]
          exact .scrut
  | cons c cs ih =>
    rw [Family.methods,List.length_cons,List.replicate_succ,List.cons_append]
    exact .more ih.weaken

theorem eliminator (D : Family d) :
    Shape (n := 0) (.scrut D) (elimGrades D) D.eliminatorType := by
  rw [elimGrades,List.replicate_succ',List.append_assoc,List.append_assoc]
  exact Shape.bind D.params (.more (methods D D.ctors Ren.fixed_succ.images _))

end Canonical
end Linea.Core
