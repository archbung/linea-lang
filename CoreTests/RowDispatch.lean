import CoreTests.RowReference
import Linea.Core.ErasedDispatch

/-! Replay dispatch before admission. `step_eq` and `root_eq` compare the
whole option, including failure on open or malformed calls. The equations
share the term operations for viewing and building spines, substituting
indices and erasing terms. They select rules and consume rows independently. -/
namespace RowDispatch
open Linea.Core
open Linea.Core.Dispatch (Args view applyArgs head)
open Linea.Core.Runtime (dummy erase)

variable {d k n : Nat} {b : Bool}

def methodGrade (D : Family d) : Grade :=
  if D.ctors.any (fun c => RowReference.recursive c.fields) then .many else .one

theorem methodGrade_eq (D : Family d) : methodGrade D = D.methodGrade := by
  have recursive : D.ctors.any (fun c => RowReference.recursive c.fields) = D.recursive := by
    simp only [Family.recursive, RowReference.recursive_direct]
  rw [methodGrade, recursive, Family.methodGrade]

def fieldGrades {k} : Fields d b k → List Grade
  | .result _ => []
  | .field q _ rest | .child q _ rest => q :: fieldGrades rest

theorem fieldGrades_eq (fs : Fields d b k) : fieldGrades fs = Dispatch.fieldGrades fs := by
  induction fs <;> simp only [fieldGrades, Dispatch.fieldGrades, *]

def elimGrades (D : Family d) :=
  List.replicate (D.arity+1) Grade.zero ++ List.replicate D.ctors.length (methodGrade D) ++
    (if D.index.isSome then [.zero] else [])

theorem elimGrades_eq (D : Family d) : elimGrades D = Dispatch.elimGrades D := by
  rw [elimGrades, methodGrade_eq, Dispatch.elimGrades]

def ctorGrades (D : Family d) (c : D.Ctor) :=
  List.replicate D.arity Grade.zero ++ fieldGrades c.fields

theorem ctorGrades_eq (D : Family d) (c : D.Ctor) :
    ctorGrades D c = Dispatch.ctorGrades D c := by
  rw [ctorGrades, fieldGrades_eq, Dispatch.ctorGrades]

/-- A child consumes one argument but supplies two to the method. The
recursive call uses the field environment before adding that child. -/
def supply (g : Grade) {k} (recursor method : Term (d+n)) (env : Subst (d+k) (d+n)) :
    Fields d b k → Args (d+n) → Term (d+n)
  | .field q _ rest, (_,x) :: xs =>
    supply g (k := k+1) recursor (.app (g.times q) method x) (Slot.cons x env) rest xs
  | .child q i rest, (_,x) :: xs =>
    let child := Term.app (if g = .many then g.times q else .zero) method x
    let answer := Term.app g (i.applyTo recursor env) x
    supply g (k := k+1) recursor (.app (g.times q) child answer) (Slot.cons x env) rest xs
  | _, _ => method

theorem supply_eq (D : Family d) (r f : Term (d+n)) (env : Subst (d+k) (d+n))
    (fs : Fields d b k) (xs : Args (d+n)) :
    supply D.primary.grade r f env fs xs = Dispatch.supply D r f env fs xs := by
  induction fs generalizing f xs with
  | result => cases xs <;> rfl
  | field _ _ _ ih | child _ _ _ ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [supply, Dispatch.supply]
      exact ih _ _ _

def arg (xs : Args k) (i : Nat) := (xs[i]?.map Prod.snd).getD (.univ 0)

def parameters (k : Nat) (xs : Args (d+n)) : Subst (d+k) (d+n) :=
  Subst.ofLocals (Nat.le_refl d) (fun j => arg xs (k-1-j.val))

def contract (r : Rule d) (c : r.owner.Ctor) (xs ys : Args (d+n)) :=
  let D := r.owner
  let recursor := applyArgs r.slot.1.term (xs.take (D.arity+1+D.ctors.length))
  let choice := D.ctors.findIdx (fun a => a.key.level.val == c.key.level.val)
  let method := arg xs (D.arity+1+choice)
  supply r.slot.2.grade recursor method (parameters D.arity ys) c.fields (ys.drop D.arity)

theorem contract_eq (r : Rule d) (c : r.owner.Ctor) (xs ys : Args (d+n)) :
    contract r c xs ys = Dispatch.contract r c xs ys := by
  unfold contract Dispatch.contract
  exact supply_eq r.scheme _ _ _ _ _

/-- Duplicate levels can occur before admission. Search in declaration
order, checking a family's primary slot before its additional slots. -/
def find (ds : Families d) (j : Fin d) : Option (Rule d) :=
  let rules := ds.flatMap fun D => ((D.elim, D.primary) :: D.additional).map (Rule.mk D)
  rules.find? (fun r => r.slot.1.level.val == j.val)

theorem find_eq (ds : Families d) (j : Fin d) : find ds j = Dispatch.find ds j := rfl

def pick (D : Family d) (j : Fin d) :=
  D.ctors.find? (fun c => c.key.level.val == j.val)

theorem pick_eq (D : Family d) (j : Fin d) : pick D j = Dispatch.pick D j := rfl

def fire (r : Rule d) (a : Fin d) (q : Grade) (xs ys : Args (d+n)) :=
  match pick r.owner a with
  | none => none
  | some c =>
    if q = r.slot.2.grade ∧ xs.map Prod.fst = elimGrades r.owner ∧
        ys.map Prod.fst = ctorGrades r.owner c then some (contract r c xs ys)
    else none

theorem fire_eq (r : Rule d) (a : Fin d) (q : Grade) (xs ys : Args (d+n)) :
    fire r a q xs ys = Dispatch.fire r a q xs ys := by
  unfold fire Dispatch.fire
  rw [pick_eq]
  cases Dispatch.pick r.owner a with
  | none => rfl
  | some c => simp only [elimGrades_eq, ctorGrades_eq, contract_eq]

def step (ds : Families d) : Term (d+n) → Option (Term (d+n))
  | .app q f x =>
    match view (d := d) f [], view (d := d) x [] with
    | some (e, xs), some (a, ys) =>
      match find ds e with
      | none => none
      | some r => fire r a q xs ys
    | _, _ => none
  | _ => none

theorem step_eq (ds : Families d) (x : Term (d+n)) : step ds x = Dispatch.step ds x := by
  cases x with
  | app q f x =>
    rw [step, Dispatch.step]
    cases view (d := d) f [] with
    | none => rfl
    | some e =>
      obtain ⟨j, xs⟩ := e
      cases view (d := d) x [] with
      | none => rfl
      | some a =>
        obtain ⟨i, ys⟩ := a
        simp only [find_eq]
        cases Dispatch.find ds j with
        | none => rfl
        | some r => exact fire_eq r i q xs ys
  | _ => rfl

def patch (ds : Families d) : Term (d+n) → Term (d+n)
  | .app .zero f _ =>
    let tag := do
      let (j,_) ← view (d := d) f []
      let rule ← find ds j
      let ctor ← rule.owner.ctors.head?
      return applyArgs (head ctor.key.level) (List.replicate rule.owner.arity (.zero,dummy))
    .app .zero f (tag.getD dummy)
  | t => t

theorem patch_eq (ds : Families d) (x : Term (d+n)) : patch ds x = Runtime.patch ds x := by
  cases x with
  | app q => cases q <;> rfl
  | _ => rfl

def root (ds : Families d) (x : Term (d+n)) := (step ds (patch ds x)).map erase

theorem root_eq (ds : Families d) (x : Term (d+n)) : root ds x = Runtime.root ds x := by
  rw [root, patch_eq, step_eq, Runtime.root]

end RowDispatch
