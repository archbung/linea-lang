import Linea.Core.Spine
import Linea.Core.Growth

/-! Raw observation and data rules share a pair of graded spines.
The producer and observer argument lists instantiate a scoped body.
The compiler generates these bodies from declarations. -/
namespace Linea.Core.Mixed
open Dispatch
variable {d e n : Nat}

structure Arm (d : Nat) where
  key : Fin d
  grades : List Grade
  arity : Nat
  body : Term (d+arity)

structure Code (d : Nat) where
  key : Fin d
  grade : Grade
  grades : List Grade
  arms : List (Arm d)

abbrev Program (d : Nat) := List (Code d)

def lookup (ds : Program d) (j : Fin d) : Option (Code d) :=
  ds.find? (fun c => c.key.val == j.val)

def select (r : Code d) (a : Fin d) : Option (Arm d) :=
  r.arms.find? (fun c => c.key.val == a.val)

def Arm.run (c : Arm d) (xs ys : Args (d+n)) : Term (d+n) :=
  c.body.subst (parameters c.arity (xs ++ ys))

def fire (r : Code d) (a : Fin d) (q : Grade) (xs ys : Args (d+n)) :=
  match select r a with
  | none => none
  | some c =>
    if q = r.grade ∧ xs.map Prod.fst = r.grades ∧ ys.map Prod.fst = c.grades
    then some (c.run xs ys)
    else none

def step (ds : Program d) : Term (d+n) → Option (Term (d+n))
  | .app q f x =>
    match view (d := d) f [], view (d := d) x [] with
    | some (e, xs), some (a, ys) =>
      match lookup ds e with
      | none => none
      | some r => fire r a q xs ys
    | _, _ => none
  | _ => none

def separated (ds : Program d) : Bool :=
  ds.all fun r => r.arms.all fun c => (lookup ds c.key).isNone

def Arm.grow (h : d ≤ e) (a : Arm d) : Arm e :=
  ⟨a.key.castLE h, a.grades, a.arity, a.body.grow h⟩

def Code.grow (h : d ≤ e) (r : Code d) : Code e :=
  ⟨r.key.castLE h, r.grade, r.grades, r.arms.map (Arm.grow h)⟩

def grow (h : d ≤ e) (ds : Program d) : Program e :=
  ds.map (Code.grow h)

end Linea.Core.Mixed
