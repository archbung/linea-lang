import Linea.Core.Spine

/-! A finite allocation. A data instance is identified by
its declaration origin and complete evaluated level tuple. Carrier
and level positions count from the start of their respective lists. -/
namespace Linea.Core.Mixed
open Dispatch
variable {d n : Nat}

structure InstanceId where
  origin : Nat
  levels : List Nat
  deriving DecidableEq

structure Instance (d : Nat) where
  id : InstanceId
  family : Family d

abbrev Catalog (d : Nat) := List (Instance d)

def resolve (cat : Catalog d) (id : InstanceId) : Option (Family d) :=
  (cat.find? (fun i => decide (i.id = id))).map Instance.family

structure Layer (d k : Nat) where
  target : InstanceId
  levelSlot : Nat
  carrier : Nat
  args : List (Term (d+k))
  selector : Option (Term (d+k)) := none

def Layer.source {k : Nat} (L : Layer d k) (v : Nat) : InstanceId :=
  { L.target with levels := L.target.levels.set L.levelSlot v }

def Layer.actuals {k : Nat} (L : Layer d k) (s : Subst (d+k) (d+n)) (X : Term (d+n)) :
    Args (d+n) :=
  let fixed := L.args.map fun a => (Grade.zero, a.subst s)
  fixed.take L.carrier ++ [(.zero,X)] ++ fixed.drop L.carrier

def Layer.apply {k : Nat} (L : Layer d k) (D : Family d) (s : Subst (d+k) (d+n))
    (X : Term (d+n)) : Term (d+n) :=
  let h := applyArgs D.key.term (L.actuals s X)
  match L.selector with
  | none => h
  | some i => .app .zero h (i.subst s)

inductive Result (d : Nat) (indexed : Bool) : Nat → Type where
  | fixed : Term (d+k) → Result d indexed k
  | direct : Index d indexed k → Result d indexed k
  | layer : Layer d k → Result d indexed k
  | request : Grade → Term (d+k) → Result d indexed (k+1) → Result d indexed k

structure Method (d : Nat) (indexed : Bool) (k : Nat) where
  key : Key d
  grade : Grade
  result : Result d indexed k

structure Intro (d : Nat) where
  key : Key d
  level : Nat

def depth (k : Nat) (b : Bool) := if b then k+1 else k

structure Receiver (d : Nat) where
  id : InstanceId
  key : Key d
  arity : Nat
  params : Parameters d arity
  index : Option (Term (d+arity))
  level : Nat
  methods : List (Method d index.isSome (depth arity index.isSome))
  roll : Key d
  intros : List (Intro d)

inductive Block (d : Nat) where
  | data : Instance d → Block d
  | codata : Receiver d → Block d

end Linea.Core.Mixed

/-- Declaration order is shared by data and codata. -/
abbrev Linea.Core.Library (d : Nat) := List (Linea.Core.Mixed.Block d)

namespace Linea.Core.Mixed
variable {d : Nat}

def catalog (ds : Library d) : Catalog d :=
  ds.filterMap fun
    | .data a => some a
    | .codata _ => none

def linearMode (D : Family d) (answer : Nat) : Option (Rule d) :=
  D.rules.find? fun r => r.scrut == .one && r.scheme.resultLevel == answer

end Linea.Core.Mixed
