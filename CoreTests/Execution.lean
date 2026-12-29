import CoreTests.Prelude
import Linea.Explicit

namespace Tests.Execution
open Linea.Core Linea.Explicit Tests.Prelude

private def roundTrip (src : String) : Bool := Id.run do
  let .ok x := parse env src.toUTF8 | return false
  let .ok y := parse env (printRequest env x).toUTF8 | return false
  return x.term == y.term && x.expected == y.expected

#guard roundTrip "Type 12 : Type 13"
#guard roundTrip "(\\ (%0 x : Type 1) -> (\\ (%1 x : x) -> x)) : Type 0"
#guard roundTrip "(\\ (%w Nat : Type 0) -> (\\ (%0 y : Nat) -> Nat)) : Type 1"
#guard roundTrip "(Vec.Nil %0 Nat) : ((Vec %0 Nat) %0 Nat.Zero)"
#guard roundTrip "(List.Nil %0 Bit) : (List %0 Bit)"
#guard roundTrip "(forall (%0 A : Type 0) -> (forall (%1 x : A) -> A)) : Type 1"

private def parsesAs (src : String) (t : T 0) : Bool :=
  match parse env src.toUTF8 with
  | .ok x => x.term == t
  | .error _ => false

#guard parsesAs "(\\ (%0 a : Type 1) -> (\\ (%1 a : a) -> a)) : Type 0"
  (.lam .zero (.univ 1) (.lam .one (.var 0) (.var 0)))
#guard parsesAs "(\\ (%1 x : Nat) -> (\\ (%0 y : Nat) -> x)) : Nat"
  (.lam .one (g "Nat") (.lam .zero (g (n := 1) "Nat") (.var 1)))

private def fails (src : String) (kind : Linea.Surface.Category) : Bool :=
  match parse env src.toUTF8 with
  | .error e => decide (e.category = kind)
  | .ok _ => false

#guard fails "x : Nat" .scope
#guard fails "(\\ (%1 a : a) -> a) : Nat" .scope
#guard fails "Nil : Nat" .scope
#guard fails "Type : Type 1" .grammar
#guard fails "Type 0 : Type 1 junk" .grammar
#guard fails "(Nat.Succ Nat.Zero) : Nat" .grammar
#guard fails "(\\ (%2 x : Nat) -> x) : Nat" .grammar
#guard fails "Nat.Zero :" .grammar

private def trial (src : String) (cf : Nat) (ef : Option Nat) (want : Report)
    (entries : Nat) : Bool := Id.run do
  let .ok r := parse env src.toUTF8 | return false
  let action : StateM Nat Report := run env r cf ef (modify (· + 1))
  let (result,count) := action.run 0
  return decide (result = want ∧ count = entries)

private def add := include_str "../examples/add.core"
#guard roundTrip add
#guard trial add 128 none .accepted 0
#guard trial add 0 (some 128) .checkExhausted 0
#guard trial add 128 (some 10) .evalExhausted 1
#guard trial add 128 (some 11) (.normal "(Succ %1 (Succ %1 (Succ %1 Zero)))" (some 3)) 1
#guard trial "Nat.Zero : Nat" 128 (some 0) .evalExhausted 1
#guard trial "Nat.Zero : Nat" 128 (some 1) (.normal "Zero" (some 0)) 1
#guard trial "Type 3 : Type 4" 128 (some 1) (.normal "Type 3" none) 1
#guard trial "((\\ (%1 x : Nat) -> Nat.Zero) %1 Nat.Zero) : Nat" 128 (some 128) .rejected 0
#guard trial "((\\ (%0 x : Nat) -> Nat.Zero) %0 Bit.On) : Nat" 128 (some 128) .rejected 0
#guard trial "(Nat.Succ %0 Nat.Zero) : Nat" 128 (some 128) .rejected 0

-- The untyped normalizer can compute a result for a rejected request.
-- The typed equality query also leaves payment unchecked.
#guard Id.run do
  let .ok r := parse env "((\\ (%1 x : Nat) -> Nat.Zero) %1 Nat.Zero) : Nat".toUTF8
    | return false
  let zero : T 0 := g "Nat.Zero"
  return Checker.verdict (Checker.tryEqual families 128 .empty r.term zero r.expected) == .accepted &&
    (Checker.search families (n := 0) r.term 2).any (fun v => v.val == zero)

private def erased := "((\\ (%0 x : Nat) -> Zero) %0 ((\\ (%1 y : Nat) -> y) %1 Zero)) : Nat"
#guard trial erased 128 (some 2) .evalExhausted 1
#guard trial erased 128 (some 3) (.normal "Zero" (some 0)) 1

end Tests.Execution
