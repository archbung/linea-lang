import CoreTests.Prelude
import Linea.Explicit

namespace Tests.Execution
open Linea.Core Linea.Explicit Tests.Prelude

private def roundTrip (src : String) : Bool := Id.run do
  let .ok x := parse env src.toUTF8 | return false
  let .ok y := parse env (printRequest env x).toUTF8 | return false
  return x.term == y.term && x.expected == y.expected

#guard roundTrip "Type 12 : Type 13"
-- Surface keywords remain available in explicit Core.
#guard roundTrip "(\\ (%1 case : Nat) -> case) : (forall (%1 of : Nat) -> Nat)"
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

#guard roundTrip "Bit.On : Bit"
#guard match parse env "Bit.Oon : Bit".toUTF8 with
  | .error d => decide (d = ⟨.scope,⟨1,1,7⟩,"unknown name 'Bit.Oon'",none⟩)
  | _ => false
#guard match parse env "Bti.On : Bit".toUTF8 with
  | .error d => decide (d.site = ⟨1,1,6⟩)
  | _ => false
#guard fails "x : Nat" .scope
#guard fails "(\\ (%1 a : a) -> a) : Nat" .scope
#guard fails "Nil : Nat" .scope
#guard fails "Type : Type 1" .grammar
#guard fails "Type 0 : Type 1 junk" .grammar
#guard fails "(Nat.Succ Nat.Zero) : Nat" .grammar
#guard fails "(\\ (%2 x : Nat) -> x) : Nat" .grammar
#guard fails "Nat.Zero :" .grammar

private def trial (src : String) (cf : Option Nat) (mode : Mode) (want : Report)
    (entries : Nat) : Bool := Id.run do
  let .ok r := parse env src.toUTF8 | return false
  let action : StateM Nat Report := run env r cf mode (modify (· + 1))
  let (result,count) := action.run 0
  return decide (result = want ∧ count = entries)

private def bounded (src : String) (cf ef : Nat) :=
  trial src (some cf) (.eval (some ef))

private def add := include_str "../examples/add.core"
#guard roundTrip add
#guard trial add none .check .accepted 0
#guard trial add (some 128) .check .accepted 0
#guard trial add none (.eval none) (.normal "(Succ %1 (Succ %1 (Succ %1 Zero)))" (some 3)) 1
#guard bounded add 0 128 .checkExhausted 0
#guard bounded add 128 10 .evalExhausted 1
#guard bounded add 128 11 (.normal "(Succ %1 (Succ %1 (Succ %1 Zero)))" (some 3)) 1
#guard bounded "Nat.Zero : Nat" 128 0 .evalExhausted 1
#guard bounded "Nat.Zero : Nat" 128 1 (.normal "Zero" (some 0)) 1
#guard bounded "Type 3 : Type 4" 128 1 (.normal "Type 3" none) 1

private def rejected (src : String) :=
  trial src none (.eval none) .rejected 0 && bounded src 128 128 .rejected 0

#guard rejected "((\\ (%1 x : Nat) -> Nat.Zero) %1 Nat.Zero) : Nat"
#guard rejected "((\\ (%0 x : Nat) -> Nat.Zero) %0 Bit.On) : Nat"
#guard rejected "(Nat.Succ %0 Nat.Zero) : Nat"
-- Self-application loops under raw β. The checker rejects it before evaluation.
#guard rejected "((\\ (%w x : Nat) -> (x %w x)) %w (\\ (%w x : Nat) -> (x %w x))) : Nat"

-- The vector length is unknown under the binder. Conversion reduces
-- the identity at n without treating n as a particular numeral.
private def vector := "(\\ (%0 n : Nat) -> (\\ (%1 xs : ((Vec %0 Bit) %0 n)) -> xs))"
private def atIndex (index : String) := vector ++ " : (forall (%0 n : Nat) -> " ++
  "(forall (%1 xs : ((Vec %0 Bit) %0 n)) -> ((Vec %0 Bit) %0 " ++ index ++ ")))"
#guard trial (atIndex "((\\ (%1 y : Nat) -> y) %1 n)") none .check .accepted 0
#guard rejected (atIndex "Zero")

-- The untyped normalizer can compute a result for a rejected request.
-- The typed equality query also leaves payment unchecked.
#guard Id.run do
  let .ok r := parse env "((\\ (%1 x : Nat) -> Nat.Zero) %1 Nat.Zero) : Nat".toUTF8
    | return false
  let zero : T 0 := g "Nat.Zero"
  return Checker.verdict (some (Checker.equal families .empty r.term zero r.expected)) == .accepted &&
    Checker.verdict (Checker.tryEqual families 128 .empty r.term zero r.expected) == .accepted &&
    (Checker.search families (n := 0) r.term 2).any (fun v => v.val == zero)

private def erased := "((\\ (%0 x : Nat) -> Zero) %0 ((\\ (%1 y : Nat) -> y) %1 Zero)) : Nat"
#guard bounded erased 128 2 .evalExhausted 1
#guard bounded erased 128 3 (.normal "Zero" (some 0)) 1

end Tests.Execution
