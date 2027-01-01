import Linea.Library

/-! A checked target can still use the wrong written operand. -/
namespace Tests.Run
open Linea.Core Linea.Surface

local instance : BEq String := ⟨fun a b => decide (a = b)⟩

-- Keep the written arguments independent of both the proposed route and
-- the endpoints in its proof. Only the two named fields are eligible here.
private def written (x y a b : String) : Option (Nat × Nat) := do
  if x == y then none else
    let site := fun z => if z == y then some 0 else if z == x then some 1 else none
    return (← site a, ← site b)

-- Inspect the two argument slots in the linear method of Pair.elim.
private def slots (t : Term d) : Option (Nat × Nat) := do
  let .lam .one _ (.app .one (.app .one _ (.lam .one _ (.lam .one _
      (.app .one (.app .one _ (.var a)) (.var b))))) (.var _)) := t | none
  return (a.val,b.val)

private def transpose (t : Term d) : Option (Term d) := do
  let .lam .one sig (.app .one (.app .one f (.lam .one u (.lam .one v
      (.app .one (.app .one pair a) b)))) p) := t | none
  return .lam .one sig (.app .one (.app .one f (.lam .one u (.lam .one v
    (.app .one (.app .one pair b) a)))) p)

private def trial (x y a b : String) : Bool := Id.run do
  let some order := written x y a b | return false
  let route := fun name left right =>
    s!"{name} : %1 Bits -> Bits\n{name} p = Pair.elim Bit Bit (\\_ -> Bits) " ++
    s!"(\\{x} {y} -> bitsPair {left} {right}) p\n"
  let law := fun name fn left right =>
    s!"{name} : (%0 {x} : Bit) -> (%0 {y} : Bit) -> " ++
    s!"Id Bits ({fn} (bitsPair {x} {y})) (bitsPair {left} {right})\n" ++
    s!"{name} {x} {y} = " ++ "Refl {Bits} {bitsPair " ++ left ++ " " ++ right ++ "}\n"
  let program := "Bits : Type\nBits = Pair Bit Bit\n" ++
    "bitsPair : %1 Bit -> %1 Bit -> Bits\nbitsPair x y = mkPair Bit Bit x y\n"
  let .ok s := Linea.Library.check (program ++ route "route" a b ++ law "law" "route" a b ++
      route "other" b a ++ law "changed" "other" b a) | return false
  let some good := s.definitions.lookup "route" | return false
  let some other := s.definitions.lookup "other" | return false
  let some wrong := transpose good.term | return false
  -- The original type and budget accept the mutation. The producer can
  -- even supply a valid proof if it changes the expected argument order too.
  let .isTrue _ := Checker.check s.env.library .empty wrong good.type Budget.empty | return false
  let .error (.invalid why) := s.checkBytes (law "fixed" "other" a b).toUTF8 | return false
  return decide (why.category = .typing) && wrong == other.term && good.type == other.type &&
    slots good.term == some order && slots wrong == some (order.2,order.1) &&
    slots wrong != some order

#guard trial "x" "y" "y" "x"
#guard trial "first" "last" "last" "first"
-- The first field shadows the outer pair p inside the method.
#guard trial "p" "y" "y" "p"
#guard trial "x" "y" "x" "y"

-- Negating both inputs mimics exchange on the two unequal pairs.
-- Keep an equal-pair observation and the open law independent of the body.
#guard Id.run do
  let .ok s := Linea.Library.check "
Bits : Type
Bits = Pair Bit Bit
flip : %1 Bit -> Bit
flip b = Bit.elim (\\_ -> Bit) On Off b
bitsPair : %1 Bit -> %1 Bit -> Bits
bitsPair x y = mkPair Bit Bit x y
both : %1 Bit -> %1 Bit -> Bits
both x y = bitsPair (flip x) (flip y)
_ : Id Bits (both Off On) (bitsPair On Off)
_ = Refl {Bits} {bitsPair On Off}
_ : Id Bits (both On Off) (bitsPair Off On)
_ = Refl {Bits} {bitsPair Off On}
" | return false
  let .error (.invalid d) := s.checkBytes
    "_ : Id Bits (both On On) (bitsPair On On)\n_ = Refl {Bits} {bitsPair On On}".toUTF8
    | return false
  let .error (.invalid e) := s.checkBytes
    ("_ : (%0 x : Bit) -> (%0 y : Bit) -> Id Bits (both x y) (bitsPair y x)\n" ++
     "_ x y = Refl {Bits} {bitsPair y x}").toUTF8 | return false
  return decide (d.category = .typing ∧ e.category = .typing)

-- Comments, indented continuations and closed requests share one parser.
#guard match Linea.Library.check
    "-- #run unknown\n{- #run bad -}\n#run singleton Bit\n  Off\n#run Succ Zero\n" with
  | .ok s => s.results == ["Vec.Cons Bit Zero Off (Vec.Nil Bit)", "Succ Zero"]
  | _ => false

private def problemAt (text : String) (category : Category) (site : Span) : Bool :=
  match Linea.Library.check text with
  | .error (.invalid d) => decide (d.category = category ∧ d.site = site)
  | _ => false

#guard problemAt "#run" .grammar ⟨1,5,1⟩
#guard problemAt "#run Zero\nf : Nat\nf = Zero" .grammar ⟨2,1,1⟩
#guard problemAt "#run Zero\n#run free" .scope ⟨2,6,4⟩
#guard problemAt "#run Zero\n#run Succ On" .typing ⟨2,11,2⟩

end Tests.Run
