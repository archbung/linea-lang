import Linea.Library

/-! Omitting a level tuple selects the all-zero instance. Compare Core terms
before reduction to detect an accidental second copy of the prelude. -/
namespace Linea.DefaultLevelTests
open Surface
local instance : BEq String := ⟨fun a b => decide (a = b)⟩

private def same (s : Source) (x y : String) : Bool := Id.run do
  let some a := s.definitions.lookup x | return false
  let some b := s.definitions.lookup y | return false
  return a.term == b.term && a.type == b.type

-- A braced type is a hidden term argument. Level arguments, when present,
-- precede any such terms. Higher instances can coexist with the short forms.
#guard Id.run do
  let .ok s := Library.check r"small : List Bit
small = List.Nil {Bit}
explicit : List {0} Bit
explicit = List.Nil {0} {A = Bit}
ordinary : Pair Bit Bit
ordinary = Pair.Mk {Bit} {Bit} On Off
qualified : Pair {0} {0} Bit Bit
qualified = Pair.Mk {0} {0} On Off
_ : Id (List Bit) small explicit
_ = Refl
_ : Id (Pair Bit Bit) ordinary qualified
_ = Refl
#run List.Nil {1} {Type}
#run identity Bit On
#run identity {1} Type Bit" | return false
  return same s "small" "explicit" && same s "ordinary" "qualified" &&
    s.results == ["List{1}.Nil Type","On","Bit"]

-- A user-defined family, receiver and function obey the same default.
-- The local pick shadows the top-level scheme, even when u equals zero.
#guard Id.run do
  let .ok s := Library.check r"data Cell {u : Level} (%0 A : Type u) : Type u where
  Stored : %1 A -> Cell {u} A
codata Box {u : Level} (%0 A : Type u) : Type u where
  get : %1 Box {u} A -> A
pick {u : Level} : (%0 A : Type u) -> %1 A -> Cell {u} A
pick A a = Cell.Stored {u} a
short : Cell Bit
short = pick Bit (Box.get Bit (Box.intro Bit Bit (\x -> x) On))
long : Cell {0} Bit
long = pick {0} Bit (Box.get {0} Bit (Box.intro {0} {0} Bit Bit (\x -> x) On))
local {u : Level} : %1 Bit -> Bit
local pick = pick
#run short
#run local Off
#run local {1} On" | return false
  return same s "short" "long" && s.results == ["Cell{0}.Stored Bit On","Off","On"]

private def rejects (source : String) (category : Category) (line : Nat) : Bool :=
  match Library.check source with
  | .error (.invalid d) => decide (d.category = category) && d.site.line == line
  | _ => false

-- A tuple can be entirely omitted, but one of two arguments is incomplete.
#guard rejects "p : Pair {0} Bit Bit\np = Pair.Mk On Off" .grammar 1
#guard rejects "p : Pair Bit Bit\np = Pair.Mk {0} On Off" .grammar 2
#guard rejects r"codata Box {u : Level} (%0 A : Type u) : Type u where
  get : %1 Box {u} A -> A
#run Box.intro {0} Bit Bit (\x -> x) On" .grammar 3
#guard rejects "#run identity Type Bit" .typing 1
#guard rejects "f {u : Level} : %1 Bit -> Bit\nf identity = identity {u} Bit Off" .scope 2

-- A native pair and a dependent pair with a constant family stay distinct.
#guard rejects "p : Pair Bit Bit\np = Sigma.Pack {Bit} {\\_ -> Bit} On Off" .typing 2

-- Adding an unrelated request must preserve name resolution, including
-- the qualified output of constructors shared by List and Vec.
#guard Id.run do
  for suffix in ["","\n#run identity {0} Bit Off"] do
    unless rejects ("Refl : Bit\nRefl = On\n#run Refl" ++ suffix) .scope 1 &&
        rejects ("data X : Type where\n  pair : X" ++ suffix) .scope 2 &&
        rejects ("data Q {u : Level} : Type where\n  Pair : Q {u}" ++ suffix) .scope 2 &&
        rejects ("f : %0 Bit -> List Bit\nf List = List.Nil {Bit}" ++ suffix) .scope 2 &&
        rejects ("max : Type\nmax = Bit\n#run List.Nil {max}" ++ suffix) .scope 3 do
      return false
    let .ok s := Library.check ("#run List.Nil {Bit}" ++ suffix) | return false
    unless s.results.head? == some "List.Nil Bit" do return false
  return true

#guard (load "data Big : (Type 1) where\ncheck : Type 1\ncheck = Big").isOk
#guard !(load "data Big : (Type 1) where\ncheck : Type\ncheck = Big").isOk

-- A continuation line that starts with an imported name is still part
-- of the field type. Observations are always qualified by their family.
#guard (Library.check "data Record : Type where\n  Field : %1\n    Bit -> Record").isOk
#guard (Library.check "codata View : Type where\n  pair : %w View -> Bit").isOk

end Linea.DefaultLevelTests
