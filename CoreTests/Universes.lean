import Linea.Library

/-! Check actual scheme files, including a stale but well-typed transition.
Negative controls must reach the intended diagnostic. -/
namespace Linea.UniverseTests
open Surface Surface.Universes
local instance : BEq String := ⟨fun a b => decide (a = b)⟩

def libraryClient : String := include_str "../examples/universes.linea"
def transfer : String := include_str "../examples/successor.linea"

def answers (x : Except Error CheckedFile) : List String :=
  match x with
  | .ok f => f.source.results
  | .error _ => []

def rejects (text : String) (category : Category) (line : Nat) :=
  match Universes.load text.toUTF8 with
  | .error (.invalid d) => decide (d.category = category) && d.site.line == line
  | _ => false

#guard answers (Library.checkFile libraryClient.toUTF8) ==
  ["On","Mk Bit Bit On Off","Pair{0}{1}.Mk Bit Type On Bit",
   "Mk Bit Bit Off On","Pair{1}{0}.Mk Type Bit Bit On",
   "Mk Bit Bit On Off","Mk Bit Bit On Off",
   "Pair{1}{1}.Mk Type Parcel Nat (Hide Bit On)","Nat",
   "Vec{1}.Cons Type Zero Bit (Vec{1}.Nil Type)","On"]

-- A helper returning the eliminator result and a separate pair builder.
#guard answers (Library.checkFile "split {u v w : Level} : (%0 A : Type u) -> (%0 S : Type v) -> (%0 R : Type w) ->
  %w (%1 A -> %1 S -> R) -> %1 Pair {u} {v} A S -> R
split A S R k p = Pair.elim {u} {v} {w} A S (\\_ -> R) (\\a t -> k a t) p

assemble {u v r : Level} : (%0 A : Type u) -> (%0 S : Type v) -> (%0 T : Type r) ->
  %w (%1 S -> T) -> %1 A -> %1 S -> Pair {u} {r} A T
assemble A S T seal a t = pair {u} {r} A T a (seal t)

repack {u v r : Level} : (%0 A : Type u) -> (%0 S : Type v) -> (%0 T : Type r) ->
  %w (%1 S -> T) -> %1 Pair {u} {v} A S -> Pair {u} {r} A T
repack A S T seal p = split {u} {v} {max u r} A S (Pair {u} {r} A T)
  (assemble {u} {v} {r} A S T seal) p
#run repack {0} {0} {0} Bit Bit Bit (identity {0} Bit) (pair {0} {0} Bit Bit Off On)".toUTF8) ==
  ["Mk Bit Bit Off On"]

namespace Paths
open Core.Scheme
open Core.Mixed.Spec (Plan)
private def u : Core.Level 3 := .var 0
private def v : Core.Level 3 := .var 1
private def r : Core.Level 3 := .var 2

#guard Equalities.equal [(v,r),(u,v)] u r
#guard Equalities.equal [(v,u.max v)] (u.max v) v
#guard !Equalities.equal [] (u.max v) v
#guard !Equalities.equal [(v,r)] (u.max v) v
#guard !Equalities.equal [(v,r)] (.succ v) r

-- The bad leaf claims Type : Type. Only the first path to it is impossible.
private def good : Plan 3 := .pure ⟨0,fun _ => .zero,[],[],[]⟩
private def bad : Plan 3 := .pure ⟨0,fun _ => .zero,[],[⟨.univ 0,.univ 0⟩],[]⟩
private def split : Plan 3 := .branch (u.max v) (u.max r) good bad
#guard (Plan.check 8 [] (.branch v r split good))
#guard !(Plan.check 8 [] (.branch v r good split))
#guard !(Plan.check 8 [] (.branch v r bad good))
end Paths

-- The two calls to identity in both share an entry exactly on the diagonal.
def count (x y : Nat) : Nat := Id.run do
  let .ok f := Library.checkFile libraryClient.toUTF8 | return 0
  let some u := f.schemes.find? (fun s => s.name == "both") | return 0
  return (u.plan.emit (fun i => if i.val == 0 then x else y)).defs.length
#guard count 11 11 == 3 && count 11 13 == 4

-- The level occurs only in the request tuple. Read the emitted owner
-- levels, all requested family and constructor levels, then the slots.
-- The diagonal shares both slots without dropping either request.
private def phantom (x y : Nat) : List (List Nat) := Id.run do
  let .ok file := Universes.load "data Phantom {u : Level} : Type where
  Mk : Phantom {u}
both {u v : Level} : Phantom {u} -> Phantom {v} -> Phantom {v}
both a b = b".toUTF8 | return []
  let some u := file.schemes.find? (fun s => s.name == "both") | return []
  let ρ := fun i : Fin u.arity => if i.val == 0 then x else y
  let layout := u.plan.run ρ
  let out := u.plan.emit ρ
  return [((out.ds.map Core.Mixed.Block.id).map Core.Mixed.InstanceId.levels).flatten,
    (layout.bindings.flatMap fun b => (b.key ρ).1.levels),layout.bindings.map fun x => x.slot.val]
#guard phantom 5 6 == [[5,6],[5,5,6,6],[0,1,5,6]]
#guard phantom 11 11 == [[11],[11,11,11,11],[0,1,0,1]]

-- Checking the client without a budget for unknown equalities is inconclusive.
#guard match (Library.declarations >>= fun ds =>
    Universes.load libraryClient.toUTF8 (prior := ds) (splitLimit := 0)) with
  | .error (.levelLimit _) => true
  | _ => false

-- Early definitions keep their original scope despite a later declaration
-- that uses one of their local binder names.
#guard answers (Library.checkFile "x : Bit
x = identity {0} Bit Off
#run x".toUTF8) == ["Off"]

#guard answers (Universes.load transfer.toUTF8) == ["Pair{0}{0}.Mk Bit Bit On Off","On","Off"]

local instance : BEq UInt8 := ⟨fun a b => decide (a.toNat = b.toNat)⟩

private def change (before after : List UInt8) : List UInt8 → List UInt8
  | [] => []
  | b :: bs =>
    if before.isPrefixOf (b :: bs) then after ++ (b :: bs).drop before.length
    else b :: change before after bs

def edit (before after : String) :=
  ByteArray.mk (change before.toUTF8.data.toList after.toUTF8.data.toList transfer.toUTF8.data.toList).toArray

#guard answers (Universes.load (edit "On Off)" "On On)")) == ["Pair{0}{0}.Mk Bit Bit On On","On","Off"]

-- The package still quantifies over small answers. Change only the requested answer.
#guard match Universes.load (edit "advance src (Pair {0} {0} Bit Bit)"
    "advance src (Pair {0} {1} Bit Source)") with
  | .error (.invalid d) => decide (d.category = .typing) && d.site.line == 46 && d.message == "expected Type, found Type 1"
  | _ => false

#guard rejects "bad {u v : Level} : %1 Type u -> Type v
bad A = A" .typing 1
#guard rejects "bad {u v : Level} : %1 Type u -> Type v
bad A = A
#run bad {1} {1} Type" .typing 1
#guard rejects "escape {u : Level} : Type u
escape = Type u" .typing 1
#guard rejects "late {u : Level} : %1 Type (max u 4) -> Type 4
late A = A" .typing 1
#guard rejects "lift {u : Level} : %1 Type u -> Type (suc u)
lift A = A" .typing 1
#guard rejects "bad {u : Level} : %1 Type u -> %1 Type u -> Type u
bad A B = A" .usage 1
#guard rejects "data Two {u : Level} (%0 A : Type u) : Type u where
  Mk : %1 A -> %1 A -> Two {u} A
dup {u : Level} : (%0 A : Type u) -> %1 A -> Two {u} A
dup A x = Two.Mk {u} x x" .usage 3
#guard rejects "data Bad {u v : Level} (%0 A : Type u) (%0 B : Type v) : Type u where
  Mk : %1 A -> %0 B -> Bad {u} {v} A B" .declaration 1
#guard rejects "data Bad {u : Level} : Type u where
  Up : %1 Bad {suc u} -> Bad {u}" .scope 2
#guard rejects "id {u u : Level} : %1 Type u -> Type u
id A = A" .scope 1
#guard rejects "id {u : Level} : %1 Type u -> Type u
id A = A
#run id {suc w} Type" .scope 3
-- A bare unknown name in braces is a hidden term, but id has no hidden binder.
#guard rejects "id {u : Level} : %1 Type u -> Type u
id A = A
#run id {w} Type" .typing 3
#guard rejects "id {u : Level} : %1 Type u -> Type u
id A = A
#run id Type" .typing 3
#guard rejects "id {u : Level} : %1 Type u -> Type u
id A = A
bad {u v : Level} : %1 Type u -> Type u
bad A = id {v} A" .typing 3

#guard answers (Universes.load "id {u : Level} : %1 Type u -> Type (max u 0)
id A = A
#run id {suc 0} Type".toUTF8) == ["Type"]

-- The concrete checker accepts step, but symbolic conversion cannot
-- establish its type. Only an actual use should bring it into a scheme.
private def earlierStep := "step : Bit.elim {1} (\\_ -> Type) Bit Bit On
step = Off
"

#guard answers (Library.checkFile (earlierStep ++ "test {u : Level} : Bit -> Bit
test step = step
#run test {0} On").toUTF8) == ["On"]

#guard answers (Library.checkFile (earlierStep ++
  "poly {u : Level} : (%0 step : Type u) -> %1 step -> step
poly A = \\(step : A) -> step
#run poly {0} Bit On
#run poly {1} Type Bit").toUTF8) == ["On","Bit"]

#guard match Library.checkFile (earlierStep ++ "test {u : Level} : Bit -> Bit
test q = step").toUTF8 with
  | .error (.invalid d) => decide (d.category = .typing) && d.site.line == 3 &&
      d.message == "cannot establish the type of 'test' for all levels with symbolic conversion"
  | _ => false

#guard match Library.checkFile (earlierStep ++ "test {u : Level} : Bit -> Bit
test step = step {u}").toUTF8 with
  | .error (.invalid d) => decide (d.category = .typing) && d.site.line == 4 &&
      d.message == "no hidden argument here"
  | _ => false

-- A binder leaves its own annotation and a sibling expression in the outer scope.
#guard answers (Library.checkFile "T : Type
T = Bit
value : Bit
value = On
domain {u : Level} : (T : T) -> Bit
domain x = x
annotation {u : Level} : Bit -> Bit
annotation = \\(T : T) -> T
outside {u : Level} : Bit
outside = (\\value -> value) value
#run domain {0} On
#run annotation {0} Off
#run outside {0}".toUTF8) == ["On","Off","On"]

-- The desugared case repeats the scrutinee after both branches. All
-- three source occurrences still request their global definitions.
#guard answers (Library.checkFile "flag : Bit
flag = On
offCase : Bit
offCase = Off
onCase : Bit
onCase = On
pick {u : Level} : Bit
pick = case flag of
  Off -> offCase
  On -> onCase
#run pick {0}".toUTF8) == ["On"]

-- A generated global name cannot become a variable when levels coincide.
private def shadow := "data Bit : Type where
  On : Bit
  Off : Bit
id {u : Level} : Bit
id = On
foo {u v : Level} : Bit -> Bit
"
#guard rejects (shadow ++ "foo id {u} = id {v}") .grammar 7
#guard rejects (shadow ++ "foo = \\id {u} -> id {v}") .grammar 7
#guard rejects (shadow ++ "foo = \\(id {u} : Bit) -> id {v}") .grammar 7
#guard rejects (shadow ++ "foo id = id {v}") .scope 7
#guard rejects "f {u : Level} : %1 Type u -> Type u
f Type u = Type u" .grammar 2
#guard rejects "f {u : Level} : (%1 Type u : Type u) -> Type u
f x = x" .grammar 1
#guard answers (Universes.load (shadow ++ "foo id = id
#run foo {1} {1} Off
#run foo {1} {2} Off").toUTF8) == ["Off","Off"]
#guard answers (Universes.load (shadow ++ "foo x = id {v}
#run foo {1} {1} Off
#run foo {1} {2} Off").toUTF8) == ["On","On"]

-- Inferred domains need symbolic successor and join, even under a lambda.
#guard answers (Universes.load "f {u : Level} : Type (suc u)
f = (\\x -> x) (Type u)
g {u v : Level} : Type (suc (max u v))
g = (\\x -> x) (Type u -> Type v)
#run f {0}
#run g {1} {0}".toUTF8) == ["Type","(%w #1 : Type 1) -> Type"]
#guard answers (Library.checkFile "data F {u : Level} : Type u where
  Mk : F {max u 0}
#run F.Mk {0}".toUTF8) == ["F{0}.Mk"]
#guard answers (Library.checkFile "data Local : Type where
  Zero : Local
  Succ : Local
#run singleton {0} Bit On".toUTF8) == ["Vec.Cons Bit Nat.Zero On (Vec.Nil Bit)"]

-- Use a constant dependent family to recover the ordinary product at
-- both mixed level orders.
#guard (Library.checkFile "Product {u v : Level} : (%0 A : Type u) -> (%0 B : Type v) -> Type (max u v)
Product A B = Sigma {u} {v} A (\\_ -> B)
a : Product {0} {1} Bit Type
a = Sigma.Pack {0} {1} On Bit
b : Product {1} {0} Type Bit
b = Sigma.Pack {1} {0} Bit On".toUTF8).isOk
#guard match Library.checkFile "bad : Vec {1} Type (Succ Zero)
bad = Vec.Nil {1}".toUTF8 with
  | .error (.invalid d) => decide (d.category = .typing) && d.site.line == 2
  | _ => false
#guard match Library.checkFile "bad : (%0 p : Id {1} Type Bit Bit) -> Bit
bad p = Id.elim {1} {0} Type Bit (\\x e -> Bit) On Bit p".toUTF8 with
  | .error (.invalid d) => decide (d.category = .usage) && d.site.line == 2
  | _ => false

-- Each level of this dependency chain requests two earlier instances.
-- Shifting by one allows the two paths to meet. Doubling separates them.
private def branching (depth : Nat) (double : Bool) : List Nat := Id.run do
  let mut src := "data Bit : Type where\n  Off : Bit\n  On : Bit\nb0 {u : Level} : Bit\nb0 = On\n"
  let mut counts := []
  let mut offset := 1
  for i in List.range (depth+1) do
    let name := "b" ++ toString i
    let .ok f := Universes.load (src ++ "#run " ++ name ++ " {0}").toUTF8 | return []
    counts := f.source.definitions.length :: counts
    let next := "b" ++ toString (i+1)
    let shift := String.join (List.replicate offset "suc ")
    src := src ++ next ++ " {u : Level} : Bit\n" ++ next ++ " = Bit.elim (\\_ -> Bit) (" ++
      name ++ " {u}) (" ++ name ++ " {" ++ shift ++ "u}) On\n"
    if double then offset := 2*offset
  return counts.reverse

#guard branching 4 false == [1,3,6,10,15]
#guard branching 4 true == [1,3,7,15,31]
end Linea.UniverseTests
