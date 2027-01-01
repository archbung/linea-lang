import Linea.Library

/-! Check the complete ordered interface against independently written
types. Only the tests fix a size, so open terms can share one context. -/
namespace Tests.Prelude
open Linea.Core Linea.Surface
local instance : BEq String := ⟨fun a b => decide (a = b)⟩

/-- Independent slot count of the zero-level interface below. -/
abbrev width := 55

def env : Environment width := Id.run do
  let .ok s := Linea.Library.preludeFile | return {library := []}
  if h : s.size = width then return h ▸ s.env
  return {library := []}

def families := env.library
abbrev T (n : Nat) := Term (width+n)

def level (x : String) : Option (Fin width) := do
  families.resolve (← env.names.lookup x)

def g (x : String) : T n :=
  match level x with
  | some i => .var (Slot.decl i)
  | none => .univ 0

private def signatures : List (String × String) := [
  ("Empty", "Type"),
  ("Empty.elim", "(%0 P : %0 Empty -> Type) -> (%1 e : Empty) -> P e"),
  ("Empty.elimW", "(%0 P : %0 Empty -> Type) -> (%w e : Empty) -> P e"),
  ("Unit", "Type"),
  ("Unit.Star", "Unit"),
  ("Unit.elim", "(%0 P : %0 Unit -> Type) -> %1 P Star -> (%1 u : Unit) -> P u"),
  ("Unit.elimW", "(%0 P : %0 Unit -> Type) -> %1 P Star -> (%w u : Unit) -> P u"),
  ("Unit.elim0", "(%0 P : %0 Unit -> Type) -> %1 P Star -> (%0 u : Unit) -> P u"),
  ("Bit", "Type"),
  ("Bit.Off", "Bit"),
  ("Bit.On", "Bit"),
  ("Bit.elim", "(%0 P : %0 Bit -> Type) -> %1 P Off -> %1 P On -> (%1 b : Bit) -> P b"),
  ("Bit.elimW", "(%0 P : %0 Bit -> Type) -> %1 P Off -> %1 P On -> (%w b : Bit) -> P b"),
  ("Nat", "Type"),
  ("Nat.Zero", "Nat"),
  ("Nat.Succ", "%1 Nat -> Nat"),
  ("Nat.elim",
    "(%0 P : %0 Nat -> Type) -> %w P Zero -> %w ((%0 n : Nat) -> %1 P n -> P (Succ n)) -> (%1 t : " ++
    "Nat) -> P t"),
  ("Nat.elimW",
    "(%0 P : %0 Nat -> Type) -> %w P Zero -> %w ((%w n : Nat) -> %w P n -> P (Succ n)) -> (%w t : " ++
    "Nat) -> P t"),
  ("Sigma", "(%0 A : Type) -> (%0 B : %0 A -> Type) -> Type"),
  ("Sigma.Pack", "(%0 A : Type) -> (%0 B : %0 A -> Type) -> (%1 x : A) -> %1 B x -> Sigma A B"),
  ("Sigma.elim",
    "(%0 A : Type) -> (%0 B : %0 A -> Type) -> (%0 P : %0 Sigma A B -> Type) -> %1 ((%1 x : A) -> " ++
    "(%1 y : B x) -> P (Pack {A} {B} x y)) -> (%1 p : Sigma A B) -> P p"),
  ("Sigma.elimW",
    "(%0 A : Type) -> (%0 B : %0 A -> Type) -> (%0 P : %0 Sigma A B -> Type) -> %1 ((%w x : A) -> " ++
    "(%w y : B x) -> P (Pack {A} {B} x y)) -> (%w p : Sigma A B) -> P p"),
  ("Id", "(%0 A : Type) -> (%0 x : A) -> %0 A -> Type"),
  ("Id.Refl", "(%0 A : Type) -> (%0 x : A) -> Id A x x"),
  ("Id.elim",
    "(%0 A : Type) -> (%0 x : A) -> (%0 P : (%0 y : A) -> %0 Id A x y -> Type) -> %1 P x (Refl {A} " ++
    "{x}) -> (%0 y : A) -> (%1 p : Id A x y) -> P y p"),
  ("Id.elimW",
    "(%0 A : Type) -> (%0 x : A) -> (%0 P : (%0 y : A) -> %0 Id A x y -> Type) -> %1 P x (Refl {A} " ++
    "{x}) -> (%0 y : A) -> (%w p : Id A x y) -> P y p"),
  ("Id.elim0",
    "(%0 A : Type) -> (%0 x : A) -> (%0 P : (%0 y : A) -> %0 Id A x y -> Type) -> %1 P x (Refl {A} " ++
    "{x}) -> (%0 y : A) -> (%0 p : Id A x y) -> P y p"),
  ("Ur", "(%0 A : Type) -> Type"),
  ("Ur.MkUr", "(%0 A : Type) -> A -> Ur A"),
  ("Ur.elim",
    "(%0 A : Type) -> (%0 P : %0 Ur A -> Type) -> %1 ((%w x : A) -> P (MkUr {A} x)) -> (%1 u : Ur " ++
    "A) -> P u"),
  ("Ur.elimW",
    "(%0 A : Type) -> (%0 P : %0 Ur A -> Type) -> %1 ((%w x : A) -> P (MkUr {A} x)) -> (%w u : Ur " ++
    "A) -> P u"),
  ("List", "(%0 A : Type) -> Type"),
  ("List.Nil", "(%0 A : Type) -> List A"),
  ("List.Cons", "(%0 A : Type) -> %1 A -> %1 List A -> List A"),
  ("List.elim",
    "(%0 A : Type) -> (%0 P : %0 List A -> Type) -> %w P (List.Nil {A}) -> %w ((%1 x : A) -> (%0 xs " ++
    ": List A) -> %1 P xs -> P (List.Cons {A} x xs)) -> (%1 xs : List A) -> P xs"),
  ("List.elimW",
    "(%0 A : Type) -> (%0 P : %0 List A -> Type) -> %w P (List.Nil {A}) -> %w ((%w x : A) -> (%w xs " ++
    ": List A) -> %w P xs -> P (List.Cons {A} x xs)) -> (%w xs : List A) -> P xs"),
  ("Vec", "(%0 A : Type) -> %0 Nat -> Type"),
  ("Vec.Nil", "(%0 A : Type) -> Vec A Zero"),
  ("Vec.Cons", "(%0 A : Type) -> (%0 n : Nat) -> %1 A -> %1 Vec A n -> Vec A (Succ n)"),
  ("Vec.elim",
    "(%0 A : Type) -> (%0 P : (%0 n : Nat) -> %0 Vec A n -> Type) -> %w P Zero (Vec.Nil {A}) -> %w " ++
    "((%0 n : Nat) -> (%1 x : A) -> (%0 xs : Vec A n) -> %1 P n xs -> P (Succ n) (Vec.Cons {A} n x " ++
    "xs)) -> (%0 m : Nat) -> (%1 xs : Vec A m) -> P m xs"),
  ("Vec.elimW",
    "(%0 A : Type) -> (%0 P : (%0 n : Nat) -> %0 Vec A n -> Type) -> %w P Zero (Vec.Nil {A}) -> %w " ++
    "((%0 n : Nat) -> (%w x : A) -> (%w xs : Vec A n) -> %w P n xs -> P (Succ n) (Vec.Cons {A} n x " ++
    "xs)) -> (%0 m : Nat) -> (%w xs : Vec A m) -> P m xs"),
  ("Fin", "%0 Nat -> Type"),
  ("Fin.FZero", "(%0 n : Nat) -> Fin (Succ n)"),
  ("Fin.FSucc", "(%0 n : Nat) -> %1 Fin n -> Fin (Succ n)"),
  ("Fin.elim",
    "(%0 P : (%0 n : Nat) -> %0 Fin n -> Type) -> %w ((%0 n : Nat) -> P (Succ n) (FZero n)) -> %w " ++
    "((%0 n : Nat) -> (%0 k : Fin n) -> %1 P n k -> P (Succ n) (FSucc n k)) -> (%0 m : Nat) -> " ++
    "(%1 k : Fin m) -> P m k"),
  ("Fin.elimW",
    "(%0 P : (%0 n : Nat) -> %0 Fin n -> Type) -> %w ((%0 n : Nat) -> P (Succ n) (FZero n)) -> %w " ++
    "((%0 n : Nat) -> (%w k : Fin n) -> %w P n k -> P (Succ n) (FSucc n k)) -> (%0 m : Nat) -> " ++
    "(%w k : Fin m) -> P m k"),
  ("Tree", "(%0 A : Type) -> %0 Nat -> Type"),
  ("Tree.Tip", "(%0 A : Type) -> (%0 n : Nat) -> %1 A -> Tree A n"),
  ("Tree.Fork", "(%0 A : Type) -> (%0 n : Nat) -> %1 Tree A n -> %1 Tree A n -> Tree A (Succ n)"),
  ("Tree.elim",
    "(%0 A : Type) -> (%0 P : (%0 n : Nat) -> %0 Tree A n -> Type) -> %w ((%0 n : Nat) -> (%1 x : " ++
    "A) -> P n (Tip {A} n x)) -> %w ((%0 n : Nat) -> (%0 l : Tree A n) -> %1 P n l -> (%0 r : Tree " ++
    "A n) -> %1 P n r -> P (Succ n) (Fork {A} n l r)) -> (%0 m : Nat) -> (%1 t : Tree A m) -> P m t"),
  ("Tree.elimW",
    "(%0 A : Type) -> (%0 P : (%0 n : Nat) -> %0 Tree A n -> Type) -> %w ((%0 n : Nat) -> (%w x : " ++
    "A) -> P n (Tip {A} n x)) -> %w ((%0 n : Nat) -> (%w l : Tree A n) -> %w P n l -> (%w r : Tree " ++
    "A n) -> %w P n r -> P (Succ n) (Fork {A} n l r)) -> (%0 m : Nat) -> (%w t : Tree A m) -> P m t"),
  ("Pair", "(%0 A : Type) -> (%0 B : Type) -> Type"),
  ("Pair.Mk", "(%0 A : Type) -> (%0 B : Type) -> %1 A -> %1 B -> Pair A B"),
  ("Pair.elim",
    "(%0 A : Type) -> (%0 B : Type) -> (%0 P : %0 Pair A B -> Type) -> %1 ((%1 x : A) -> " ++
    "(%1 y : B) -> P (Pair.Mk {A} {B} x y)) -> (%1 p : Pair A B) -> P p"),
  ("Pair.elimW",
    "(%0 A : Type) -> (%0 B : Type) -> (%0 P : %0 Pair A B -> Type) -> %1 ((%w x : A) -> " ++
    "(%w y : B) -> P (Pair.Mk {A} {B} x y)) -> (%w p : Pair A B) -> P p")]

private def differences : List String :=
  signatures.zipIdx.filterMap fun ((name,ty),i) => Id.run do
    let some slot := level name | return some name
    let .ok ch := check env ty | return some name
    if slot.val == i && ch.term == families.types slot.rev then return none
    return some name

#guard families.admit && signatures.length == width
#guard differences == []
#guard (level "Pair") == some 51
#guard (level "Cons").isNone
#guard (level "Ur.elim0").isNone
#guard (Linea.Library.check "p : Pair Nat Nat\np = mkPair Nat Nat Zero Zero").toOption.isSome
#guard (Linea.Library.check "p : Pair Nat Nat\np = pair Nat Nat Zero Zero").toOption.isSome

-- A constant dependent pair still has a different head from a native pair.
#guard match Linea.Library.check "p : Pair Nat Nat\np = Pack {Nat} {\\_ -> Nat} Zero Zero" with
  | .error (.invalid d) => decide (d.category = .typing)
  | _ => false
#guard (Linea.Library.check "p : Sigma Nat (\\_ -> Nat)\np = Pack {Nat} {\\_ -> Nat} Zero Zero").isOk
#guard (Linea.Library.check "p : Pair Nat Nat\np = dup Nat (MkUr {Nat} Zero)").toOption.isSome
#guard match Linea.Library.check "bad : %1 Nat -> Ur Nat\nbad x = MkUr {Nat} x" with
  | .error (.invalid _) => true
  | _ => false

-- Even if a bare name would resolve after opening the library, the
-- original module has to import it. Dependencies must also precede uses.
private def unitFile (name body : String) : Linea.Modules.Input :=
  ⟨name, ("module " ++ name ++ " where\n  " ++ body).toUTF8⟩

private def base := unitFile "Base" "data T : Type where\n    C : T"

private def client := unitFile "Client" "import Base as B\n  x : B.T\n  x = B.C"

private def failsAt (files : List Linea.Modules.Input) (path : String) : Bool :=
  match Linea.Modules.bootstrap files with
  | .error ⟨i,.invalid _⟩ => i.path == path
  | _ => false

#guard (Linea.Modules.bootstrap [base,client]).toOption.isSome
#guard failsAt [client,base] "Client"
#guard failsAt [base,unitFile "Leak" "x : T\n  x = C"] "Leak"
#guard failsAt [base,unitFile "Leak" "import Base as B\n  x : B.T\n  x = C"] "Leak"
#guard failsAt [base,unitFile "Main" "#run C"] "Main"

end Tests.Prelude
