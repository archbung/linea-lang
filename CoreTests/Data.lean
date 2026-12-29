import Linea.Surface

namespace DataTests
open Linea.Surface
local instance : BEq String := ⟨fun a b => decide (a = b)⟩

private def invalid (s : String) (reason : Option String := none) : Bool :=
  match load s with
  | .error (.invalid msg) => reason.all (· == msg.message)
  | _ => false

#guard (load ("data : (%0 A : Type) -> %1 A -> A\ndata A where = where\n" ++
  "where : (%0 A : Type) -> %1 A -> A\nwhere A data = data")).toOption.isSome

private def nat := "data Nat : Type where\n  Zero : Nat\n  Succ : %1 Nat -> Nat\n"
private def vec := "data Vec (%0 A : Type) : %0 Nat -> Type where\n" ++
  "  Nil : Vec A Zero\n  Cons : (%0 n : Nat) -> %1 A ->\n" ++
  "    %1 Vec A n -> Vec A (Succ n)\n"
private def both := nat ++ vec ++
  "data List (%0 A : Type) : Type where\n  Nil : List A\n  Cons : %1 A -> %1 List A -> List A\n"

#guard match load (both ++ "xs : Vec Nat Zero\nxs = Vec.Nil Nat\n" ++
    "ys : List Nat\nys = List.Nil Nat\nid : %1 Nat -> Nat\nid Nil = Nil") with
  | .ok src => src.size == 15 && src.definitions.length == 3 &&
    (src.checkBytes "zs : Vec Nat Zero\nzs = xs".toUTF8).toOption.isSome
  | _ => false
#guard invalid (both ++ "xs : Vec Nat Zero\nxs = Nil Nat")
  "ambiguous constructor 'Nil', use Vec.Nil or List.Nil"
#guard invalid (both ++ "Nil : Nat\nNil = Zero")
#guard invalid (nat ++ vec ++ "xs : Vec Nat (Succ Zero)\nxs = Nil Nat")
#guard invalid (vec ++ nat)
#guard invalid (nat ++ "data Bad : Type where\n  B : %1 (Bad -> Nat) -> Bad")
#guard invalid (nat ++ "data Bad (%0 A : Type) : Type where\n  B : Bad Nat -> Bad A")
#guard invalid (nat ++ "data Bad (%0 A : Type) : Type where\n  B : Bad Nat")
#guard invalid (nat ++ "data Bad : %0 Nat -> Type where\n  B : Bad")
#guard invalid (nat ++ "data Bad : %0 Nat -> Type where\n  B : Bad Nat")
#guard invalid (nat ++ "data Bad : Type where\n  B : Nat")
#guard invalid (nat ++ "data Bad : Type where\n  B : %0 Type -> Bad")
#guard invalid (nat ++ "data Bad : Nat -> Type where")
#guard invalid (nat ++ "data Bad : %1 Nat -> Type where")
#guard invalid (nat ++ "data Bad : %0 Nat -> %0 Nat -> Type where")
#guard invalid "data Bad (A : Type) : Type where"
#guard invalid "data Bad (%w A : Type) : Type where"
#guard invalid "data Bad (%0 A : Type) (%0 A : Type) : Type where"
#guard invalid "data Bad : Type where\n  C : Bad\n  C : Bad"
#guard invalid "data Bad : Type where\n   C : Bad\n  D : Bad"
#guard invalid (nat ++ nat)
#guard invalid (nat ++ "data Zero : Type where")
#guard invalid (nat ++ "data B : Type where\n  Nat : B")
#guard invalid (nat ++ "n : Nat\nn = Zero\ndata B : Type where")
#guard ["elim","elimW","elim0"].all fun x =>
  invalid ("data Bad : Type where\n  " ++ x ++ " : Bad")

#guard match load ("data Empty : Type where\ndata U {- {- nested -} -} : Type where\n" ++
    "  Star : U\n" ++ nat) with
  | .ok src => src.size == 13 &&
    ["Empty.elim","Empty.elimW","U.elim","U.elimW","U.elim0","U.Star","Star",
      "Nat.elim","Nat.elimW"].all (fun x => (check src.env x).toOption.isSome) &&
    (check src.env "U.elim0").toOption.any (fun c => match c.term with
      | .var i => i.val == 5
      | _ => false)
  | _ => false
#guard invalid (nat ++ "x : Nat\nx = Nat.elim0")
  "'Nat.elim0' requires exactly one fieldless constructor"
#guard match load nat 0 with
  | .error (.exhausted _) => true
  | _ => false

end DataTests
