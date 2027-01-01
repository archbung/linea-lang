import Linea.Surface

namespace UnrestrictedTests
open Linea.Core Linea.Surface
def key (j : Fin 18) : Key 18 := ⟨j.val, j⟩
def sigma : Family 18 :=
  ⟨key 0, 2, .snoc (.snoc .nil (.univ 0)) (.pi .zero (.var 0) (.univ 0)), none, 0,
   [⟨key 1, .field .one (.var 1)
     (.field .one (.app .zero (.var 1) (.var 0)) (.result .none))⟩], key 2, .one, [(key 3, .many)]⟩
def nat : Family 18 :=
  ⟨key 4, 0, .nil, none, 0,
   [⟨key 5, .result .none⟩, ⟨key 6, .child .one .none (.result .none)⟩], key 7, .one, []⟩
def vec : Family 18 :=
  ⟨key 8, 1, .snoc .nil (.univ 0), some (key 4).term, 0,
   [⟨key 9, .result (.atTerm (key 5).term)⟩,
    ⟨key 10, .field .zero (key 4).term (.field .one (.var 1)
      (.child .one (.atTerm (.var 1))
        (.result (.atTerm (.app .one (key 6).term (.var 2))))))⟩], key 11, .one, [(key 12,.many)]⟩

def tree : Family 18 :=
  ⟨key 13, 1, .snoc .nil (.univ 0), some (key 4).term, 0,
   [⟨key 14, .field .zero (key 4).term (.field .one (.var 1)
      (.result (.atTerm (.var 1))))⟩,
    ⟨key 15, .field .zero (key 4).term (.child .one (.atTerm (.var 0))
      (.child .one (.atTerm (.var 1))
        (.result (.atTerm (.app .one (key 6).term (.var 2))))))⟩],
   key 16, .one, [(key 17,.many)]⟩
def scope : Environment 18 := { library := Library.ofFamilies [sigma,nat,vec,tree], names :=
  [("Sigma",0),("Pack",1),("Split",2),("SplitW",3),("Nat",4),("Zero",5),("Succ",6),
   ("Vec",8),("Nil",9),("Cons",10),("Ind",11),("IndW",12),
   ("Tree",13),("Tip",14),("Fork",15),("FoldW",17)] }
#guard scope.library.admit

-- Compare the exact open reduct below matching binders.
def compares : {n : Nat} → Term (18+n) → Term (18+n) → Bool
  | n, .lam q a l, .lam r b u => q == r && a == b && compares (n := n+1) l u
  | _, t, u => Mixed.step scope.library.program t == some u

def report (t a : String) : String :=
  match check scope t (some a) with
  | .ok _ => "accepted"
  | .error (.exhausted _) | .error (.levelLimit _) => "exhausted"
  | .error (.invalid d) => match d.category with
    | .typing => "type"
    | .usage => "usage"
    | _ => "unexpected failure"

def equation (a l u : String) : Bool := Id.run do
  let .ok src := check scope l (some a) | return false
  let .ok dst := check scope u (some a) | return false
  return src.type == dst.type && compares (n := 0) src.term dst.term

def vecStep := "((%0 n : Nat) -> (%w x : A) -> (%w xs : Vec A n) -> %w P n xs -> P (Succ n) (Cons {A} n x xs))"
def vecParams := "(%0 A : Type) -> (%0 P : (%0 n : Nat) -> %0 Vec A n -> Type) -> %w P Zero (Nil {A}) -> %w " ++ vecStep ++ " -> "

def splitEq := "(%0 A : Type) -> (%0 B : %0 A -> Type) -> (%0 P : %0 Sigma A B -> Type) -> %1 ((%w x : A) -> (%w y : B x) -> P (Pack {A} {B} x y)) -> (%w x : A) -> (%w y : B x) -> P (Pack {A} {B} x y)"
def splitL := "\\A B P m x y -> SplitW A B P m (Pack {A} {B} x y)"
def splitR := "\\A B P m x y -> m x y"
def consEq := vecParams ++ "(%0 n : Nat) -> (%w x : A) -> (%w xs : Vec A n) -> P (Succ n) (Cons {A} n x xs)"
def consL := "\\A P z m n x xs -> IndW A P z m (Succ n) (Cons {A} n x xs)"
def consR := "\\A P z m n x xs -> m n x xs (IndW A P z m n xs)"
def nilEq := vecParams ++ "P Zero (Nil {A})"
def nilL := "\\A P z m -> IndW A P z m Zero (Nil {A})"
def nilR := "\\A P z m -> z"

#guard equation splitEq splitL splitR && equation consEq consL consR && equation nilEq nilL nilR

def capTy := "(%0 A : Type) -> (%0 B : %0 A -> Type) -> %1 A -> (%w x : A) -> (%w y : B x) -> A"
def capL := "\\A B c x y -> SplitW A B (\\p -> A) (\\u v -> c) (Pack {A} {B} x y)"
def capR := "\\A B c x y -> (\\(%w u : A) (%w v : B u) -> c) x y"
def fstTy := "(%0 A : Type) -> (%0 B : %0 A -> Type) -> %w Sigma A B -> A"
def fstW := "\\A B p -> SplitW A B (\\t -> A) (\\x y -> x) p"
def dupTy := "(%0 A : Type) -> (%0 B : %0 A -> Type) -> %w Sigma A B -> Sigma A (\\u -> A)"
def dupW := "\\A B p -> SplitW A B (\\t -> Sigma A (\\u -> A)) (\\x y -> Pack {A} {\\u -> A} x x) p"
def vecUse := "%w ((%0 m : Nat) -> %w Vec Nat m -> %w Nat -> Nat) -> (%0 n : Nat) -> %w Vec Nat n -> Nat"
def vecBoth := "\\k n xs -> IndW Nat (\\j ys -> Nat) Zero (\\m x t a -> k m t a) n xs"
def vecLeak := "\\k n xs -> IndW Nat (\\j ys -> Nat) Zero (\\m x t a -> Succ m) n xs"
def rejected (t a : String) : Bool := decide (report t a = "usage")
def checks := [
  equation capTy capL capR,
  decide (report fstW fstTy = "accepted"),
  decide (report dupW dupTy = "accepted"),
  rejected ("\\A B p -> Split A B (\\t -> A) (\\x y -> x) p") fstTy,
  rejected fstW ("(%0 A : Type) -> (%0 B : %0 A -> Type) -> %1 Sigma A B -> A"),
  rejected ("\\A B c x y -> SplitW A B (\\p -> A) (\\u v -> u) (Pack {A} {B} x y)") capTy,
  decide (report vecBoth vecUse = "accepted"),
  rejected vecLeak vecUse,
  rejected vecBoth ("%1 ((%0 m : Nat) -> %w Vec Nat m -> %w Nat -> Nat) -> (%0 n : Nat) -> %w Vec Nat n -> Nat"),
  rejected vecBoth ("%w ((%0 m : Nat) -> %w Vec Nat m -> %w Nat -> Nat) -> (%0 n : Nat) -> %1 Vec Nat n -> Nat"),
  decide (report "\\A P z m n x xs -> m n x xs (IndW A P z m (Succ n) xs)" consEq = "type")]
#guard checks.all id
-- A hypothetical linear Cons method can be spent once at the call.
-- Unrolling needs it twice, once here and once for the recursive answer.
def unsafeType :=
  let params := "(%0 A : Type) -> (%0 P : (%0 n : Nat) -> %0 Vec A n -> Type) -> %w P Zero (Nil {A}) -> %1 " ++ vecStep ++ " -> "
  "%w (" ++ params ++ "(%0 m : Nat) -> (%w t : Vec A m) -> P m t) -> " ++ params ++
    "(%0 n : Nat) -> (%w x : A) -> (%w xs : Vec A n) -> P (Succ n) (Cons {A} n x xs)"
#guard decide (report "\\iw A P z m n x xs -> iw A P z m (Succ n) (Cons {A} n x xs)" unsafeType = "accepted")
#guard rejected "\\iw A P z m n x xs -> m n x xs (iw A P z m n xs)" unsafeType

def treeEq := "(%0 A : Type) -> (%0 P : (%0 n : Nat) -> %0 Tree A n -> Type) -> " ++
  "%w ((%0 n : Nat) -> (%w x : A) -> P n (Tip {A} n x)) -> " ++
  "%w ((%0 n : Nat) -> (%w l : Tree A n) -> %w P n l -> (%w r : Tree A n) -> %w P n r -> P (Succ n) (Fork {A} n l r)) -> " ++
  "(%0 n : Nat) -> (%w l : Tree A n) -> (%w r : Tree A n) -> P (Succ n) (Fork {A} n l r)"
#guard equation treeEq
  "\\A P z m n l r -> FoldW A P z m (Succ n) (Fork {A} n l r)"
  "\\A P z m n l r -> m n l (FoldW A P z m n l) r (FoldW A P z m n r)"

end UnrestrictedTests
