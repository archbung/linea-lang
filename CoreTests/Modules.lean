import Linea.Modules

/-! Module boundaries must be enforced before supplying the witnesses.
In particular every hidden representation below reduces to Bit. -/
namespace Linea.Modules.Tests
open Surface

private def inputs (units : List String) :=
  units.map fun src => Input.mk "test.linea" src.toUTF8

private def accepts (units : List String) (answers : List String := []) : Bool :=
  match link (inputs units) with
  | .ok (s,_) => decide (s.results = answers)
  | .error _ => false

private def rejects (units : List String) (kind : Category) : Bool :=
  match link (inputs units) with
  | .error ⟨_,.invalid d⟩ => decide (d.category = kind)
  | _ => false

private def spec := "signature Store where
  Key : %0 Nat -> Type
  get : (%0 n : Nat) -> %1 Bit -> Key n
  put : (%0 n : Nat) -> %1 Key n -> Bit
  index : %1 Nat -> Nat
  index n = n"

private def store (header : String) := "module " ++ header ++ " : Store where
  Key : %0 Nat -> Type
  Key _ = Bit
  secret : Bit
  secret = On
  get : (%0 n : Nat) -> %1 Bit -> Key n
  get _ x = x
  put : (%0 n : Nat) -> %1 Key n -> Bit
  put _ x = x"

private def client := "module Read (S : Store) where
  read : (%0 n : Nat) -> %1 Bit -> S.Key (S.index n)
  read n x = S.get n x"

#guard accepts [client,spec]
#guard rejects [spec,"module Fake (S : Store) where
  forge : S.Key Zero
  forge = On"] .typing
#guard rejects [spec,"module Fake (S : Store) where
  bad : S.Key (Succ Zero)
  bad = S.get Zero On"] .typing
#guard rejects [spec,"module Missing : Store where"] .scope
#guard rejects ["signature S where
  key : Bit","module Bad : S where
  key : Nat
  key = Zero"] .typing
#guard rejects ["signature S where
  broken : Unknown"] .scope

private def base := [spec,store "P",store "Q",client]
private def root (body : String) := ("module Main where
  import P as X
  import P as Y
  import Q as Z
  import Read Y as R
  " ++ body) :: base

#guard accepts (root "#run X.put Zero (R.read Zero On)
  #run Y.index Zero") ["On","Zero"]
#guard rejects (root "#run Z.put Zero (R.read Zero On)") .typing
#guard rejects (root "#run X.secret") .scope
#guard rejects (root "#run X.get Zero On") .typing
#guard rejects (root "bad : %1 Bit -> Bit
  bad h = Bit.elim (\\_ -> Bit) (X.put Zero (Y.get Zero h)) On h") .usage
#guard accepts (root "choose : %1 Bit -> %1 Bit -> Bit
  choose b h = Bit.elim (\\_ -> Bit)
    (X.put Zero (Y.get Zero h)) (Y.put Zero (X.get Zero h)) b
  #run choose Off On") ["On"]

-- Repeating a sealed application creates independent result identities.
private def fresh (use : String) :=
  store "Make (S : Store)" :: root ("import Make X as A
  import Make X as B
  #run " ++ use)
#guard accepts (fresh "A.put Zero (A.get Zero On)") ["On"]
#guard rejects (fresh "B.put Zero (A.get Zero On)") .typing

-- A diamond must reuse the same provider through both paths.
private def diamond (other : String) :=
  ["module Main where
    import Left
    import Right
    #run Right.consume Left.value",
   "module Left where
    import P as A
    value : A.Key Zero
    value = A.get Zero On",
   "module Right where
    import " ++ other ++ " as B
    consume : %1 B.Key Zero -> Bit
    consume k = B.put Zero k"] ++ base
#guard accepts (diamond "P") ["On"]
#guard rejects (diamond "Q") .typing

#guard rejects ["module A where
  import B","module B where
  import A"] .scope
#guard rejects ["module A where
  import B"] .scope
#guard rejects [spec,spec] .scope
#guard rejects (root "import P as X") .scope
#guard rejects (root "import Read as Missing") .scope
#guard rejects ["module Other where
  #run On"] .scope
#guard accepts ["module Main where
  f : Bit
  f = On
  g : %1 Bit -> Bit
  g f = f
  #run g Off"] ["Off"]

end Linea.Modules.Tests
