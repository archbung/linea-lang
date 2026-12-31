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
  "module Make (S : Store) : Store where
    Key : %0 Nat -> Type
    Key n = S.Key n
    get : (%0 n : Nat) -> %1 Bit -> Key n
    get = S.get
    put : (%0 n : Nat) -> %1 Key n -> Bit
    put = S.put" :: root ("import Make X as A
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
#guard rejects (root "import P as as") .grammar
#guard rejects (fresh "A.put Zero (X.get Zero Off)") .typing
#guard rejects (root "import Read as Missing") .scope
#guard rejects ["module Other where
  #run On"] .scope
#guard accepts ["module Main where
  f : Bit
  f = On
  g : %1 Bit -> Bit
  g f = f
  #run g Off"] ["Off"]

-- A named scrutinee can resolve to an application over imported fields.
private def cases := "flag : Bit
  flag = On
  val : Bit
  val = case flag of
    Off -> On
    On -> Off
  #run val"

#guard accepts ["module Main where
  " ++ cases] ["Off"]
#guard accepts (root cases) ["Off"]
#guard rejects (root "flag : X.Key Zero
  flag = X.get Zero On
  val : Bit
  val = case flag of
    Off -> On
    On -> Off") .typing

-- A second requirement changes an observable answer. A type-correct
-- resolver that simply picks the first matching provider would fail.
private def twoRequirements (args : String) (before := "") : List String :=
  ["signature Mode where
    initial : Bit",
   "module Start : Mode where
    initial : Bit
    initial = On",
   "module Stop : Mode where
    initial : Bit
    initial = Off",
   "module Use (S : Store) (M : Mode) where
    answer : Bit
    answer = S.put Zero (S.get Zero M.initial)",
   "module Main where
    " ++ before ++ "import Start
    import Stop
    import P
    import Use " ++ args ++ " as Client
    #run Client.answer"] ++ base

#guard accepts (twoRequirements "P Start") ["On"]
#guard accepts (twoRequirements "P Stop") ["Off"]
#guard rejects (twoRequirements "Start P") .scope

-- A different unit and an extra dependency move positions without
-- changing the provider selected for Client.
#guard accepts (twoRequirements "P Start" "import Q as Noise\n    ") ["On"]
#guard accepts (twoRequirements "P Stop").reverse ["Off"]
#guard !decide (Link.Layout [(.provider "A","Key"),(.provider "A","Key")])
#guard decide (Link.Layout [(.provider "A","Key"),(.application "A" "B","Key")])

-- Follow the function side of applications and the bodies of lambdas.
-- Return an actual path accepted by the linear argument theorem.
open Core

private def findLinear : {n : Nat} → (root : Cost n) →
    Option {p : (k : Nat) × Cost (k+1) // Link.Under root (.bind .one p.2)}
  | n,.bind q body => do
    if h : q = .one then return ⟨⟨n,body⟩,by subst q; exact .here _⟩
    let p ← findLinear body
    return ⟨p.val,.step p.property⟩
  | _,.seq f _ => do
    let p ← findLinear f
    return ⟨p.val,.seqLeft p.property⟩
  | _,_ => none

private def liveRequest : Bool := Id.run do
  let .ok (s,_) := link (inputs (root "identity : %1 Bit -> Bit
  identity x = x
  #run identity On")) | return false
  let [c] := s.runs | return false
  let some p := findLinear (Usage.scan s.env.library.signature (n := 0) c.term).out
    | return false
  have _ := Link.linearArgument c p.property
  return true

#guard liveRequest

end Linea.Modules.Tests
