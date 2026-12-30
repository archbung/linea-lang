import Linea.Library

namespace DiagnosticTests
open Linea.Surface

private def reports (src : String) (kind : Category) (line col width : Nat) (msg : String)
    (note : Option (Span × String) := none) : Bool :=
  match Linea.Library.check src with
  | .error (.invalid d) => decide (d = Diagnostic.mk kind ⟨line,col,width⟩ msg note)
  | _ => false

private def sig := some (Span.mk 1 7 2,"signature declared here")
private def binder := some (Span.mk 2 5 1,"bound here")

private def anonymous := "'_' cannot be used as an expression"
#guard reports "f : %1 Nat -> Nat\nf = \\_ -> _" .scope 2 11 1 anonymous
#guard reports "f : %1 Nat -> Nat\nf = \\(%1 _ : Nat) -> _" .scope 2 22 1 anonymous
#guard reports "f : (%0 _ : Type) -> _ -> _\nf A x = x" .scope 1 22 1 anonymous
#guard reports "f : Nat\nf =\n  Succ _" .scope 3 8 1
  anonymous (some (⟨1,5,3⟩,"signature declared here"))
#guard reports "_ : Nat\n_ = Zero\nf : Nat\nf = _" .scope 4 5 1 anonymous
#guard reports "f : Nat\nf = _.Zero" .scope 2 5 1 anonymous
#guard reports "f : Nat\nf = Nat._" .scope 2 9 1 "'_' cannot be used as a constructor name"
#guard reports "f : Nat\nf = missing" .scope 2 5 7 "unknown name 'missing'"
  (some (⟨1,5,3⟩,"signature declared here"))
private def linearSig := some (Span.mk 1 5 2,"signature declared here")
#guard reports "f : %1 Nat -> Nat\nf = \\_ -> Zero" .usage 2 6 1
  "linear binder '_' is unused" linearSig
#guard reports "f : (%1 _ : Nat) -> Nat\nf _ = Zero" .usage 2 3 1
  "linear binder '_' is unused" (some (⟨1,9,1⟩,"signature declared here"))
#guard reports "f : %1 Nat -> Nat\nf = \\(%w _ : Nat) -> Zero" .typing 2 10 1
  "grade conflicts with signature for '_'" linearSig
#guard reports "_ : %1 Nat -> Nat\n_ _ = Zero" .usage 2 3 1
  "linear binder '_' is unused" linearSig
#guard reports ("z : Nat\nz = Zero\n_ : Id Nat z (Succ z)\n_ = Refl {Nat} {z}\nu : Nat\nu = z")
  .typing 4 5 4 "expected Id Nat Zero (Succ Zero), found Id Nat Zero Zero"
  (some (⟨3,5,2⟩,"signature declared here"))

-- The same unused linear input is permitted inside an erased argument.
#guard (Linea.Library.check ("ignore : %0 (%1 Nat -> Nat) -> Nat\nignore _ = Zero\n" ++
  "_ : Nat\n_ = ignore (\\_ -> Zero)")).isOk

#guard reports "bad : Nat\nbad = On" .typing 2 7 2 "expected Nat, found Bit"
  (some (⟨1,7,3⟩,"signature declared here"))
#guard reports "bad : %1 Nat -> Nat\nbad x = Succ (Succ On)" .typing 2 20 2
  "expected Nat, found Bit" sig
#guard reports "bad : Vec On Zero\nbad = Vec.Nil {Nat}" .typing 1 11 2
  "expected Type, found Bit"
#guard reports "bad : %1 Nat -> Bit\nbad x = On" .usage 2 5 1
  "linear binder 'x' is unused" sig
#guard reports "bad : %1 Nat -> Pair Nat Nat\nbad x = mkPair Nat Nat x x" .usage 2 26 1
  "both subterms spend linear binder 'x'" binder
#guard reports "bad : %1 Nat -> Ur Nat\nbad x = MkUr x" .usage 2 14 1
  "a reusable argument cannot capture linear binder 'x'" binder
#guard reports "bad : %0 Nat -> Nat\nbad x = x" .usage 2 9 1
  "erased binder 'x' is used at runtime" binder
#guard reports "bad : %w Nat -> %1 Nat -> Nat\nbad x x = Zero" .usage 2 7 1
  "linear binder 'x' is unused" sig
#guard reports "bad : %1 Nat -> %w Nat -> Nat\nbad x x = x" .usage 2 5 1
  "linear binder 'x' is unused" sig
#guard reports "bad : %1 Nat -> Nat\nbad x = Bit.elim (\\_ -> Nat) x Zero On" .usage 2 9 8
  "use linear binder 'x' exactly once in each alternative" binder
#guard (Linea.Library.check
  "ok : %1 Nat -> Nat\nok x = Bit.elim (\\_ -> Nat) x x On").isOk
#guard (Linea.Library.check "ok : %w Nat -> Ur Nat\nok x = MkUr x").isOk
#guard (Linea.Library.check "ok : %1 Nat -> Nat\nok x = Succ x").isOk
#guard reports "bad : List Nat\nbad = Nil {Nat}" .scope 2 7 3
  "ambiguous constructor 'Nil', use List.Nil or Vec.Nil"
  (some (⟨1,7,4⟩,"signature declared here"))

-- Mask comments before layout without losing the physical line or column.
private def continued := "bad : Nat\r\nbad = Succ\r\n  {- λ {-x-} -} Vec.Missing"
#guard reports continued .scope 3 17 11 "unknown name 'Vec.Missing'"
  (some (⟨1,7,3⟩,"signature declared here"))
#guard match Linea.Library.check continued with
  | .error err => decide ((err.render "case" continued.toUTF8).data.toList.map UInt8.toNat =
      ("case:3:17: error[scope] unknown name 'Vec.Missing'\n" ++
       "  |   {- λ {-x-} -} Vec.Missing\n  |                 ^^^^^^^^^^^\n" ++
       "case:1:7: note signature declared here\n").toUTF8.data.toList.map UInt8.toNat)
  | _ => false

#guard match load "data U : Type where\n  Star : U" 0 with
  | .error (.exhausted s) => decide (s = Span.mk 2 10 1)
  | _ => false
#guard match load "data U : Type where\n  Star : %1 Type -> U" with
  | .error (.invalid d) => decide (d.category = .declaration ∧ d.site.line = 2)
  | _ => false

#guard match load "data Nat : Type where\ndata T : Type where\n  Mk : %1 Nat ->\n    Nat" with
  | .error (.invalid d) => decide (d.category = .declaration ∧ d.site = Span.mk 4 5 3)
  | _ => false

#guard match load "data T : Type where\n  Mk : (T -> T) -> T" with
  | .error (.invalid d) => decide (d.category = .declaration ∧ d.site.line = 2)
  | _ => false

#guard match load "data T : Type where\n  Mk : (T -> T) -> T\n  Next : Unknown" with
  | .error (.invalid d) => decide (d.category = .scope ∧ d.site.line = 3)
  | _ => false

-- Use binder positions to disambiguate identical spellings.
#guard reports "bad : (%0 A : Type) -> (%0 B : Type) -> %1 B -> A\nbad X X y = y"
  .typing 2 13 1 "expected X#1, found X#2" (some (⟨1,7,1⟩,"signature declared here"))
#guard reports "bad : (%0 A : Type) -> %1 Nat -> A\nbad Nat x = x"
  .typing 2 13 1 "expected Nat#1, found Nat" (some (⟨1,7,1⟩,"signature declared here"))
#guard reports "bad : %1 Nat -> Nat\nbad x = Succ () x" .grammar 2 15 1 "expected expression"
#guard reports "bad : Nat\nbad = (-> Nat)" .grammar 2 8 2 "expected expression"
#guard reports "bad : On\nbad = On" .typing 1 7 2 "expected a type, found a term of type Bit"
#guard reports "bad : Bit\nbad = On Zero" .typing 2 7 2 "expected a function, found Bit"
  (some (⟨1,7,3⟩,"signature declared here"))
#guard reports ("bad : %1 Nat -> Ur Nat\n" ++
    "bad x = Bit.elim (\\_ -> Ur Nat) (MkUr x) (MkUr x) On")
  .usage 2 48 1 "a reusable argument cannot capture linear binder 'x'" binder

-- An inserted argument between two visible inputs must not shift
-- either replay onto the earlier, well-typed Off.
private def middle := "f : %0 Bit -> %1 Nat -> {%0 A : Type} -> %1 A -> Pair Nat A\n" ++
  "f _ x y = mkPair Nat A x y\n"
#guard reports (middle ++ "#run f Off On On") .typing 3 12 2 "expected Nat, found Bit"
#guard reports (middle ++ "#run f Off On {Bit} On") .typing 3 12 2 "expected Nat, found Bit"

private def capture := "f : %0 Bit -> %w Nat -> {%0 A : Type} -> %1 A -> A\n" ++
  "f _ _ y = y\nbad : %1 Nat -> Bit\nbad x = f Off x "
#guard reports (capture ++ "On") .usage 4 15 1
  "a reusable argument cannot capture linear binder 'x'" (some (⟨4,5,1⟩,"bound here"))
#guard reports (capture ++ "{Bit} On") .usage 4 15 1
  "a reusable argument cannot capture linear binder 'x'" (some (⟨4,5,1⟩,"bound here"))

-- An exhausted check satisfies neither half of a rejection / repair pair.
private def pair (bad good : String) (expected : Diagnostic)
    (run := Linea.Library.check) : Bool :=
  match run bad with
  | .error (.invalid d) => decide (d = expected) && (run good).isOk
  | _ => false

private def signedAndRun (ty bad good : String) (kind : Category)
    (column width : Nat) (msg : String) (sigWidth := 3) : Bool :=
  let signed := fun body => s!"f : {ty}\nf = {body}"
  pair ("#run " ++ bad) ("#run " ++ good) ⟨kind,⟨1,column,width⟩,msg,none⟩ &&
    pair (signed bad) (signed good)
      ⟨kind,⟨2,column-1,width⟩,msg,some (⟨1,5,sigWidth⟩,"signature declared here")⟩

#guard signedAndRun "Nat" "Succ On" "Succ Zero" .typing 11 2 "expected Nat, found Bit"
#guard pair "f : %1 Nat -> Nat\nf x = Zero" "f : %1 Nat -> Nat\nf x = x"
  ⟨.usage,⟨2,3,1⟩,"linear binder 'x' is unused",linearSig⟩

-- One case for each vector of use counts and each declared grade.
private def sweep : Bool := Id.run do
  let .ok table := load ("data Bit : Type where\n  Off : Bit\n  On : Bit\n" ++
    "data Three : Type where\n  A : Three\n  B : Three\n  C : Three\n" ++
    "both : %1 Bit -> %1 Bit -> Bit\nboth a b = Bit.elim (\\_ -> Bit) b b a\n")
    | return false
  let arms := ["Off","x","(both x x)"]
  let mut accepted := 0
  let mut total := 0
  for grade in ["%0","%1","%w"] do
    for a in arms do
      for b in arms do
        let pairs := [(s!"case On of\n  Off -> {a}\n  On -> {b}", [a,b]),
          (s!"Bit.elim (\\_ -> Bit) {a} {b} On", [a,b])]
        let triples := arms.map fun c => (s!"Three.elim (\\_ -> Bit) {a} {b} {c} A", [a,b,c])
        for (body,uses) in pairs ++ triples do
          let src := s!"f : {grade} Bit -> Bit\nf x = {body}"
          let allowed := decide (grade = "%w") ||
            uses.all (fun arm => decide (arm = if grade = "%0" then "Off" else "x"))
          total := total + 1
          match table.client src.toUTF8 with
          | .ok _ =>
            unless allowed do return false
            accepted := accepted + 1
          | .error (.invalid d) =>
            if allowed || decide (d.category ≠ .usage) then return false
          | _ => return false
  return total == 135 && accepted == 51

#guard sweep

#guard signedAndRun "Tree Nat Zero" "Tip On Zero" "Tip Zero Zero" .typing 10 2
  "expected Nat, found Bit" 4
#guard signedAndRun "Vec Bit (Succ Zero)" "Vec.Cons {Bit} On Off (Vec.Nil {Bit})"
  "Vec.Cons {Bit} Zero Off (Vec.Nil {Bit})" .typing 21 2 "expected Nat, found Bit"
#guard pair "#run Vec.Nil {Zero}" "#run Vec.Nil {Nat}"
  ⟨.typing,⟨1,15,4⟩,"expected Type, found Nat",none⟩
#guard pair "f : {%0 A : Type} -> Tree Nat Zero\nf = Tip On Zero"
  "f : {%0 A : Type} -> Tree Nat Zero\nf = Tip Zero Zero"
  ⟨.typing,⟨2,9,2⟩,"expected Nat, found Bit",some (⟨1,9,1⟩,"signature declared here")⟩

private def nested (ty bad good : String) (col width : Nat) (msg : String) : Bool :=
  let call := fun (head arg : String) => head ++ "(" ++ arg ++ ")"
  let outer := "#run MkUr "
  let explicit := outer ++ "{" ++ ty ++ "} "
  pair (call outer bad) (call outer good) ⟨.typing,⟨1,col,width⟩,msg,none⟩ &&
    pair (call explicit bad) (call explicit good)
      ⟨.typing,⟨1,col+ty.toUTF8.size+3,width⟩,msg,none⟩

#guard nested "Vec Bit Zero" "Vec.Nil {X = Bit}" "Vec.Nil {A = Bit}" 21 1
  "unexpected hidden argument 'X' here"
#guard nested "Bit" "On Zero" "On" 12 2 "expected a function, found Bit"
#guard nested "Nat" "Succ {Nat} Zero" "Succ Zero" 17 1 "no hidden argument here"
#guard pair "#run (\\x -> (\\(%1 y : Nat) -> Zero) x) Zero"
  "#run (\\x -> (\\(%1 y : Nat) -> y) x) Zero"
  ⟨.usage,⟨1,19,1⟩,"linear binder 'y' is unused",none⟩
#guard (Linea.Library.check "#run List.Cons On List.Nil\n#run List.Cons {Bit} On List.Nil").isOk

-- An erased argument still needs a grade for x, but need not spend y.
#guard pair "#run (\\(%0 ignored : Nat) -> Zero) ((\\x -> (\\(%1 y : Nat) -> Zero) x) Zero)"
  "#run (\\(%0 ignored : Nat) -> Zero) ((\\(%1 x : Nat) -> (\\(%1 y : Nat) -> Zero) x) Zero)"
  ⟨.usage,⟨1,39,1⟩,"cannot infer demand for 'x'",none⟩

#guard pair "#run Succ ((\\x -> (\\(%1 y : Nat) -> Zero) x) Zero)"
  "#run Succ ((\\x -> (\\(%1 y : Nat) -> y) x) Zero)"
  ⟨.usage,⟨1,25,1⟩,"linear binder 'y' is unused",none⟩

private def addProof := "add : %1 Nat -> %1 Nat -> Nat\n" ++
  "add x y = foldNat Nat x (\\_ acc -> Succ acc) y\n\n_ : (%0 x : Nat) -> Id Nat "
#guard pair (addProof ++ "(add Zero x) x\n_ x = Refl") (addProof ++ "(add x Zero) x\n_ x = Refl")
  ⟨.typing,⟨5,7,4⟩,"Refl cannot establish this equality by computation: add Zero x and x reduce to different forms",
    some (⟨4,5,1⟩,"signature declared here")⟩
#guard pair "_ : Id Bit Off On\n_ = Id.Refl" "_ : Id Bit Off Off\n_ = Id.Refl"
  ⟨.typing,⟨2,5,7⟩,"Refl cannot establish this equality by computation: Off and On reduce to different forms",
    some (⟨1,5,2⟩,"signature declared here")⟩

-- Even an identically shaped constructor in a different family is ordinary.
private def otherRefl := "data B : Type where\n  X : B\n  Y : B\n" ++
  "data R (%0 A : Type) (%0 x : A) : %0 A -> Type where\n  Refl : R A x x\n"
#guard pair (otherRefl ++ "_ : R B X Y\n_ = Refl") (otherRefl ++ "_ : R B X X\n_ = Refl")
  ⟨.typing,⟨7,5,4⟩,"conflicting evidence for 'x' from expected result (X) and expected result (Y)",
    some (⟨6,5,1⟩,"signature declared here")⟩ (fun s => load s)

#guard pair "_ : Id Bit Off On\n_ = Refl {x = _}" "_ : Id Bit Off Off\n_ = Refl {x = _}"
  ⟨.typing,⟨2,5,4⟩,"Refl cannot establish this equality by computation: Off and On reduce to different forms",
    some (⟨1,5,2⟩,"signature declared here")⟩

private def declPair (bad good : String) (line col : Nat) (msg : String)
    (note : Option (Span × String) := none) (width := 1) : Bool :=
  let header := "data N : Type where\n  Z : N\n"
  pair (header ++ bad) (header ++ good) ⟨.declaration,⟨line,col,width⟩,msg,note⟩ (fun s => load s)

private def familyHeader := "data V : %0 N -> Type where\n  E : V Z\ndata W : %0 V "
#guard declPair (familyHeader ++ "N -> Type where\n  C : W E")
  (familyHeader ++ "Z -> Type where\n  C : W E") 5 15 "invalid type or index argument in family header 'W'"
#guard declPair "data W : Type where\n  C : %1 N ->\n    (W -> N) -> W"
  "data W : Type where\n  C : %1 N ->\n    W -> W" 5 6
  "only direct, uniform recursive fields are allowed"
private def indexed := "data K : %0 N -> Type where\n  U : "
private def invalidIndex := "K ((\\(%0 _ : Type) -> Z) (K Z))"
private def goodIndex := "K ((\\(%0 _ : Type) -> Z) N)"
#guard declPair (indexed ++ invalidIndex) (indexed ++ goodIndex) 4 33
  "result index cannot refer to the family being declared"
#guard declPair (indexed ++ "%1 " ++ invalidIndex ++ " -> K Z")
  (indexed ++ "%1 " ++ goodIndex ++ " -> K Z") 4 36
  "recursive child index cannot refer to the family being declared"
private def familyNote := some (Span.mk 3 6 1,"family declared here")
#guard declPair (indexed ++ "K N") (indexed ++ "K Z") 4 9
  "invalid result index in constructor 'U'" familyNote
#guard declPair (indexed ++ "%1 K N -> K Z") (indexed ++ "%1 K Z -> K Z") 4 12
  "invalid recursive child index in constructor 'U'" familyNote

private def param := "data V : %0 N -> Type where\n  E : V Z\ndata W (%0 x : V "
#guard declPair (param ++ "N) : Type where") (param ++ "Z) : Type where")
  5 18 "invalid type or index argument in family header 'W'"
#guard declPair "data W : Type where\n  C : %1 (N ->\n    W) -> W"
  "data W : Type where\n  C : %1 (N ->\n    N) -> W" 5 5
  "only direct, uniform recursive fields are allowed"

private def indexedPrefix := "data V : %0 N -> Type where\n  E : V Z\ndata W "
#guard declPair (indexedPrefix ++ "(%0 f : N -> V N) : Type where")
  (indexedPrefix ++ "(%0 f : N -> V Z) : Type where") 5 23
  "invalid type or index argument in family header 'W'"
#guard declPair (indexedPrefix ++ ": Type where\n  C : %1 (N ->\n    V N) -> W")
  (indexedPrefix ++ ": Type where\n  C : %1 (N ->\n    V Z) -> W") 7 7
  "invalid field type or universe in constructor 'C'" (some (⟨5,6,1⟩,"family declared here"))

#guard declPair "data W : Type where\n  C : %1 (Type ->\n    N) -> W"
  "data W : Type where\n  C : %1 (N ->\n    N) -> W" 4 11
  "invalid field type or universe in constructor 'C'" familyNote 4

#guard pair "#run Succ (\\x -> x)" "#run Succ Zero"
  ⟨.typing,⟨1,13,1⟩,"expected Nat, found function binding 'x'",none⟩
private def simpleSig := some (Span.mk 1 5 3,"signature declared here")
#guard pair "n : Nat\nn x = x" "n : Nat\nn = Zero"
  ⟨.typing,⟨2,3,1⟩,"expected Nat, found extra parameter 'x'",simpleSig⟩
#guard pair "f : Bit -> Type\nf b = case b of\n  Off -> Nat\n  On -> Bit"
  "f : Bit -> Type\nf b = Nat"
  ⟨.typing,⟨2,12,1⟩,"case expects a result type in Type 0, found one in Type 1",simpleSig⟩
#guard pair "f : Bit -> Type\nf b = Bit.elim (\\_ -> Type) Nat Bit b"
  "f : Bit -> Bit\nf b = Bit.elim (\\_ -> Bit) Off On b"
  ⟨.typing,⟨2,23,4⟩,"expected Type, found Type 1",simpleSig⟩

private def bits := "data Bit : Type where\n  Off : Bit\n  On : Bit\ndata Flag : Type where\n  On : Flag\n"
private def arms := " of\n  Off -> Off\n  On -> Bit.On"
private def bitSig := some (Span.mk 6 5 3,"signature declared here")
#guard pair (bits ++ "f : Bit\nf = case On" ++ arms)
  (bits ++ "b : Bit\nb = Bit.On\nf : Bit\nf = case b" ++ arms)
  ⟨.scope,⟨7,10,2⟩,"ambiguous constructor 'On', bind a qualified constructor to a name before case",
    bitSig⟩ (fun s => load s)
#guard pair (bits ++ "f : Bit -> Bit\nf b = case z" ++ arms)
  (bits ++ "f : Bit -> Bit\nf On = case On" ++ arms)
  ⟨.scope,⟨7,12,1⟩,"unknown name 'z'",bitSig⟩ (fun s => load s)
#guard pair (bits ++ "f : Bit -> Bit\nf b = case b of\n  Off -> Off\n  Off -> Off")
  (bits ++ "f : Bit -> Bit\nf b = case b" ++ arms)
  ⟨.grammar,⟨9,3,3⟩,"expected branch for On in declaration order",bitSig⟩ (fun s => load s)

private def duplicate (body : String) :=
  pair ("f : Nat -> {%0 k : Nat} -> {%0 k : Nat} -> Nat\n" ++ body)
    ("f : Nat -> {%0 k : Nat} -> {%0 l : Nat} -> Nat\n" ++ body)
    ⟨.grammar,⟨1,32,1⟩,"duplicate hidden binder 'k'",some (⟨1,16,1⟩,"first declared here")⟩
#guard duplicate "f x = Zero"
#guard duplicate "f = \\x _ _ -> Zero"
private def ctor := "data Nat : Type where\ndata D : Type where\n  C : {%0 k : Nat} -> {%0 "
#guard pair (ctor ++ "k : Nat} -> D") (ctor ++ "l : Nat} -> D")
  ⟨.grammar,⟨3,27,1⟩,"duplicate hidden binder 'k'",some (⟨3,11,1⟩,"first declared here")⟩
  (fun s => load s)

private def inherited := "data Nat : Type where\ndata D (%0 k : Nat) : Type where\n  C : {%0 "
#guard pair (inherited ++ "k : Nat} -> D k") (inherited ++ "l : Nat} -> D k")
  ⟨.grammar,⟨3,11,1⟩,"duplicate hidden binder 'k'",some (⟨2,12,1⟩,"first declared here")⟩
  (fun s => load s)

#guard pair "n : Nat\nn = \\x -> x" "n : Nat\nn = Zero"
  ⟨.typing,⟨2,6,1⟩,"expected Nat, found function binding 'x'",simpleSig⟩
#guard pair "f : Bit -> Nat\nf b = \\x -> x" "f : Bit -> Nat\nf b = Zero"
  ⟨.typing,⟨2,8,1⟩,"expected Nat, found function binding 'x'",simpleSig⟩

#guard pair "f = Zero" "f : Nat\nf = Zero"
  ⟨.grammar,⟨1,1,1⟩,"missing signature for 'f' before its equation",none⟩
#guard pair "f : Nat" "f : Nat\nf = Zero" ⟨.grammar,⟨1,1,1⟩,"missing equation for 'f'",none⟩
#guard pair "data N : Type where\n  Z : N\nf : N\nf = Z\ndata D : Type where"
  "data N : Type where\n  Z : N\ndata D : Type where\nf : N\nf = Z"
  ⟨.grammar,⟨5,1,4⟩,"put data declarations before definitions",none⟩ (fun s => load s)
#guard pair "data Box (%0 Box : Type) : Type where" "data Box (%0 A : Type) : Type where"
  ⟨.grammar,⟨1,14,3⟩,"parameter 'Box' conflicts with the family name",
    some (⟨1,6,3⟩,"family declared here")⟩ (fun s => load s)
#guard pair "data Box (%0 A : Type) (%0 A : Type) : Type where"
  "data Box (%0 A : Type) (%0 B : Type) : Type where"
  ⟨.grammar,⟨1,28,1⟩,"duplicate parameter 'A'",some (⟨1,14,1⟩,"first declared here")⟩ (fun s => load s)
#guard pair "f : Nat -> Nat\nf of = Zero" "f : Nat -> Nat\nf x = Zero"
  ⟨.grammar,⟨2,3,2⟩,"reserved word 'of' cannot be an equation parameter",none⟩
#guard pair "f : Nat -> Nat\nf case = Zero" "f : Nat -> Nat\nf x = Zero"
  ⟨.grammar,⟨2,3,4⟩,"reserved word 'case' cannot be an equation parameter",none⟩

end DiagnosticTests
