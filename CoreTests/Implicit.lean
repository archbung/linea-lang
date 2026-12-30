import CoreTests.Prelude

/-! Compare hidden calls with explicit applications before reduction. -/
namespace Tests.Implicit
open Linea.Core Linea.Surface Tests.Prelude

local instance : BEq String := ⟨fun a b => decide (a = b)⟩

private def identity := "id : {%0 A : Type} -> %1 A -> A\nid x = x\n"

-- Different definitions, with different visibility and binder spellings,
-- must produce the same Core pair. Test the calls across a file boundary.
#guard Id.run do
  let .ok defs := Linea.Library.check (identity ++ "
visible : (%0 B : Type) -> %1 B -> B
visible B y = y
") | return false
  let .ok s := defs.client "
#run visible Nat Zero
#run id Zero
#run id {Nat} Zero
#run id {A = Nat} Zero
".toUTF8 | return false
  let [full,a,b,c] := s.runs | return false
  let .app .one (.app .zero (.lam .zero _ (.lam .one _ (.var x))) _) _ := full.term
    | return false
  return x.val == 0 && [a,b,c].all (fun r => r.term == full.term && r.type == full.type) &&
    s.results == ["Zero","Zero","Zero","Zero"]

private def same (s : Source) (x y : String) : Bool := Id.run do
  let some a := s.definitions.lookup x | return false
  let some b := s.definitions.lookup y | return false
  return a.term == b.term && a.type == b.type

#guard Id.run do
  let .ok s := Linea.Library.check "
oneBit : List Bit
oneBit = List.Cons On List.Nil
full : List Bit
full = List.Cons {Bit} On (List.Nil {A = Bit})
empty : List Nat
empty = List.Nil
explicit : List Nat
explicit = List.Nil {Nat}
partialTip : (%0 n : Nat) -> %1 Bit -> Tree Bit n
partialTip = Tip {Bit}
leaf : Tree Bit Zero
leaf = partialTip Zero On
direct : Tree Bit Zero
direct = Tree.Tip {A = Bit} Zero On
" | return false
  return same s "oneBit" "full" && same s "empty" "explicit" && same s "leaf" "direct"

-- The two lengths are both erased and have identical types. The input
-- supplies the second one. The local named n shadows the first length.
private def keep := "keep : {%0 n : Nat} -> %1 Vec Bit n -> Vec Bit n\nkeep xs = xs\n"

#guard Id.run do
  let .ok s := Linea.Library.check (keep ++ "
open : (%0 i : Nat) -> (%0 j : Nat) -> %1 Vec Bit j -> Vec Bit j
open n n xs = keep xs
control : (%0 i : Nat) -> (%0 j : Nat) -> %1 Vec Bit j -> Vec Bit j
control a b ys = keep {n = b} ys
#run keep (Vec.Cons Zero On Vec.Nil)
") | return false
  let some c := s.definitions.lookup "open" | return false
  let .lam .zero _ (.lam .zero _ (.lam .one _ body)) := c.term | return false
  let .app .one (.app .zero _ (.var n)) (.var xs) := body | return false
  let pays := fun u => Usage.check s.env.library.signature (n := 3) body u
  return same s "open" "control" && n.val == 1 && xs.val == 0 &&
    pays (Budget.single 0) && !(pays Budget.empty) &&
    s.results == ["Vec.Cons Bit Zero On (Vec.Nil Bit)"]

-- A written request uses braces. Its slot is the same as an omission.
#guard match Linea.Library.check (identity ++ "#run id {_} Zero\n#run id {A = _} Zero") with
  | .ok s => s.results == ["Zero","Zero"]
  | _ => false

-- The two descriptions of the element type reduce to Bit.
#guard (Linea.Library.check (identity ++ "
alias : %1 Type -> Type
alias A = A
xs : List (alias Bit)
xs = List.Cons On List.Nil
")).isOk

private def sized := "
data Nat : Type where
  Zero : Nat
  Succ : %1 Nat -> Nat
data Sized : %0 Nat -> Type where
  Nil : Sized Zero
  More : {%0 k : Nat} -> %1 Sized k -> Sized (Succ k)
  Bare : {%0 k : Nat} -> Sized (Succ k)
"

#guard match load (sized ++ "#run More Nil\n#run More {k = Zero} Nil") with
  | .ok s => match s.runs with
    | [a,b] => a.term == b.term && a.type == b.type && s.results == ["More Zero Nil","More Zero Nil"]
    | _ => false
  | _ => false
#guard match load (sized ++ "x : Sized (Succ Zero)\nx = Bare") with
  | .error (.invalid d) => d.message == "cannot infer 'k', supply {k = value}"
  | _ => false
#guard (load (sized ++ "x : Sized (Succ Zero)\nx = Bare {Zero}")).isOk

private def rejects (source : String) (line col : Nat) (msg : String) : Bool :=
  match Linea.Library.check source with
  | .error (.invalid d) => d.site.line == line && d.site.column == col && d.message == msg
  | _ => false

#guard rejects (identity ++ "#run id missing") 3 9 "unknown name 'missing'"
#guard rejects "#run List.Nil" 1 6 "cannot infer 'A', supply {A = value}"
#guard rejects (identity ++ "#run id {X = Nat} Zero") 3 10 "unexpected hidden argument 'X' here"
#guard rejects (identity ++ "#run id {A = Nat} {A = Nat} Zero") 3 20 "unexpected hidden argument 'A' here"
#guard rejects (identity ++ "#run id {_ = Nat} Zero") 3 10 "expected a hidden argument name"
#guard rejects (identity ++ "#run id {A = } Zero") 3 14 "expected expression"
#guard rejects "#run Vec.Cons {Bit} {Zero} On Vec.Nil" 1 21 "no hidden argument here"
#guard rejects "#run List.Cons _ On List.Nil" 1 16 "'_' cannot be used as an expression"
#guard rejects "#run List.Cons On (List.Nil {Nat})" 1 6
  "conflicting evidence for 'A' from input at 1:16 (Bit) and input at 1:20 (Nat)"
#guard rejects (keep ++ "bad : Vec Bit Zero\nbad = keep (singleton Bit On)") 4 7
  "conflicting evidence for 'n' from input at 4:13 (Succ Zero) and expected result (Zero)"
#guard (Linea.Library.check "#run List.Nil {Bit}").isOk
#guard (Linea.Library.check "#run List.Cons On (List.Nil {Bit})").isOk
#guard (Linea.Library.check (keep ++ "ok : Vec Bit (Succ Zero)\nok = keep (singleton Bit On)")).isOk
#guard rejects "hidden : {%1 n : Nat} -> Nat\nhidden = n" 1 11 "expected '%0', got '%1'"
#guard rejects "f : (%0 A : Type) -> %1 A -> A\nf A x = x\n#run f {Bit} On" 3 8
  "no hidden argument here"

-- Labels can pass hidden arguments only, and cannot go backwards.
private def pair := "f : {%0 A : Type} -> {%0 B : Type} -> %1 A -> %1 B -> Pair A B\n" ++
  "f a b = mkPair A B a b\n"
#guard (Linea.Library.check (pair ++ "#run f {B = Bit} Zero On")).isOk
#guard rejects (pair ++ "#run f {B = Bit} {A = Nat} Zero On") 3 19 "unexpected hidden argument 'A' here"
#guard rejects ("f : %1 Nat -> {%0 B : Type} -> %1 B -> Pair Nat B\n" ++
  "f a b = mkPair Nat B a b\n#run f {B = Bit} Zero On") 3 9 "unexpected hidden argument 'B' here"
#guard rejects (identity ++ "f : %1 (%1 Nat -> Nat) -> Nat\nf id = id {Nat} Zero")
  4 11 "no hidden argument here"

-- An append length of six leaves both summands undetermined. A fully
-- explicit split checks with exactly the same expected result.
private def split := "
plus : %1 Nat -> %1 Nat -> Nat
plus x y = foldNat Nat x (\\_ n -> Succ n) y
proof : {%0 m : Nat} -> {%0 n : Nat} -> Id Nat (plus m n) (plus m n)
proof = Refl
six : Nat
six = Succ (Succ (Succ (Succ (Succ (Succ Zero)))))
law : Id Nat six six
law = proof"
#guard rejects split 9 7 "cannot infer 'm', supply {m = value}"
#guard (Linea.Library.check (split ++ " {six} {Zero}")).isOk

-- Exhaustion during matching stays inconclusive.
#guard match check {env with fuel := 0} "List.Cons On (List.Nil {Nat})" with
  | .error (.exhausted site) => site.column == 15
  | _ => false

end Tests.Implicit
