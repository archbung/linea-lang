import CoreTests.Mirror

/-! Compare the opt-in notation with independently written eliminator calls. -/
namespace Tests.Cases
open Linea.Core Linea.Surface Tests.Prelude
local instance : BEq String := ⟨fun a b => decide (a = b)⟩

private def compares : Bool := Id.run do
  let .ok s := Linea.Library.check "
choose : %1 Bit -> %1 Bit -> Bit
choose b x = case b of
  Off -> x
  On -> x
explicit : %1 Bit -> %1 Bit -> Bit
explicit b x = Bit.elim (\\_ -> Bit) x x b
wrap : (%0 A : Type) -> %1 A -> Vec A (Succ Zero)
wrap A x = Vec.Cons _ Zero x (Vec.Nil _)
full : (%0 A : Type) -> %1 A -> Vec A (Succ Zero)
full A x = Vec.Cons A Zero x (Vec.Nil A)
#run choose Off On
#run explicit Off On
#run choose On Off
#run explicit On Off
#run wrap Bit On
#run full Bit On
" | return false
  let some choose := s.definitions.lookup "choose" | return false
  let some other := s.definitions.lookup "explicit" | return false
  let some wrap := s.definitions.lookup "wrap" | return false
  let some full := s.definitions.lookup "full" | return false
  let .lam .one _ (.lam .one _ body) := choose.term | return false
  let .app .one (.app .one (.app .one _ (.var a)) (.var b)) (.var tag) := body | return false
  let pays := fun x y => Usage.check s.env.library.signature (n := 2) body
    (fun i => if i.val == 0 then x else y)
  let one := "Vec.Cons Bit Zero On (Vec.Nil Bit)"
  return choose.term == other.term && choose.type == other.type &&
    a.val == 0 && b.val == 0 && tag.val == 1 &&
    pays .one .one && !(pays .zero .one) && !(pays .one .zero) &&
    wrap.term == full.term && wrap.type == full.type &&
    s.results == ["On","On","Off","Off",one,one]

#guard compares

private def fails (src : String) (cat : Category) (site : Span) : Bool :=
  match Linea.Library.check src with
  | .error (.invalid d) => decide (d.category = cat ∧ d.site = site)
  | _ => false

-- Unknown expected family, ambiguous constructor, wrong family, erased
-- non-parameter, a partial constructor and a shadowing local respectively.
#guard fails "#run Vec.Nil _" .typing ⟨1,14,1⟩
#guard fails "f : Vec Bit Zero\nf = Nil _" .scope ⟨2,5,3⟩
#guard fails "f : List Bit\nf = Vec.Nil _" .typing ⟨2,13,1⟩
#guard fails "f : Vec Bit (Succ Zero)\nf = Vec.Cons Bit _ On (Vec.Nil Bit)" .typing ⟨2,18,1⟩
#guard fails "f : (%0 n : Nat) -> %1 Bit -> %1 Vec Bit n -> Vec Bit (Succ n)\nf = Vec.Cons _"
  .typing ⟨2,14,1⟩
#guard fails "f : ((%0 A : Type) -> Bit) -> Bit\nf On = On _" .scope ⟨2,11,1⟩
#guard fails "f : %1 Bit -> Bit\nf b = case b of\n  Off -> Off" .grammar ⟨2,12,1⟩
#guard fails "f : %1 Bit -> Bit\nf b = case b of\n  On -> Off\n  Off -> On"
  .grammar ⟨3,3,2⟩
#guard fails "f : %1 Bit -> Bit\nf b = case b of\n  Off x -> Off\n  On -> On"
  .grammar ⟨3,3,3⟩
#guard fails "bad : %1 Bit -> %1 Bit -> Bit\nbad b x = case b of\n  Off -> x\n  On -> On"
  .usage ⟨2,16,1⟩
#guard fails ("bad : %1 Bit -> %1 Bit -> Pair Bit Bit\nbad b x = case b of\n" ++
  "  Off -> mkPair Bit Bit x Off\n  On -> mkPair Bit Bit x x") .usage ⟨4,26,1⟩

-- The old application layout overlaps with case syntax. Reject it at
-- the declaration. Renaming the two identifiers preserves application.
#guard fails "case : Bit -> Bit -> Bit -> Type
case x y z = Bit
f : Bit -> Bit -> Type
f x of = case x of
  Off -> Bit
#run f On Off
" .grammar ⟨1,1,4⟩

#guard match Linea.Library.check "caseFn : Bit -> Bit -> Bit -> Type
caseFn x y z = Bit
f : Bit -> Bit -> Type
f x offset = caseFn x offset
  Off -> Bit
#run f On Off
" with
  | .ok s => s.results == ["(%w #1 : Bit) -> Bit"]
  | _ => false

-- Every name role rejects both keywords at the offending token.
private def reserved (word : String) : Bool :=
  let bad := fun (text : String) line col =>
    match parseSource text.toUTF8 with
    | .error d => decide (d.site = ⟨line,col,word.toUTF8.size⟩)
    | _ => false
  let head := "f : Bit -> Bit\nf x = case x of\n  "
  bad s!"data {word} : Type where" 1 6 &&
  bad s!"data X (%0 {word} : Type) : Type where" 1 12 &&
  bad s!"data X : Type where\n  {word} : X" 2 3 &&
  bad s!"{word} : Bit\n{word} = Off" 1 1 &&
  bad s!"f : Bit\n{word} = Off" 2 1 &&
  bad s!"f : Bit -> Bit\nf {word} = Off" 2 3 &&
  bad s!"f : (%1 {word} : Bit) -> Bit\nf x = x" 1 9 &&
  bad s!"f : Bit -> Bit\nf = \\{word} -> Off" 2 6 &&
  bad s!"f : Bit -> Bit\nf = \\(%1 {word} : Bit) -> Off" 2 10 &&
  bad s!"f : Bit -> Bit\nf x = case {word} of\n  Off -> x\n  On -> x" 2 12 &&
  bad (head ++ word ++ " -> Off\n  On -> On") 3 3 &&
  bad (head ++ "Off " ++ word ++ " -> Off\n  On -> On") 3 7 &&
  bad s!"#run {word}.On" 1 6 &&
  bad s!"#run Bit.{word}" 1 10 &&
  bad s!"#run {word} On" 1 6 &&
  bad s!"#run f {word}" 1 8

#guard reserved "case"
#guard reserved "of"

#guard fails "f : Bit -> Bit\nf x = case x of" .grammar ⟨2,16,1⟩
#guard fails "f : Bit -> Bit\nf x = case x Off" .grammar ⟨2,14,3⟩
#guard fails "f : Bit -> Bit\nf x = case x of Off -> On" .grammar ⟨2,17,3⟩
#guard fails "f : Bit -> Bit\nf x = case x of\n  Off = On\n  On -> Off" .grammar ⟨3,7,1⟩
#guard fails "f : Bit -> Bit\nf x = case x of\n  Off ->\n  On -> Off" .grammar ⟨3,9,1⟩
#guard fails "f : Bit -> Bit\nf x = case x of\n   Off -> On\n  On -> Off" .grammar ⟨4,3,2⟩

-- Match the global constructor Off even under a local of the same name.
-- The right-hand side still refers to the local.
#guard match Linea.Library.check "
choose : %1 Bit -> %1 Bit -> Bit
choose b Off = case b of
  Off -> Off
  On -> Off
#run choose Off On
" with
  | .ok s => s.results == ["On"]
  | _ => false

-- Replace only the six displayed ASCII fragments in the original file.
private def chars (s : String) := s.toUTF8.data.toList.map fun b => Char.ofNat b.toNat

private def edit (text before after : String) : String :=
  String.ofList (go (chars text).length (chars text))
where
  go : Nat → List Char → List Char
    | 0, xs => xs
    | _, [] => []
    | n+1, x :: xs =>
      if (chars before).isPrefixOf (x :: xs) then
        (chars after) ++ go n ((x :: xs).drop (chars before).length)
      else x :: go n xs

private def shorter := [
    ("Tip A n", "Tip _ n"), ("Fork A n", "Fork _ n"),
    ("Refl (Tree A n)", "Refl _"), ("Refl (Tree A k)", "Refl _"),
    ("Refl (Tree A (Succ n))", "Refl _"), ("Pack (Tree A k)", "Pack _")].foldl
    (fun s p => edit s p.1 p.2) Tests.Mirror.source

-- Both open equations are anonymous checks. Compare the live result,
-- erased proof and the mirror function before reducing any of them.
#guard Id.run do
  let .ok old := Linea.Library.check Tests.Mirror.source | return false
  let .ok new := Linea.Library.check shorter | return false
  let same := fun name q => (Tests.Mirror.opened old name q).isSome &&
    Tests.Mirror.opened new name q == Tests.Mirror.opened old name q
  let some (proof,claim) := Tests.Mirror.opened new "involution" .zero | return false
  let some (result,post) := Tests.Mirror.opened new "checkedMirror" .one | return false
  let trial := fun t a u => Checker.verdict (Checker.tryCheck families 128 Tests.Mirror.locals t a u)
  let some m := old.definitions.lookup "mirror" | return false
  let some k := new.definitions.lookup "mirror" | return false
  if h : new.size = old.size then
    let t : Term old.size := h ▸ k.term
    return ((chars shorter).filter (· == '_')).length ==
        ((chars Tests.Mirror.source).filter (· == '_')).length + 21 && m.term == t &&
      same "involution" .zero && same "checkedMirror" .one &&
      trial proof claim Budget.empty == .accepted && trial result post (Budget.single 0) == .accepted &&
      trial result post Budget.empty == .rejected
  return false

-- Identity is its own inverse. The unchanged open fork law rejects it.
#guard Id.run do
  let .ok s := Linea.Library.check "
mirror : (%0 A : Type) -> (%0 k : Nat) -> %1 Tree A k -> Tree A k
mirror A k t = t
_ : (%0 A : Type) -> (%0 k : Nat) -> (%0 t : Tree A k) ->
    Id (Tree A k) (mirror A k (mirror A k t)) t
_ A k t = Refl _ t
" | return false
  let .error (.invalid d) := s.checkBytes "
_ : (%0 A : Type) -> (%0 n : Nat) -> (%0 l : Tree A n) -> (%0 r : Tree A n) ->
    Id (Tree A (Succ n)) (mirror A (Succ n) (Fork A n l r))
       (Fork A n (mirror A n r) (mirror A n l))
_ A n l r = Refl (Tree A (Succ n)) (Fork A n (mirror A n r) (mirror A n l))
".toUTF8 | return false
  return decide (d.category = .typing ∧ d.site.line = 5)

end Tests.Cases
