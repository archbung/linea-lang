import Linea.Explicit
import Linea.Surface.Universes

/-! Compare handwritten Core requests and printed requests to elaboration
in the same admitted library, before reducing either side. -/
namespace Linea.Tests.ExplicitSurface
open Core Surface

private def roundTrip (s : Source) (r : Explicit.Request s.size) : Bool :=
  let text := Explicit.printRequest s.env r
  match Explicit.parse s.env text.toUTF8 with
  | .ok back => back.term == r.term && back.expected == r.expected
  | .error _ => false

private def agrees (s : Source) (c : Checked s.env.library) (text : String) : Bool := Id.run do
  let .ok r := Explicit.parse s.env text.toUTF8 | return false
  return r.term == c.term && r.expected == c.type && roundTrip s r &&
    (← Explicit.run s.env r none .check (pure ())) == .accepted

-- Returning h itself is essential to the open proof. The global x0 in
-- call must stay free when printing the lambda in an arbitrary library.
private def ordinary := r"data Bit : Type where
  x0 : Bit
  x0_ : Bit
data Id (%0 A : Type) (%0 x : A) : %0 A -> Type where
  Refl : Id A x x
codata Service : Type where
  get : %1 Service -> %1 Bit -> Bit

law : (%0 h : %1 Bit -> Bit) -> Id (%1 Bit -> Bit)
  (Service.get (Service.intro (%1 Bit -> Bit) (\g -> g) h)) h
law h = Refl

call : %1 (%1 Bit -> Bit) -> Bit
call h = Service.get (Service.roll h) x0"

#guard Id.run do
  let .ok s := load ordinary | return false
  let [(_,law),(_,call)] := s.definitions | return false
  return agrees s law r"(\ (%0 h : (forall (%1 b : Bit) -> Bit)) ->
    ((Refl %0 (forall (%1 b : Bit) -> Bit)) %0 h)) :
    (forall (%0 h : (forall (%1 b : Bit) -> Bit)) ->
      (((Id %0 (forall (%1 b : Bit) -> Bit)) %0
        (Service.get %1 (((Service.intro %0 (forall (%1 b : Bit) -> Bit)) %w
          (\ (%1 g : (forall (%1 b : Bit) -> Bit)) -> g)) %1 h))) %0 h))" &&
    agrees s call r"(\ (%1 h : (forall (%1 b : Bit) -> Bit)) ->
      ((Service.get %1 (Service.roll %1 h)) %1 x0)) :
      (forall (%1 h : (forall (%1 b : Bit) -> Bit)) -> Bit)"

-- Both seed levels inhabit one table. An ordinary constructor named
-- intro takes only the owner's level. Its eliminator has a result level.
private def instances := r"data Bit : Type where
  On : Bit
data Flag {v : Level} : Type v where
  intro : %1 Bit -> Flag {v}
codata Tail {u : Level} : Type u where
  tail : %1 Tail {u} -> Tail {u}

#run Tail.tail {0} (Tail.intro {0} {1} (Type 0) (\z -> z) Bit)
#run Tail.tail {0} (Tail.roll {0} (Tail.intro {0} {0} Bit (\z -> z) On))
#run Flag.elim {1} {0} (\_ -> Bit) (\b -> b) (Flag.intro {1} On)"

#guard Id.run do
  let .ok f := Universes.load instances.toUTF8 | return false
  let s := f.source
  let [high,low,flag] := s.runs | return false
  return agrees s high r"(Tail.tail{0} %1 (((Tail.intro{0}{1} %0 Type 0) %w
      (\ (%1 z : Type 0) -> z)) %1 Bit)) : Tail{0}" &&
    agrees s low r"(Tail.tail {0} %1 (Tail.roll {0} %1
      (((Tail.intro {0} {0} %0 Bit) %w (\ (%1 z : Bit) -> z)) %1 On))) : Tail {0}" &&
    agrees s flag r"(((Flag.elim{1}{0} %0 (\ (%0 f : Flag{1}) -> Bit)) %1
      (\ (%1 b : Bit) -> b)) %1 (Flag.intro{1} %1 On)) : Bit" &&
    (List.finRange s.size).all (fun i => roundTrip s ⟨.var i,s.env.library.types i⟩) &&
    !(Explicit.parse s.env "Tail.intro{0} : Bit".toUTF8).isOk &&
    !(Explicit.parse s.env "Tail.intro{0}{2} : Bit".toUTF8).isOk &&
    !(Explicit.parse s.env "Tail.roll{u} : Bit".toUTF8).isOk

end Linea.Tests.ExplicitSurface
