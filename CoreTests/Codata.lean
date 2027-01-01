import Linea.Surface.Universes

/-! Exercise generated observation rules by conversion in open Linea types. -/
namespace Linea.CodataTests
open Surface
local instance : BEq String := ⟨fun a b => decide (a = b)⟩

private def base := "data Bit : Type where
  Off : Bit
  On : Bit

data Id (%0 A : Type) (%0 x : A) : %0 A -> Type where
  Refl : Id A x x

"

-- Returning an unknown function differs from eta-expanding it. The
-- dependent result also shadows the family name with a local index.
private def forward := base ++ r"codata Query : Type where
  ask : %1 Query -> %1 Bit -> Bit

codata Proof : Type where
  fixed : %1 Proof -> (%0 Proof : Bit) -> Id Bit Proof Proof

_ : (%0 h : %1 Bit -> Bit) -> Id (%1 Bit -> Bit) (Query.ask (Query.roll h)) h
_ h = Refl

_ : (%0 h : (%0 x : Bit) -> Id Bit x x) -> Id ((%0 x : Bit) -> Id Bit x x)
  (Proof.fixed (Proof.intro ((%0 x : Bit) -> Id Bit x x) (\f -> f) h)) h
_ h = Refl

_ : (%0 h : %1 Bit -> Bit) -> Id (%1 Bit -> Bit)
  (Query.ask (Query.intro (%1 Bit -> Bit) (\f -> f) h)) "

#guard (load (forward ++ "h\n_ h = Refl")).isOk
#guard match load (forward ++ "(\\b -> h b)\n_ h = Refl") with
  | .error (.invalid d) => decide (d.category = Category.typing ∧ d.site = Span.mk 23 7 4)
  | _ => false

-- The reply leads to another receiver. Only intro maps under the arrow.
#guard (load (base ++ r"codata Machine : Type where
  step : %1 Machine -> %1 Bit -> Machine

_ : (%0 h : %1 Bit -> Machine) -> Id (%1 Bit -> Machine)
  (Machine.step (Machine.roll h)) h
_ h = Refl

_ : (%0 f : %1 Bit -> %1 Bit -> Bit) -> (%0 x : Bit) -> Id (%1 Bit -> Machine)
  (Machine.step (Machine.intro Bit f x)) (\b -> Machine.intro Bit f (f x b))
_ f x = Refl")).isOk

-- Infer a hidden type parameter from a receiver.
#guard match load (base ++ r"codata Stream (%0 A : Type) : Type where
  head : %w Stream A -> A
  tail : %w Stream A -> Stream A
get : {%0 A : Type} -> %w Stream A -> A
get s = Stream.head A s
s : Stream Bit
s = Stream.intro Bit Bit (\b -> b) (\b -> b) On
#run get s") with
  | .ok file => file.results == ["On"]
  | _ => false

private def run (text : String) : List String :=
  match Universes.load (base ++ text).toUTF8 with
  | .ok file => file.source.results
  | .error _ => []

-- Resolve the generated operations by their owner, even beside ordinary
-- constructors of the same names.
#guard run r"data Tag : Type where
  intro : Tag
  roll : Tag
codata Box : Type where
  get : %1 Box -> Tag
#run Box.get (Box.roll Tag.intro)
#run Box.get (Box.intro Tag (\x -> x) Tag.roll)" == ["intro","roll"]

-- Rolling forwards even a neutral outer layer. Intro wraps the state
-- returned by the continuation and leaves the terminal answer alone.
#guard run r"data Step {v : Level} (%0 X : Type v) : Type v where
  Done : %1 Bit -> Step {v} X
  Read : %1 (%1 Bit -> X) -> Step {v} X

codata Console : Type where
  observe : %1 Console -> Step {0} Console

rollLaw : (%0 s : Step {0} Console) ->
  Id (Step {0} Console) (Console.observe (Console.roll s)) s
rollLaw s = Refl

send : %1 Bit -> Step {0} Bit
send b = Bit.elim (\_ -> Step {0} Bit)
  (Step.Read {0} {Bit} (\x -> x)) (Step.Done {0} {Bit} On) b

reply : %1 Step {0} Console -> Step {0} Console
reply s = Step.elim {0} Console (\_ -> Step {0} Console)
  (\b -> Step.Done {0} {Console} b) (\k -> Console.observe (k On)) s

#run reply (Console.observe (Console.intro Bit send Off))" == ["Step{0}.Done Console On"]

-- Both source fields specialize to Bit. Only the second becomes a Source.
#guard run r"data Pair {u v : Level} (%0 A : Type u) (%0 X : Type v) : Type (max u v) where
  Mk : %1 A -> %1 X -> Pair {u} {v} A X

codata Source {u : Level} (%0 A : Type u) : Type u where
  next : %1 Source {u} A -> Pair {u} {u} A (Source {u} A)
  close : %1 Source {u} A -> A

send : %1 Bit -> Pair {0} {0} Bit Bit
send b = Pair.Mk {0} {0} {Bit} {Bit} Off b

source : %1 Bit -> Source {0} Bit
source b = Source.intro {0} {0} Bit Bit send (\x -> x) b

nextLaw : (%0 b : Bit) -> Id (Pair {0} {0} Bit (Source {0} Bit))
  (Source.next {0} Bit (source b))
  (Pair.Mk {0} {0} {Bit} {Source {0} Bit} Off (source b))
nextLaw b = Refl

#run Source.close {0} Bit (source On)" == ["On"]

end Linea.CodataTests
