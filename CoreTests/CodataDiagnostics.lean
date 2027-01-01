import Linea.Surface.Universes

/-! Check where each malformed declaration or client fails, then its repair. -/
namespace Linea.CodataDiagnostics
open Surface

private def base := "data Bit : Type where\n  Off : Bit\n  On : Bit\n"
private def box := "codata Box : Type where\n  get : "
private def simple := box ++ "%1 Box -> Bit\n"

private def reports (text : String) (kind : Category) (site : Span) (msg : String) : Bool :=
  match load (base ++ text) with
  | .error (.invalid d) => decide (d.category = kind ∧ d.site = site ∧ d.message = msg)
  | _ => false

private def accepts (text : String) := (load (base ++ text)).isOk

-- Bare constructor ambiguity should suggest only qualified constructors.
private def collisions := "data A : Type where\n  get : A\n  intro : A\n  roll : A\n" ++
  "data B : Type where\n  get : B\n  intro : B\n  roll : B\n" ++ simple
#guard reports (collisions ++ "#run get") .scope ⟨14,6,3⟩
  "ambiguous constructor 'get', use A.get or B.get"
#guard reports (collisions ++ "#run intro") .scope ⟨14,6,5⟩
  "ambiguous constructor 'intro', use A.intro or B.intro"
#guard reports (collisions ++ "#run roll") .scope ⟨14,6,4⟩
  "ambiguous constructor 'roll', use A.roll or B.roll"
#guard accepts (collisions ++ "#run A.get\n#run B.intro\n#run Box.get (Box.roll On)")

private def marker := "write the receiver as an anonymous domain with %1 or %w"
#guard reports (box ++ "Box -> Bit") .grammar ⟨5,9,3⟩ marker
#guard reports (box ++ "%0 Box -> Bit") .grammar ⟨5,9,2⟩ marker
#guard reports (box ++ "(%1 b : Box) -> Bit") .grammar ⟨5,9,1⟩ marker
#guard reports (box ++ "%1 self -> Bit") .scope ⟨5,12,4⟩ "unknown name 'self'"
#guard reports (box ++ "%1 Box -> %1 Box -> Bit") .declaration ⟨5,22,3⟩
  "a request domain cannot mention the receiver"
#guard accepts (box ++ "%1 Box -> %1 Bit -> Bit")

private def family := "codata Box (%0 A : Type) : Type where\n  get : %1 Box "
#guard reports (family ++ "Bit -> Box A") .declaration ⟨5,12,3⟩
  "expected this receiver at its declared parameters and current index"
#guard reports (family ++ "A -> Box Bit") .declaration ⟨5,21,3⟩
  "a successor must preserve the receiver parameters"
#guard accepts (family ++ "A -> Box A")

#guard reports "codata Box : Type where\n  intro : %1 Box -> Bit" .declaration ⟨5,3,5⟩
  "invalid or reserved observation 'intro'"
#guard reports "codata Box : Type where\n  roll : %1 Box -> Bit" .declaration ⟨5,3,4⟩
  "invalid or reserved observation 'roll'"
#guard accepts "data Tag : Type where\n  intro : Tag\n  roll : Tag\n#run Tag.roll\n#run Tag.intro"

private def get := simple ++ "f : %1 Box -> Bit\n"
#guard reports (get ++ "f x = get x") .scope ⟨7,7,3⟩ "unknown name 'get'"
#guard reports (get ++ "f Box = Box.get Box") .scope ⟨7,9,7⟩
  "a local variable shadows this declaration"
#guard accepts (get ++ "f b = Box.get b")

-- A linear receiver can be spent once in each alternative. Spending it
-- in the scrutinee as well would call the observation twice.
#guard reports (get ++ "f x = Off") .usage ⟨7,3,1⟩ "linear binder 'x' is unused"
private def twice := get ++ "f x = Bit.elim (\\_ -> Bit) (Box.get x) (Box.get x) "
#guard reports (twice ++ "(Box.get x)") .usage ⟨7,53,7⟩ "both subterms spend linear binder 'x'"
#guard accepts (twice ++ "Off")

private def shared := box ++ "%w Box -> Bit\nf : "
private def call := " Box -> Bit\nf b = Box.get b"
#guard reports (shared ++ "%1" ++ call) .usage ⟨7,15,1⟩
  "a reusable argument cannot capture linear binder 'b'"
#guard accepts (shared ++ "%w" ++ call)

private def offers := simple ++ "  alt : %1 Box -> Bit\nf : %1 Bit -> Box\nf x = Box.roll x "
#guard reports (offers ++ "On") .usage ⟨8,7,8⟩
  "use linear binder 'x' exactly once in each alternative"
#guard accepts (offers ++ "x")

private def capture := " Bit -> Box\nf x = Box.intro Bit (\\b -> Bit.elim (\\_ -> Bit) x x b) On"
#guard reports (simple ++ "f : %1" ++ capture) .usage ⟨7,23,1⟩
  "a reusable argument cannot capture linear binder 'x'"
#guard accepts (simple ++ "f : %w" ++ capture)
#guard accepts (simple ++ "f : %1 Bit -> Box\nf x = Box.intro Bit (\\b -> b) x")

-- The data declarations are legal. Check rejected uses of a parameter
-- against a neighboring declaration with a carrier-independent result.
private def response (decl result : String) :=
  Universes.load (base ++ decl ++ "\n" ++ box ++ "%1 Box -> " ++ result).toUTF8

private def unsupported (decl result : String) (site : Span) (msg : String) :=
  match response decl result with
  | .error (.invalid d) => decide (d.category = Category.declaration ∧ d.site = site ∧ d.message = msg)
  | _ => false

private def sink := "data Sink {v : Level} (%0 X : Type v) : Type v where
  Bad : %1 (%1 X -> Bit) -> Sink {v} X"
#guard unsupported sink "Sink {0} Box" ⟨7,19,4⟩
  "unsupported successor occurrence in response constructor 'Sink.Bad', field 1"
#guard (response sink "Sink {0} Bit").isOk

private def suffix := "data Rule {v : Level} (%0 X : Type v) (%0 x : X) : Type v where
  Prove : Rule {v} X x
data Suffix {v : Level} (%0 X : Type v) : Type v where
  Bad : (%1 x : X) -> %1 Rule {v} X x -> Suffix {v} X"
#guard unsupported suffix "Suffix {0} Box" ⟨9,19,6⟩
  "unsupported successor occurrence in response constructor 'Suffix.Bad', field 2"
#guard (response suffix "Suffix {0} Bit").isOk

private def queue := "data Queue {v : Level} (%0 X : Type v) : Type v where
  Nil : Queue {v} X
  Cons : %1 X -> %1 Queue {v} X -> Queue {v} X"
#guard unsupported queue "Queue {0} Box" ⟨8,19,5⟩
  "unsupported successor occurrence in response constructor 'Queue.Cons', recursive field 2"
#guard (response queue "Queue {0} Bit").isOk

private def duo := "data Duo {u v : Level} (%0 A : Type u) (%0 X : Type v) : Type (max u v) where
  Both : %1 A -> %1 X -> Duo {u} {v} A X"
#guard unsupported duo "Duo {0} {0} Box Box" ⟨7,19,3⟩
  "use the receiver as exactly one response parameter"
#guard unsupported duo "Duo {0} {0} (Duo {0} {0} Bit Box) Box" ⟨7,19,3⟩
  "other response arguments cannot mention the receiver"
#guard (response duo "Duo {0} {0} Bit Box").isOk
#guard (response duo "Duo {0} {0} Box Bit").isOk

end Linea.CodataDiagnostics
