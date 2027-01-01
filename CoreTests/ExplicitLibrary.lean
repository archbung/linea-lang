import Linea.Explicit

/-! Full explicit applications against an installed receiver. -/
namespace Linea.Tests.Explicit
open Core

private def key (i : Fin 7) : Key 7 := ⟨i.val, i⟩
private def unit : Family 7 :=
  ⟨key 0, 0, .nil, none, 0, [⟨key 1, .result .none⟩], key 2, .one, []⟩

private def box : Mixed.Receiver 7 :=
  ⟨⟨3,[]⟩, key 3, 0, .nil, none, 0, [⟨key 4,.one,.fixed (key 0).term⟩],
    key 5, [⟨key 6,0⟩]⟩

private def env (r := box) : Surface.Environment 7 where
  library := [.data ⟨⟨0,[]⟩,unit⟩,.codata r]
  names := [("Unit",0),("Star",1),("Unit.elim",2),("Box",3),("Box.get",4),
    ("Box.roll",5),("Box.intro",6)]

private def roll := "(Box.get %1 (Box.roll %1 Star)) : Unit"
private def introBox :=
  "(Box.get %1 (((Box.intro %0 Unit) %w (\\ (%1 x : Unit) -> x)) %1 Star)) : Unit"

private def report (text : String) (fuel : Option Nat) (mode : Linea.Explicit.Mode)
    (r := box) : Option Linea.Explicit.Report := do
  let req ← (Linea.Explicit.parse (env r) text.toUTF8).toOption
  let output := Linea.Explicit.printRequest (env r) req
  let back ← (Linea.Explicit.parse (env r) output.toUTF8).toOption
  guard (back.term == req.term && back.expected == req.expected)
  return Id.run (Linea.Explicit.run (env r) req fuel mode (pure ()))

#guard [roll,introBox].all fun text =>
  report text none .check == some .accepted &&
  report text none (.eval none) == some (.normal "Star" none) &&
  report text (some 0) .check == some .checkExhausted &&
  report text none (.eval (some 0)) == some .evalExhausted
#guard report "(Box.get %w (Box.roll %1 Star)) : Unit" none .check == some .rejected
#guard report roll none .check { box with methods := [⟨key 4,.zero,.fixed (key 0).term⟩] } == some .rejected

end Linea.Tests.Explicit
