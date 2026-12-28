import Linea.Core

/-! Check one linear slot in two Bit branches. The first arm returns x.
The second returns x or a constant. Only the branch budget is checked. -/
open Linea.Core

private def report (second : Grade) : IO UInt32 := do
  if Grade.join .one second ≤ .one then
    IO.println "accepted"
    return 0
  IO.println "rejected"
  return 1

def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    IO.println s!"shared: {decide (Grade.join .one .one ≤ .one)}"
    IO.println s!"missing: {decide (Grade.join .one .zero ≤ .one)}"
    return 0
  | ["shared"] => report .one
  | ["missing"] => report .zero
  | _ =>
    IO.eprintln "usage: core [shared|missing]"
    return 2
