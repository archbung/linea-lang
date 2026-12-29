import Linea.Library
import Linea.Explicit

/-! Explicit Core requests and the two original branch-budget examples. -/
open Linea.Core Linea.Explicit

private def fail (status : UInt32) (msg : String) : IO UInt32 := do
  IO.eprintln msg
  return status

private def usage := fail 2
  "usage: core [shared|missing|check FILE [CHECK]|eval FILE [CHECK [EVAL]]]"

private def file (path : String) (checkFuel : Option Nat) (mode : Mode) : IO UInt32 := do
  let .ok lib := Linea.Library.preludeFile | return ← fail 2 "cannot load prelude"
  let bytes ← try IO.FS.readBinFile path catch _ => return ← fail 2 s!"cannot read {path}"
  let req ← match Linea.Explicit.parse lib.env bytes with
    | .ok req => pure req
    | .error e => do
      let stderr ← IO.getStderr
      stderr.write (Linea.Surface.Error.render path bytes (.invalid e))
      stderr.flush
      return 1
  match ← run lib.env req checkFuel mode (pure ()) with
  | .rejected => return ← fail 1 "rejected: expected type or usage check failed"
  | .checkExhausted => return ← fail 2 "inconclusive: checker fuel exhausted"
  | .evalExhausted => return ← fail 2 "inconclusive: evaluator fuel exhausted"
  | .accepted => IO.println "accepted"
  | .normal text number =>
    match number with
    | some k => IO.println k
    | none => IO.println text
  return 0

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
  | ["check",path] => file path none .check
  | ["eval",path] => file path none (.eval none)
  | ["check",path,c] =>
    let some fuel := decimal c | return ← usage
    file path (some fuel) .check
  | ["eval",path,c] =>
    let some fuel := decimal c | return ← usage
    file path (some fuel) (.eval none)
  | ["eval",path,c,e] =>
    let some checkFuel := decimal c | return ← usage
    let some evalFuel := decimal e | return ← usage
    file path (some checkFuel) (.eval (some evalFuel))
  | _ => usage
