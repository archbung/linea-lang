import Linea.Core.Observe
import Linea.Core.Evaluate

/-! A linked constant and the small execution boundary for pure programs.
Only the build tools read Linea source. No image or table comes from argv. -/
namespace Linea.Deploy
open Core

inductive Entry (d : Nat) where
  | bits (off on : Fin d)
  | nat (zero succ : Fin d)
  deriving DecidableEq

structure Image (d : Nat) where
  table : Library d
  entry : Entry d
  code : Term d

variable {d : Nat}

private def bit (off on : Fin d) : String → Option (Term d)
  | "Off" => some (.var off)
  | "On" => some (.var on)
  | _ => none

def Image.call (image : Image d) (args : List String) : Option (Term d) := do
  match image.entry, args with
  | .nat .., [] => return image.code
  | .bits off on, [b,x] =>
    return .app .one (.app .one image.code (← bit off on b)) (← bit off on x)
  | _, _ => none

def Entry.decode (entry : Entry d) (value : Term d) : Option String := do
  match entry with
  | .bits off on =>
    let .var tag := value | none
    if tag = off then return "Off"
    if tag = on then return "On"
    none
  | .nat zero succ => return toString (← Checker.readNat zero succ value)

inductive Failure where
  | arguments | exhausted | malformed
  deriving DecidableEq

/-- Evaluate the actual call. A weak stop alone does not establish a result. -/
def execute (image : Image d) (args : List String) (fuel : Nat) : Except Failure String := do
  let some call := image.call args | throw .arguments
  let some trace := Runtime.run image.table .strict (n := 0) Fin.elim0 call fuel
    | throw .exhausted
  let some text := image.entry.decode trace.stop | throw .malformed
  return text

def launch (image : Image d) (args : List String) : IO UInt32 := do
  match execute image args 4096 with
  | .ok text => IO.println text; return 0
  | .error .arguments =>
    IO.eprintln (match image.entry with
      | .bits .. => "expected two arguments, each Off or On"
      | .nat .. => "expected no arguments")
    return 2
  | .error .exhausted => IO.eprintln "inconclusive: evaluator fuel exhausted"; return 3
  | .error .malformed => IO.eprintln "invalid result from evaluator"; return 4

end Linea.Deploy
