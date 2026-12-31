import Linea.Core.Observe
import Linea.Core.Evaluate

/-! A linked constant and the small execution boundary for pure programs.
Only the build tools read Linea source. No image or table comes from argv. -/
namespace Linea.Deploy
open Core

/-- Resolved in the admitted table. The native adapter only builds
constructor applications and decodes complete results. -/
structure Lookup (d : Nat) where
  zero : Fin d
  succ : Fin d
  off : Fin d
  on : Fin d
  empty : Fin d
  bound : Fin d
  missing : Fin d
  uses : Fin d
  deriving DecidableEq

structure Events (d : Nat) where
  lookup : Lookup d
  done : Fin d
  enter : Fin d
  use : Fin d
  leave : Fin d
  complete : Fin d
  invalid : Fin d
  answer : Fin d
  deriving DecidableEq

inductive Entry (d : Nat) where
  | bits (off on : Fin d)
  | nat (zero succ : Fin d)
  | lookup (tags : Lookup d)
  | events (tags : Events d)
  deriving DecidableEq

structure Image (d : Nat) where
  table : Library d
  entry : Entry d
  code : Term d

variable {d : Nat}

namespace Lookup

private def number (t : Lookup d) (word : String) : Option (Term d) := do
  guard (word.utf8ByteSize = 1)
  let [c] := word.toUTF8.data.toList | none
  guard (48 ≤ c.toNat && c.toNat ≤ 55)
  return Checker.numeral t.zero t.succ (c.toNat - 48)

private def scope (t : Lookup d) : Nat → List String → Option (Term d)
  | _, [] => some (.var t.empty)
  | k+1, key :: kind :: ident :: rest => do
    let tag ← match kind with
      | "term" => some t.off
      | "type" => some t.on
      | _ => none
    let prefixTerm := Term.app .one (.app .one (.var t.bound) (← t.number key)) (.var tag)
    return .app .one (.app .one prefixTerm (← t.number ident)) (← t.scope k rest)
  | _, _ => none

def call (t : Lookup d) (code : Term d) (args : List String) : Option (Term d) := do
  let query :: site :: rows := args | none
  let applied := Term.app .many code (← t.scope 4 rows)
  return .app .many (.app .many applied (← t.number query)) (← t.number site)

def decode (t : Lookup d) (value : Term d) : Option String := do
  let read := fun x => do
    let n ← Checker.readNat t.zero t.succ x
    guard (n < 8)
    return n
  match value with
  | .app .one (.var tag) site =>
    guard (tag = t.missing)
    return s!"Missing {← read site}"
  | .app .one (.app .one (.var tag) ident) site =>
    guard (tag = t.uses)
    return s!"Uses {← read ident} {← read site}"
  | _ => none

end Lookup

namespace Events

/-- Decode syntax only. Even an unmatched Leave goes to Linea. -/
private def stream (t : Events d) : Nat → List String → Option (Term d)
  | _, [] => some (.var t.done)
  | k+1, "leave" :: rest => do
    return .app .one (.var t.leave) (← t.stream k rest)
  | k+1, word :: key :: pos :: rest => do
    let tag ← match word with
      | "enter" => some t.enter
      | "use" => some t.use
      | _ => none
    let head := Term.app .one (.var tag) (← t.lookup.number key)
    return .app .one (.app .one head (← t.lookup.number pos)) (← t.stream k rest)
  | _, _ => none

def decode (t : Events d) : Term d → Option String
  | .var tag => do
    if tag = t.complete then return "Complete"
    if tag = t.invalid then return "Invalid"
    none
  | .app .one (.app .one (.var tag) result) rest => do
    guard (tag = t.answer)
    return (← t.lookup.decode result) ++ " " ++ (← t.decode rest)
  | _ => none

end Events

private def bit (off on : Fin d) : String → Option (Term d)
  | "Off" => some (.var off)
  | "On" => some (.var on)
  | _ => none

def Image.call (image : Image d) (args : List String) : Option (Term d) := do
  match image.entry, args with
  | .events tags, _ => return .app .many image.code (← tags.stream 16 args)
  | .lookup tags, _ => tags.call image.code args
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
  | .lookup tags => tags.decode value
  | .events tags => tags.decode value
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
      | .nat .. => "expected no arguments"
      | .events .. => "expected up to 16 events (enter KEY ID, use KEY SITE, leave), digits 0 to 7"
      | .lookup .. => "expected QUERY SITE and up to four KEY (term|type) ID triples, digits 0 to 7")
    return 2
  | .error .exhausted => IO.eprintln "inconclusive: evaluator fuel exhausted"; return 3
  | .error .malformed => IO.eprintln "invalid result from evaluator"; return 4

end Linea.Deploy
