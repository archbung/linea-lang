import Linea.Console.Load
import Linea.Surface.Universes

/-! Console entry checking and the two providers. Only runLive grants
access to the supplied provider. No standard streams enter the checker. -/
namespace Linea.Console

structure Failure where
  code : UInt32
  diagnostic : ByteArray

private def render (path : String) (src : ByteArray) (e : Surface.Error) : Failure :=
  ⟨match e with | .invalid _ => 1 | .exhausted _ | .levelLimit _ => 2, e.render path src⟩

-- Give the embedded file a separate line range while elaborating both
-- inputs together. A client may demand new motives on prefix declarations.
private def relocate (offset : Nat) (decl : Surface.Universes.Decl) :=
  let move := fun (t : Surface.Token) => {t with site := {t.site with line := t.site.line + offset}}
  -- The console owns the zero-level aliases for Step and Id, just as the
  -- standard prelude does for its polymorphic families.
  {decl with prelude := !decl.vars.isEmpty, name := move decl.name, rows := decl.rows.map (List.map move)}

private def diagnostic (path : String) (src : ByteArray) (offset : Nat) (e : Surface.Error) :
    Failure :=
  let localSite := fun (s : Surface.Span) => {s with line := s.line - offset}
  let site := match e with | .invalid d => d.site | .exhausted s | .levelLimit s => s
  if site.line ≤ offset then render path src e else
    render "Console.linea" declarations.toUTF8 (match e with
      | .exhausted s => .exhausted (localSite s)
      | .levelLimit s => .levelLimit (localSite s)
      | .invalid d => .invalid {d with
          site := localSite d.site
          note := d.note.map fun (s,msg) => (localSite s,msg)})

def load (path : String) (src : ByteArray) : Except Failure Loaded := do
  let prior ← (Surface.Universes.declarations declarations.toUTF8).mapError
    (render "Console.linea" declarations.toUTF8)
  let offset := src.size + 1
  let file ← (Surface.Universes.load src (prior := prior.map (relocate offset))).mapError
    (diagnostic path src offset)
  (entry file.source).mapError fun msg => ⟨1, s!"{path}: {msg}\n".toUTF8⟩

structure Provider where
  read : IO Answer
  write : UInt8 → IO Ack

def streams (input output : IO.FS.Stream) : Provider where
  read := do
    try
      let bytes ← input.read 1
      if h : 0 < bytes.size then return .got bytes[0] else return .eof
    catch _ => return .failed
  write b := do
    try
      output.write (ByteArray.empty.push b)
      output.flush
      return .ok
    catch _ => return .unknown

variable {d : Nat} {ds : Core.Library d}

/-- A request number is local to this run. The controller sees a description
of the operation, never the checked callback or a reusable action. -/
structure Request where
  number : Nat
  operation : Endpoint
  stale : Bool

/-- Wait at the same request until its number is returned. A rejected
command cannot invoke the device or advance the cursor. -/
private partial def awaitReply (control : Request → IO Nat) (req : Request) : IO Unit := do
  let n ← control req
  unless n == req.number do awaitReply control {req with stale := true}

/-- The host can wait indefinitely. Only this serial loop holds the callback.
Each matching command permits exactly one provider call. -/
private partial def loop (m : Program ds) (io : Provider) (control : Request → IO Nat)
    (s : m.Cursor) (number : Nat) : IO Outcome := do
  let some r := m.observe s | throw (IO.userError "invalid checked stop")
  if let .done o := r then return o
  awaitReply control ⟨number, endpoint r, false⟩
  let e ← match r with
    | .done _ => throw (IO.userError "terminal request")
    | .read _ => pure (Event.read (← io.read))
    | .write b _ => pure (Event.write b (← io.write b))
  let some t := supplyReply m.port r e | throw (IO.userError "mismatched provider reply")
  let some next := m.next t | throw (IO.userError "invalid successor")
  loop m io control next (number + 1)

def runControlled (m : Program ds) (io : Provider) (control : Request → IO Nat) : IO Outcome :=
  loop m io control m.first 0

def runLive (m : Program ds) (io : Provider) : IO Outcome :=
  runControlled m io fun req => pure req.number

private def ascii (s : String) := s.toUTF8.data.toList.map fun b => Char.ofNat b.toNat

private def hexByte (s : String) : Option UInt8 := do
  let [a,b] := ascii s | none
  let digit := fun (c : Char) =>
    ((ascii "0123456789abcdef").findIdx? fun d => decide (d = c.toLower))
  return UInt8.ofNat ((← digit a) * 16 + (← digit b))

def parseEvent (s : String) : Option Event := do
  match ((ascii s).splitOn ':').map String.ofList with
  | ["read","end"] => return .read .eof
  | ["read","failed"] => return .read .failed
  | ["read",b] => return .read (.got (← hexByte b))
  | ["write",b,r] =>
    let ack ← match r with
      | "ok" => some Ack.ok
      | "refused" => some .refused
      | "unknown" => some .unknown
      | _ => none
    return .write (← hexByte b) ack
  | _ => none

def Outcome.label : Outcome → String
  | .success => "Success"
  | .ended => "Ended"
  | .readFailed => "ReadFailed"
  | .writeFailed => "WriteFailed"
  | .uncertain => "Uncertain"

end Linea.Console
