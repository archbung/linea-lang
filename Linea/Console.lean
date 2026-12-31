import Linea.Console.Load

/-! Console entry checking and the two providers. Only runLive grants
access to the supplied provider. No standard streams enter the checker. -/
namespace Linea.Console

structure Failure where
  code : UInt32
  diagnostic : ByteArray

private def render (path : String) (src : ByteArray) (e : Surface.Error) : Failure :=
  ⟨match e with | .invalid _ => 1 | .exhausted _ => 2, e.render path src⟩

def load (path : String) (src : ByteArray) : Except Failure Loaded := do
  let (base,handlers,_) ← (Surface.parseProgram declarations.toUTF8).mapError
    fun d => render "Console.linea" declarations.toUTF8 (.invalid d)
  let (ds,defs,runs) ← (Surface.parseProgram src).mapError fun d => render path src (.invalid d)
  let table ← (Surface.loadProgram (base ++ ds) [] []).mapError (render path src)
  -- Check the library in the final table, preserving the origin of diagnostics.
  let lib ← (table.checkBlock handlers []).mapError (render "Console.linea" declarations.toUTF8)
  let s ← (lib.checkBlock defs runs).mapError (render path src)
  (entry s).mapError fun msg => ⟨1, s!"{path}: {msg}\n".toUTF8⟩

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

/-- The host can wait or continue indefinitely. Every iteration either
returns or performs a visible operation. The old cursor never escapes. -/
private partial def loop {d} {ds : Core.Library d} (m : Program ds) (io : Provider)
    (s : m.Cursor) : IO Outcome := do
  let some r := m.observe s | throw (IO.userError "invalid checked stop")
  let e ← match r with
    | .done o => return o
    | .read _ => pure (Event.read (← io.read))
    | .write b _ => pure (Event.write b (← io.write b))
  let some t := supplyReply m.port r e | throw (IO.userError "mismatched provider reply")
  let some next := m.next t | throw (IO.userError "invalid successor")
  loop m io next

def runLive {d} {ds : Core.Library d} (m : Program ds) (io : Provider) : IO Outcome :=
  loop m io m.first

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
