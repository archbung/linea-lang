import Linea.Console

open Linea.Console

local instance : BEq String := ⟨fun a b => decide (a = b)⟩

private def fail (msg : String) : IO UInt32 := do
  IO.eprintln msg
  return 2

def main (args : List String) : IO UInt32 := do
  let usage := "usage: console (check FILE | run FILE | script FILE [EVENT ...])"
  let mode :: path :: rest := args | return ← fail usage
  unless mode == "script" || (["run","check"].contains mode && rest.isEmpty) do
    return ← fail usage
  let bytes ← try IO.FS.readBinFile path catch _ => return ← fail s!"cannot read {path}"
  let loaded ← match load path bytes with
    | .ok p => pure p
    | .error e =>
      let err ← IO.getStderr
      err.write e.diagnostic
      err.flush
      return e.code
  if mode == "check" then return 0
  let m := loaded.program
  if mode == "script" then
    let some es := rest.mapM parseEvent
      | return ← fail "expected read:HH, read:end, read:failed or write:HH:ok/refused/unknown"
    match m.script m.first es with
    | none => return ← fail "wrong request, byte or extra event"
    | some (.returned o) => IO.eprintln o.label; return 0
    | some .reading => return ← fail "missing read reply"
    | some (.writing b) => return ← fail s!"missing write reply for byte {b.toNat}"
  let out ← runLive m (streams (← IO.getStdin) (← IO.getStdout))
  match out with
  | .success | .ended => return 0
  | .readFailed | .writeFailed | .uncertain => IO.eprintln out.label; return 3
