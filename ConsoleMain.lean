import Linea.Console

open Linea.Console

local instance : BEq String := ⟨fun a b => decide (a = b)⟩

private def fail (msg : String) : IO UInt32 := do
  IO.eprintln msg
  return 2

private def decimal (s : String) : Option Nat := do
  let bytes := s.toUTF8.data.toList
  guard (!bytes.isEmpty)
  let mut n := 0
  for byte in bytes do
    guard (48 ≤ byte.toNat ∧ byte.toNat ≤ 57)
    n := 10 * n + (byte.toNat - 48)
  return n

def main (args : List String) : IO UInt32 := do
  let usage := "usage: console (check FILE | run FILE | script FILE [EVENT ...] | cancel FILE REQUEST LIMIT)"
  let (modules,args) := match args with
    | "--entry" :: root :: rest => (some (root,false),rest)
    | "--scoped-entry" :: root :: rest => (some (root,true),rest)
    | _ => (none,args)
  let mode :: path :: rest := args | return ← fail usage
  unless mode == "script" || (mode == "cancel" && rest.length == 2) || (["run","check"].contains mode && rest.isEmpty) do
    return ← fail usage
  let result ← match modules with
    | some (root,isScoped) => do
      let inputs ← try Linea.Modules.discover path [root] catch e =>
        match e with
        | .userError msg => return ← fail msg
        | _ => return ← fail s!"cannot resolve {path}"
      pure (loadModules inputs isScoped)
    | none => do
      let bytes ← try IO.FS.readBinFile path catch _ => return ← fail s!"cannot read {path}"
      pure (load path bytes)
  let loaded ← match result with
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
  if mode == "cancel" then
    let [index,budget] := rest | return ← fail usage
    let some n := decimal index | return ← fail usage
    let some limit := decimal budget | return ← fail usage
    if m.port.answer.cancel.isNone then return ← fail "expected using ConsoleEffects"
    let provider := streams (← IO.getStdin) (← IO.getStdout)
    let result ← runScoped m provider
      (fun req => pure (if req.number == n then .cancel n else .resume req.number)) limit
    match result with
    | .limit o => IO.eprintln s!"cleanup limit exhausted ({o.label})"; return 3
    | .deniedRead o => IO.eprintln s!"cleanup read denied ({o.label})"; return 3
    | .cancelled o =>
      IO.eprintln s!"Cancelled ({o.label})"
      return if o = .success ∨ o = .ended then 0 else 3
    | .finished o =>
      IO.eprintln s!"Finished ({o.label})"
      return if o = .success ∨ o = .ended then 0 else 3
  let out ← runLive m (streams (← IO.getStdin) (← IO.getStdout))
  match out with
  | .success | .ended => return 0
  | .readFailed | .writeFailed | .uncertain => IO.eprintln out.label; return 3
