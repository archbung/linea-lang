import Linea.Library

open Linea.Surface

def main (args : List String) : IO UInt32 := do
  let some (preludeMode,path) := (match args with
      | ["--prelude",path] => some (true,path)
      | ["--prelude"] => none
      | [path] => some (false,path)
      | _ => none)
    | do
      IO.eprintln "usage: surface [--prelude] FILE"
      return 2
  let source ← try IO.FS.readBinFile path catch _ =>
    IO.eprintln s!"cannot read {path}"
    return 2
  let result := if preludeMode then Linea.Library.checkBytes source else loadBytes source
  match result with
  | .ok result =>
    unless preludeMode do
      for name in result.families do IO.println s!"admitted {name}"
    for (name, _) in result.definitions do IO.println s!"checked {name}"
    for value in result.results do IO.println value
    return 0
  | .error err =>
    let stderr ← IO.getStderr
    stderr.write (err.render path source)
    stderr.flush
    return match err with | .invalid _ => 1 | .exhausted _ => 2
