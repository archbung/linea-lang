import Linea.Library

open Linea.Surface

def main (args : List String) : IO UInt32 := do
  let result ← match args with
    | ["--prelude",path] => pure (Linea.Library.checkBytes (← IO.FS.readBinFile path))
    | ["--prelude"] => do
      IO.eprintln "usage: surface [--prelude] FILE"
      return 2
    | [path] => pure (loadBytes (← IO.FS.readBinFile path))
    | _ => do
      IO.eprintln "usage: surface [--prelude] FILE"
      return 2
  match result with
  | .ok result =>
    if args.length == 1 then
      for name in result.families do IO.println s!"admitted {name}"
    for (name, _) in result.definitions do IO.println s!"checked {name}"
    return 0
  | .error (.invalid msg) =>
    IO.eprintln msg
    return 1
  | .error .exhausted =>
    IO.eprintln "inconclusive: normalization fuel exhausted"
    return 2
