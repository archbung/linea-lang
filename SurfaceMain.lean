import Linea.Surface

open Linea.Surface

def main (args : List String) : IO UInt32 := do
  let [path] := args | do
    IO.eprintln "usage: surface FILE"
    return 2
  let source ← IO.FS.readBinFile path
  match loadBytes source with
  | .ok result =>
    for name in result.families do IO.println s!"admitted {name}"
    for (name, _) in result.definitions do IO.println s!"checked {name}"
    return 0
  | .error (.invalid msg) =>
    IO.eprintln msg
    return 1
  | .error .exhausted =>
    IO.eprintln "inconclusive: normalization fuel exhausted"
    return 2
