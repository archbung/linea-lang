import Linea.Surface

open Linea.Surface

def main (args : List String) : IO UInt32 := do
  let [path] := args | do
    IO.eprintln "usage: surface FILE"
    return 2
  let source ← IO.FS.readBinFile path
  match checkFileBytes (d := 0) { library := [] } source with
  | .ok defs =>
    for (name, _) in defs do IO.println s!"checked {name}"
    return 0
  | .error (.invalid msg) =>
    IO.eprintln msg
    return 1
  | .error .exhausted =>
    IO.eprintln "inconclusive: normalization fuel exhausted"
    return 2
