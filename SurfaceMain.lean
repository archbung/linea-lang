import Linea.Modules
import Linea.UniverseLibrary

open Linea.Surface

private def report (issue : Linea.Modules.Issue) : IO UInt32 := do
  let stderr ← IO.getStderr
  stderr.write (issue.error.render issue.input.path issue.input.bytes)
  stderr.flush
  return match issue.error with | .invalid _ => 1 | .exhausted _ => 2

private def modules (verbose : Bool) (paths : List String) : IO UInt32 := do
  let mut inputs := []
  for path in paths do
    let bytes ← try IO.FS.readBinFile path catch _ =>
      IO.eprintln s!"cannot read {path}"
      return 2
    inputs := Linea.Modules.Input.mk path bytes :: inputs
  match Linea.Modules.link inputs.reverse with
  | .ok (result,trace) =>
    if verbose then
      for line in trace do IO.println line
    for value in result.results do IO.println value
    return 0
  | .error issue => report issue

private def prelude : IO UInt32 := do
  match Linea.Library.checked with
  | .ok (_,result) =>
    for name in result.families do IO.println s!"admitted {name}"
    for (name, _) in result.definitions do IO.println s!"checked {name}"
    return 0
  | .error issue => report issue

def main (args : List String) : IO UInt32 := do
  if let ["--check-prelude"] := args then return ← prelude
  if let "--modules" :: paths := args then
    let verbose := decide (paths.head? = some "--trace")
    let paths := if verbose then paths.drop 1 else paths
    if paths.isEmpty then
      IO.eprintln "usage: surface --modules [--trace] FILE ..."
      return 2
    return ← modules verbose paths
  let universeMode := decide (args.head? = some "--universes")
  let some (preludeMode,path) := (match args with
      | ["--universes","--prelude",path] => some (true,path)
      | ["--universes","--prelude"] => none
      | ["--universes",path] => some (false,path)
      | ["--universes"] => none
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
  let result ← if universeMode then do
      match (if preludeMode then Linea.UniverseLibrary.checkBytes source else Universes.load source) with
      | .ok checked =>
        for u in checked.schemes do IO.println s!"checked scheme {u.name}"
        pure (.ok checked.source)
      | .error err => pure (.error err)
    else pure (if preludeMode then Linea.Library.checkBytes source else loadBytes source)
  match result with
  | .ok result =>
    unless preludeMode do
      for name in result.families do IO.println s!"admitted {name}"
    for (name, _) in result.definitions do IO.println s!"checked {name}"
    for value in result.results do IO.println value
    return 0
  | .error err =>
    let stderr ← IO.getStderr
    let budget := if universeMode then "universe checking budget" else "normalization fuel"
    stderr.write (err.render path source budget)
    stderr.flush
    return match err with | .invalid _ => 1 | .exhausted _ => 2
