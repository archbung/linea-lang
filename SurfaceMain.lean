import Linea.Modules

open Linea.Surface

private def report (issue : Linea.Modules.Issue) : IO UInt32 := do
  let stderr ← IO.getStderr
  stderr.write (issue.error.render issue.input.path issue.input.bytes)
  stderr.flush
  return match issue.error with | .invalid _ => 1 | .exhausted _ | .levelLimit _ => 2

private def modules (verbose : Bool) (paths : List String) (explicit := false)
    (entry : Option String := none) : IO UInt32 := do
  let mut inputs := []
  if let some path := entry then
    try inputs := (← Linea.Modules.discover path paths).reverse
    catch e =>
      match e with
      | .userError msg => IO.eprintln msg
      | _ => IO.eprintln s!"cannot resolve {path}"
      return 1
  let paths := if entry.isSome then [] else paths
  for path in paths do
    let bytes ← try IO.FS.readBinFile path catch _ =>
      IO.eprintln s!"cannot read {path}"
      return 2
    inputs := Linea.Modules.Input.mk path bytes :: inputs
  match (if explicit then Linea.Modules.explicit else Linea.Modules.link) inputs.reverse with
  | .ok (result,trace) =>
    if verbose then
      for line in trace do IO.println line
    for value in Linea.Modules.results result do IO.println value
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
  if let "--explicit" :: paths := args then
    unless paths.isEmpty do return ← modules false paths true
    IO.eprintln "usage: surface --explicit FILE ..."
    return 2
  if let "--entry" :: paths := args then
    let path :: roots := paths | do
      IO.eprintln "usage: surface --entry FILE [ROOT ...]"
      return 2
    return ← modules false roots true (some path)
  if let "--modules" :: paths := args then
    let verbose := decide (paths.head? = some "--trace")
    let paths := if verbose then paths.drop 1 else paths
    if paths.isEmpty then
      IO.eprintln "usage: surface --modules [--trace] FILE ..."
      return 2
    return ← modules verbose paths
  let some (preludeMode,path) := (match args with
      | ["--prelude",path] => some (true,path)
      | [path] =>
        -- String.startsWith depends on Classical.choice in this toolchain.
        if ['-'.toNat, '-'.toNat].isPrefixOf (path.toUTF8.data.toList.map UInt8.toNat)
        then none else some (false,path)
      | _ => none)
    | do
      IO.eprintln "usage: surface [--prelude] FILE"
      return 2
  let source ← try IO.FS.readBinFile path catch _ =>
    IO.eprintln s!"cannot read {path}"
    return 2
  match (if preludeMode then Linea.Library.checkFile source else loadFile source) with
  | .ok checked =>
    for u in checked.schemes do IO.println s!"checked scheme {u.name}"
    let result := checked.source
    unless preludeMode do
      for name in result.families do IO.println s!"admitted {name}"
    for (name, _) in result.definitions do IO.println s!"checked {name}"
    for value in result.results do IO.println value
    return 0
  | .error err =>
    let stderr ← IO.getStderr
    stderr.write (err.render path source)
    stderr.flush
    return match err with | .invalid _ => 1 | .exhausted _ | .levelLimit _ => 2
