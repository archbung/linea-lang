import Linea.Modules.Assembly

/-! Resolve source paths separately from the pure module checker. One snapshot
per logical unit, including signature back edges. No module code runs here. -/
namespace Linea.Modules
open System Surface
local instance : BEq String := ⟨fun a b => decide (a = b)⟩

-- FilePath.parent, join and String.toList depend on Classical.choice in
-- the pinned Lean. Decode the already valid UTF-8 path one scalar at a time.
private def parentDir (path : FilePath) : FilePath := Id.run do
  let mut parent := ""
  let mut out := ""
  let mut scalar := 0
  let mut remaining := 0
  for b in path.toString.toUTF8.data.toList do
    let n := b.toNat
    if n < 128 then scalar := n
    else if n < 192 then
      scalar := scalar * 64 + n % 64
      remaining := remaining - 1
    else
      remaining := if n < 224 then 1 else if n < 240 then 2 else 3
      scalar := n % (2 ^ (6 - remaining))
    if remaining == 0 then
      let c := Char.ofNat scalar
      if c == FilePath.pathSeparator then parent := out
      out := out.push c
  return ⟨if parent.isEmpty then String.singleton FilePath.pathSeparator else parent⟩

private def candidates (roots : List FilePath) (target : String) : IO (List String) := do
  let parts := ((target.toUTF8.data.toList.map fun b => Char.ofNat b.toNat).splitOn '.').map String.ofList
  let mut hits := []
  for root in roots do
    let mut path := root
    for part in parts.dropLast ++ [parts.getLast?.getD "" ++ ".linea"] do
      let sep := String.singleton FilePath.pathSeparator
      path := ⟨(if path.toString == sep then sep else path.toString ++ sep) ++ part⟩
    if ← path.pathExists then
      -- Match spelling even on case-insensitive filesystems and reject
      -- links that redirect a logical component outside its root.
      let real ← IO.FS.realPath path
      if real.toString == path.toString then hits := real.toString :: hits
      else throw (IO.userError s!"expected exact source path {path}, found {real}")
  return hits.reverse.eraseDups

private structure Pending where
  name : String
  atSite : String

private def readUnit (path : String) : IO Input := do
  try return ⟨path,← IO.FS.readBinFile path⟩
  catch _ => throw (IO.userError s!"cannot read {path}")

private def scan (input : Input) (chain : String) (entry : Bool) :
    IO (String × List Pending) := do
  let (name,deps,runs) ← match dependencies input with
    | .ok unit => pure unit
    | .error ⟨_,.invalid d⟩ =>
      throw (IO.userError s!"{chain}{input.path}:{d.site.line}:{d.site.column}: {d.message}")
    | .error _ => throw (IO.userError s!"cannot parse {input.path}")
  if runs && !entry then throw (IO.userError s!"{chain}: imported units cannot run expressions")
  return (name.text,deps.map fun d =>
    ⟨d.text,s!"{chain}{input.path}:{d.site.line}:{d.site.column} -> {d.text} "⟩)

private partial def visit (roots : List FilePath) (todo : List Pending)
    (seen : List (String × Input)) : IO (List Input) := do
  let request :: rest := todo | return seen.reverse.map Prod.snd
  if let some known := seen.lookup request.name then
    -- The directly supplied entry can also be a signature dependency.
    if seen.getLast?.any (·.1 == request.name) then
      let hits := (known.path :: (← candidates roots request.name)).eraseDups
      if hits.length > 1 then
        throw (IO.userError s!"{request.atSite}ambiguous module: {String.intercalate ", " hits}")
    return ← visit roots rest seen
  let hits ← candidates roots request.name
  let [path] := hits | do
    if hits.isEmpty then throw (IO.userError s!"{request.atSite}missing module")
    throw (IO.userError s!"{request.atSite}ambiguous module: {String.intercalate ", " hits}")
  if seen.any (·.2.path == path) then throw (IO.userError s!"{request.atSite}duplicate file {path}")
  let input ← readUnit path
  let (name,deps) ← scan input request.atSite false
  unless name == request.name do throw (IO.userError s!"{request.atSite}{path} declares {name}")
  visit roots (deps ++ rest) ((name,input) :: seen)

/-- Search the entry directory and the supplied roots. No first-root wins. -/
def discover (path : String) (extra : List String) : IO (List Input) := do
  let input ← readUnit path
  let real ← IO.FS.realPath path
  let roots ← ((parentDir real) :: extra.map FilePath.mk).mapM IO.FS.realPath
  let (name,deps) ← scan input "" true
  visit roots deps [(name,{input with path := real.toString})]

end Linea.Modules
