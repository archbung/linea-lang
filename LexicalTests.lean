import Linea.Library

/-! Compare two workers to one frontend check. The lookup worker receives
visible bindings at each use. The event worker receives one traversal
of the syntax. Both inputs are assembled before checking. -/
open Linea Core Surface
local instance : BEq String := ⟨fun a b => decide (a = b)⟩

namespace LexicalTests

structure Request where
  use : Token
  site : Nat
  args : List String

structure Inputs where
  spellings : List String := []
  requests : List Request := []

-- Number binder and use tokens together, in source order. A spelling
-- gets the ID of its first occurrence, even if later shadowed.
private def collect (scope : List (Nat × String)) (state : Inputs) (e : Expr) :
    Except String Inputs := do
  match e with
  | .app fn arg =>
    let next ← collect scope state fn
    collect scope next arg
  | .lam tok none none body =>
    let id := state.spellings.length
    if id ≥ 8 then throw "too many tokens"
    let next := {state with spellings := state.spellings ++ [tok.text]}
    let some name := tok.binding | collect scope next body
    if scope.length ≥ 4 then throw "too many visible bindings"
    collect ((id,name) :: scope) next body
  | .name tok =>
    -- Qualified constructors also parse as names, but can never be locals.
    if tok.text.toUTF8.data.toList.any (fun b => b.toNat == '.'.toNat) then throw "qualified name"
    let site := state.spellings.length
    if site ≥ 8 then throw "too many tokens"
    let names := state.spellings ++ [tok.text]
    let rows := scope.flatMap fun (id,name) => [toString (names.idxOf name),"term",toString id]
    let args := toString (names.idxOf tok.text) :: toString site :: rows
    return ⟨names,state.requests ++ [⟨tok,site,args⟩]⟩
  | _ => throw "unsupported body"

-- Only the token position advances from one sibling to the next. No
-- scope, resolved indices or checked terms are inputs to this traversal.
private def events (names : List String) (pos : Nat) (e : Expr) :
    Except String (Nat × List String) := do
  match e with
  | .app f x =>
    let (next,left) ← events names pos f
    let (stop,right) ← events names next x
    return (stop,left ++ right)
  | .lam tok none none body =>
    let (stop,inner) ← events names (pos+1) body
    let some name := tok.binding | return (stop,inner)
    return (stop,s!"enter {names.idxOf name} {pos}" :: inner ++ ["leave"])
  | .name tok => return (pos+1,[s!"use {names.idxOf tok.text} {pos}"])
  | _ => throw "unsupported body"

-- Walk checked Core in parallel with the parsed body to reject changes
-- of shape. Core counts *all* slots from the inside, even anonymous
-- binders. Recover an outermost-first binder ID without comparing names.
private def observe {n : Nat} (slots : List Nat) (pos : Nat) (e : Expr) (t : Term n) :
    Except String (Nat × List (Nat × Nat)) := do
  match e,t with
  | .lam _ _ _ body, .lam _ _ checked => observe (slots ++ [pos]) (pos+1) body checked
  | .app f x, .app _ g y =>
    let (next,left) ← observe slots pos f g
    let (stop,right) ← observe slots next x y
    return (stop,left ++ right)
  | .name _, .var i =>
    unless i.val < slots.length do throw "nonlocal variable"
    let some id := slots[slots.length - 1 - i.val]? | throw "missing local slot"
    return (pos+1,[(pos,id)])
  | _, _ => throw "unsupported Core expansion"
termination_by structural e

def compareFile (lib : Source) (bytes : ByteArray) : Except String (List String) := do
  let .ok [eq] := parseEquations bytes | throw "expected one signed equation"
  if eq.name.binding.isNone then throw "unnamed definition"
  if eq.signature.visibility.any Option.isSome then throw "hidden binder"
  let inputs ← collect [] {} eq.body
  let (count,stream) ← events inputs.spellings 0 eq.body
  unless count == inputs.spellings.length do throw "event count mismatch"
  let answers ← match lib.checkBytes bytes with
    | .ok [(_,checked)] => do
      let (stop,uses) ← observe [] 0 eq.body checked.term
      unless stop == inputs.spellings.length do throw "token count mismatch"
      pure (uses.map fun (site,id) => (site,s!"Uses {id} {site}"))
    | .error (.invalid d) => do
      let [r] := inputs.requests | throw "cannot align a partial check"
      unless decide (d.category = .scope ∧ d.site = r.use.site ∧
          d.message = s!"unknown name '{r.use.text}'") do throw "unrelated diagnostic"
      pure [(r.site,s!"Missing {r.site}")]
    | _ => throw "inconclusive check"
  unless answers.length == inputs.requests.length do throw "use count mismatch"
  let rows ← (inputs.requests.zip answers).mapM fun (r,(site,answer)) => do
    unless r.site == site do throw "use site mismatch"
    let p := r.use.site
    return s!"{p.line}:{p.column}:{p.width}\t" ++ String.intercalate " " r.args ++ "\t" ++ answer

  let expected := String.intercalate " " (answers.map Prod.snd ++ ["Complete"])
  return ("events\t" ++ String.intercalate " " stream ++ "\t" ++ expected) :: rows

end LexicalTests

def main (files : List String) : IO UInt32 := do
  let .ok lib := Linea.Library.preludeFile | throw (IO.userError "prelude failed")
  if files.isEmpty then IO.eprintln "expected source files"; return 2
  for (file,i) in files.zipIdx do
    match LexicalTests.compareFile lib (← IO.FS.readBinFile file) with
    | .ok rows => for row in rows do IO.println s!"{i}\t{row}"
    | .error reason => IO.eprintln s!"{file}: {reason}"; return 1
  return 0
