import Linea.Surface.Universes

/-! Opt-in, single-file notation. Expand layout before ordinary universe
specialization. Keep source tokens in arguments and clause bodies. -/
namespace Linea.Surface.Effects
open Universes

local instance : BEq String := ⟨fun a b => decide (a = b)⟩
abbrev Block := List Row

private def site (ts : Row) : Span := (ts.head?.map Token.site).getD default

private def wordsAt (s : Span) (text : String) : Row :=
  let chars := text.toUTF8.data.toList.map fun b => Char.ofNat b.toNat
  (chars.splitOn ' ').filterMap fun word => if word.isEmpty then none else some ⟨String.ofList word,s⟩

private def par (r : Row) : Row :=
  wordsAt (site r) "(" ++ r ++ wordsAt (site r) ")"

-- Each inserted fragment must leave the generated context intact.
private def balanced (r : Row) : Except Error Unit := do
  let mut stack : List String := []
  for t in r do
    if t.text == "(" then stack := ")" :: stack
    if t.text == "{" then stack := "}" :: stack
    if [")","}"].contains t.text then
      unless stack.head? == some t.text do
        throw (failure .grammar t.site "unmatched delimiter")
      stack := stack.tail
  unless stack.isEmpty do throw (failure .grammar (site r) "unclosed delimiter")

-- Surface will parse the expressions. Here only split at top-level delimiters.
private def cut (sep : String) (r : Row) : Row × Row := Id.run do
  let mut depth := 0
  let mut left := []
  for t in r do
    if depth == 0 && t.text == sep then return (left.reverse,r.drop (left.length+1))
    if ["(","{"].contains t.text then depth := depth+1
    if [")","}"].contains t.text then depth := depth-1
    left := t :: left
  return (r,[])

private def domains (r : Row) : List Row × Row := Id.run do
  let mut args := []
  let mut rest := r
  for _ in r do
    let (a,b) := cut "->" rest
    if b.isEmpty then break
    args := a :: args
    rest := b
  return (args.reverse,rest)

private def field (row : Row) : Except Error Token := do
  let ⟨"(",_⟩ :: ⟨"%0",_⟩ :: name :: ⟨":",_⟩ :: _ := row
    | throw (failure .grammar (site row) "expected an erased effect parameter")
  unless row.getLast?.any (·.text == ")") && surfaceName name.text && name.binding.isSome do
    throw (failure .grammar name.site "expected a named effect parameter")
  return name

private def atom (r : Row) : Except Error (Row × Row) := do
  let t :: ts := r | throw (failure .grammar (site r) "missing argument")
  if t.text != "(" then
    let mut rest := ts
    for _ in ts do
      let ⟨".",_⟩ :: _ :: tail := rest | break
      rest := tail
    return (r.take (r.length - rest.length),rest)
  let mut depth := 1
  let mut acc := [t]
  for x in ts do
    acc := x :: acc
    if x.text == "(" then depth := depth+1
    if x.text == ")" then depth := depth-1
    if depth == 0 then return (acc.reverse, r.drop acc.length)
  throw (failure .grammar t.site "unclosed argument")

structure Signature where
  name : Token
  params : Nat
  operations : List (Token × Nat)

private def aligned (body : Block) : Except Error Unit := do
  let first :: _ := body | throw (failure .grammar default "expected an indented block")
  for row in body do
    balanced row
    if (site row).column != (site first).column then
      throw (failure .grammar (site row) "align each line of the block")

private def declare (name : Token) (args : Row) (body : Block) :
    Except Error (Signature × Block) := do
  let w := wordsAt name.site
  unless args.getLast?.any (·.text == "where") && !body.isEmpty do
    throw (failure .grammar name.site "expected 'effect Name where' and operation signatures")
  balanced args
  aligned body
  let mut rest := args.dropLast
  let mut params := []
  for _ in args do
    if rest.isEmpty then break
    let (arg,more) ← atom rest
    let p ← field arg
    params := params ++ [p]
    rest := more
  let mut ops := []
  let mut ctors := []
  for row in body do
    let op :: ⟨":",_⟩ :: ty := row
      | throw (failure .grammar (site row) "expected an operation signature")
    let (inputs,result) := domains ty
    if result.isEmpty || result.getLast?.any (·.text == "->") then
      throw (failure .grammar op.site "missing operation reply type")
    let fields := inputs.flatMap fun a => a ++ w "->"
    ctors := ctors ++ [[op] ++ w ":" ++ fields ++ [name] ++ params ++ par result]
    ops := ops ++ [(op,inputs.length)]
  -- The universe pass keys the result sort by token position.
  let resultSite := (args.getLast?.map Token.site).getD name.site
  let head := w "data" ++ [name] ++ args.dropLast ++ w ": %0 Type ->" ++
    wordsAt resultSite "Type" ++ w "where"
  return (⟨name,params.length,ops⟩,head::ctors)

private def clauseTerm (sig : Signature) (params : Row) (rows : Block)
    (used : List String) : Except Error Row := do
  let s := sig.name.site
  let w := wordsAt s
  if rows.isEmpty then throw (failure .grammar s "expected handler clauses")
  aligned rows
  let mut arms := []
  for row in rows do
    let (lhs,rhs) := cut "->" row
    balanced rhs
    let label :: vars := lhs | throw (failure .grammar (site row) "missing operation")
    let some (_,arity) := sig.operations.find? (fun p => p.1.text == label.text)
      | throw (failure .scope label.site "unknown operation in handler")
    if vars.length != arity + 1 || rhs.isEmpty then
      throw (failure .grammar label.site "expected operation arguments, continuation and clause body")
    unless vars.all (fun v => surfaceName v.text) do
      throw (failure .grammar label.site "expected plain clause binders")
    if arms.any (fun (p : String × Row) => p.1 == label.text) then
      throw (failure .grammar label.site "duplicate operation clause")
    arms := (label.text,par (w "\\" ++ vars ++ w "->" ++ rhs)) :: arms
  let mut methods := []
  for (op,_) in sig.operations do
    let some arm := arms.lookup op.text
      | throw (failure .grammar (site rows.flatten) s!"missing clause for '{op.text}'")
    methods := methods ++ arm
  -- No inserted binder may shadow even a free reference in a clause.
  let fresh := fun (x : String) => Id.run do
    let mut name := x
    for _ in used do
      if !used.contains name then break
      name := name ++ "Z"
    return w name
  let x := fresh "RowsAnswer"
  let b := fresh "RowsReply"
  let op := fresh "RowsOperation"
  let a := fresh "RowsIndex"
  return par (w "\\" ++ x ++ b ++ op ++ w "->" ++ [sig.name] ++ w ". elim" ++ params ++
    w "( \\" ++ a ++ w "_ -> %1 ( %1" ++ a ++ w "->" ++ x ++ w ") ->" ++ x ++ w ")" ++
    methods ++ b ++ op)

private def effType (ty : Row) (qual : String) : Except Error (Row × Row) := do
  let (_,ret) := domains ty
  let (head,parts) ← atom ret
  unless String.join (head.map Token.text) == qual ++ "Eff" do throw (failure .typing (site ty) "expected an Eff row and result")
  let (es,a) ← atom parts
  if a.isEmpty then throw (failure .typing (site ret) "missing Eff result")
  return (es,par a)

private def doBlock (es a : Row) (body : Block) (qual : String) : Except Error Row := do
  aligned body
  let last :: steps := body.reverse | throw (failure .grammar (site es) "empty do block")
  if !(cut "<-" last).2.isEmpty then
    throw (failure .grammar (site last) "a do block must end with a computation")
  let mut term := last
  if (last.head?.any (·.text == "pure")) then
    if last.length < 2 then throw (failure .grammar (site last) "missing return value")
    term := wordsAt (site last) (qual ++ "pure") ++ es ++ a ++ par last.tail
  for row in steps do
    let w := wordsAt (site row)
    let (left,rhs) := cut "<-" row
    let x :: ⟨":",_⟩ :: ty := left
      | throw (failure .grammar (site row) "expected 'name : type <- computation'")
    if ty.isEmpty || rhs.isEmpty || !surfaceName x.text then
      throw (failure .grammar (site row) "malformed do binding")
    let computation ← match rhs with
      | ⟨"request",_⟩ :: rest => do
        let (label,rest) ← atom rest
        let (path,op) ← atom rest
        if op.isEmpty then throw (failure .grammar (site rhs) "missing operation")
        pure (w (qual ++ "perform") ++ label ++ es ++ par ty ++ path ++ par op)
      | _ => pure rhs
    term := w (qual ++ "bind") ++ es ++ par ty ++ a ++ par computation ++ par (w "\\" ++ [x] ++ w "->" ++ term)
  return term

private def expandEquation (ops : List Signature) (ty : Row) (head : Row) (body : Block)
    (used : List String) (qual := "") : Except Error Block := do
  let (lhs,rhs) := cut "=" head
  let first :: more := rhs | return head :: body
  unless ["handler","handle","do"].contains first.text && !body.isEmpty do return head :: body
  balanced ty
  balanced head
  let w := wordsAt first.site
  let finish := fun (r : Row) => [lhs ++ w "=" ++ r]
  -- Guard erased binders too, since they are implicit in the equation.
  let bound := lhs ++ ((domains ty).1.flatMap fun dom =>
    match dom with
    | ⟨"{",_⟩ :: ⟨"%0",_⟩ :: name :: _ => [name]
    | _ => [])
  if bound.any (fun t => ["bind","perform","pure","install"].contains t.text) then
    throw (failure .scope first.site "an equation binder shadows an effect combinator")
  if first.text == "do" then
    unless more.isEmpty do throw (failure .grammar first.site "put do statements on indented lines")
    let (es,a) ← effType ty qual
    for row in body.dropLast do
      if let x :: _ := row then
        if x.text != "_" && (["bind","pure","perform"].contains x.text || (es ++ a).any (·.text == x.text)) then
          throw (failure .scope x.site "do binder shadows a name used in the expansion")
    return finish (← doBlock es a body qual)
  let (arg,rest) ← atom more
  let args := if arg.head?.any (·.text == "(") then arg.tail.dropLast else arg
  let (labelPath,params) ← atom args
  let label := Token.mk (String.join (labelPath.map Token.text)) (site labelPath)
  let some sig := ops.find? (fun e => e.name.text == label.text)
    | throw (failure .scope label.site "unknown effect")
  let mut argsLeft := params
  for _ in [:sig.params] do
    if argsLeft.isEmpty then throw (failure .grammar label.site "missing effect parameter")
    argsLeft := (← atom argsLeft).2
  unless argsLeft.isEmpty do throw (failure .grammar label.site "too many effect parameters")
  let h ← clauseTerm {sig with name := label} params body used
  if first.text == "handler" then
    unless rest.map Token.text == ["where"] do
      throw (failure .grammar first.site "expected 'handler Effect where'")
    return finish h
  if rest.length < 2 || !rest.getLast?.any (·.text == "with") then
    throw (failure .grammar first.site "expected 'handle Effect computation with'")
  let (es,a) ← effType ty qual
  return finish (w (qual ++ "install") ++ arg ++ es ++ a ++ h ++ par rest.dropLast)

-- Restore just the row boundaries inside a module item.
private def linesOf (tokens : Row) : Block := Id.run do
  let mut lines := []
  for t in tokens do
    match lines with
    | (x :: xs) :: rest =>
      if x.site.line == t.site.line then lines := (t :: x :: xs) :: rest
      else lines := [t] :: lines
    | _ => lines := [t] :: lines
  return lines.reverse.map List.reverse

/-- Retain operation order and arities beside their generated indexed family.
Its ordinary constructor types carry the reply indices and field grades. -/
def moduleFamilies (items : List Row) : Except Error (List Signature × List Row) := do
  let mut ops := []
  let mut out := []
  for item in items do
    if let (⟨"effect",_⟩ :: name :: args) :: rows := linesOf item then
      if surfaceName name.text && args.getLast?.any (·.text == "where") && !(args.any (·.text == "=")) then
        let (sig,family) ← declare name args rows
        ops := sig :: ops
        out := family.flatten :: out
        continue
    out := item :: out
  return (ops,out.reverse)

/-- Only generated references receive the imported combinator qualifier.
The ordinary resolver checks lexical shadowing and all source arguments. -/
def moduleEquations (items : List Row) (ops : List Signature)
    (aliases : List String) : Except Error (List Row) := do
  let used := items.flatten.map Token.text
  let mut prior := []
  let mut out := []
  for item in items do
    let head :: body := linesOf item | continue
    let (_,rhs) := cut "=" head
    -- These words remain ordinary identifiers in equations. Recognize
    -- only a complete notation header followed by an indented block.
    let notationHead := match rhs with
      | [⟨"do",_⟩] => true
      | ⟨"handler",_⟩ :: rest => rest.getLast?.any (·.text == "where")
      | ⟨"handle",_⟩ :: rest => rest.getLast?.any (·.text == "with")
      | _ => false
    if !body.isEmpty && notationHead && (!aliases.isEmpty || body.flatten.any (·.text == "<-")) then
      let [alias] := aliases | throw (failure .scope (site rhs) "import Std.Rows under one alias for handler syntax")
      let ty := (cut ":" prior).2
      let block ← expandEquation ops ty head body used (alias ++ ".")
      out := block.flatten :: out
    else out := item :: out
    prior := item
  return out.reverse

def library : String := include_str "../../Rows.linea"

def controlSource : String := include_str "../../Scoped.linea"

def expand (blocks : List Block) (control := false) : Except Error (List Block) := do
  let mut families := []
  let mut defs := []
  for source in (if control then [library, controlSource] else [library]) do
    let lib ← (UniverseSyntax.blocks source.toUTF8).mapError Error.invalid
    let (data,code) := lib.span fun b => b.head?.bind List.head? |>.any (·.text == "data")
    families := families ++ data
    defs := defs ++ code
  let used := blocks.flatten.flatten.map Token.text
  let mut ops := []
  let mut dataBlocks := []
  let mut equations := []
  let mut ty : Option Row := none
  for block in blocks do
    let head :: rows := block | continue
    let t :: args := head | continue
    if ["data","codata","effect"].contains t.text then
      unless equations.isEmpty do throw (failure .grammar t.site "put declarations before equations")
      if t.text == "effect" then
        let name :: fields := args | throw (failure .grammar t.site "expected effect name")
        let (sig,family) ← declare name fields rows
        ops := sig :: ops
        dataBlocks := family :: dataBlocks
      else
        dataBlocks := block :: dataBlocks
    else
      if let some signature := ty then
        equations := (← expandEquation ops signature head rows used) :: equations
        ty := none
      else
        if args.head?.any (·.text == ":") then ty := some (args.tail ++ rows.flatten)
        equations := block :: equations
  return families ++ dataBlocks.reverse ++ defs ++ equations.reverse

end Linea.Surface.Effects
