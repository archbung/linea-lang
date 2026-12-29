import Linea.Core.Grade

/-! A shared expression grammar for terms, types and their arguments. -/
namespace Linea.Surface
open Core

local instance : BEq String := ⟨fun a b => decide (a = b)⟩

inductive Expr where
  | name (x : String)
  | sort
  | pi (x : Option String) (q : Grade) (domain body : Expr)
  | lam (x : String) (q : Option Grade) (domain : Option Expr) (body : Expr)
  | app (fn arg : Expr)

structure Definition where
  name : String
  signature : Expr
  body : Expr

private def grade : String → Option Grade
  | "%0" => some .zero
  | "%1" => some .one
  | "%w" => some .many
  | _ => none

private def letter (c : Char) := c.isAlpha || c == '_'

-- Scan ASCII tokens directly. The general Unicode string operations
-- bring extra axioms into this package's dependency audit.
private def bytes (s : String) : List Char :=
  s.toUTF8.data.toList.map fun b => Char.ofNat b.toNat

-- Mask comments before layout and tokenization. Keep the opening positions
-- on an explicit stack so nesting consumes no recursive parser depth.
private def stripComments (source : ByteArray) : Except String (List Char) :=
  scan (source.data.toList.map fun b => Char.ofNat b.toNat) 1 1 [] false []
where
  scan (input : List Char) (line col : Nat) (opens : List (Nat × Nat))
      (inLine : Bool) (out : List Char) : Except String (List Char) :=
    match input, opens, inLine with
    | [], [], _ => .ok out.reverse
    | [], (l,c) :: _, _ => .error s!"{l}:{c}: unterminated block comment"
    | '\r' :: '\n' :: cs, _, _ | '\n' :: cs, _, _ | '\r' :: cs, _, _ =>
      scan cs (line+1) 1 opens false ('\n' :: out)
    | _ :: cs, _, true => scan cs line col opens true out
    | '-' :: '-' :: cs, [], false => scan cs line col [] true out
    | '{' :: '-' :: cs, _, false =>
      scan cs line (col+2) ((line,col) :: opens) false (' ' :: ' ' :: out)
    | '-' :: '}' :: _, [], false => .error s!"{line}:{col}: unexpected block comment closer"
    | '-' :: '}' :: cs, _ :: rest, false =>
      scan cs line (col+2) rest false (' ' :: ' ' :: out)
    | c :: cs, [], false =>
      if c.toNat < 128 then scan cs line (col+1) [] false (c :: out)
      else .error s!"{line}:{col}: expected ASCII syntax"
    | c :: cs, _ :: _, false =>
      -- Count a UTF-8 scalar once, at its first byte.
      if 128 ≤ c.toNat && c.toNat < 192 then scan cs line col opens false out
      else scan cs line (col+1) opens false (' ' :: out)

private def identifier (s : String) : Bool :=
  (bytes s).head?.any letter && s != "Type" && s != "forall"

private def flush (word : String) (ts : List String) : Except String (List String) := do
  if word.isEmpty then return ts
  unless (grade word).isSome ||
      ((bytes word).head?.any letter && (bytes word).all fun c => letter c || c.isDigit) do
    throw s!"invalid token '{word}'"
  return word :: ts

private def lex (s : List Char) : Except String (List String) :=
  scan s "" []
where
  scan : List Char → String → List String → Except String (List String)
    | [], word, ts => List.reverse <$> flush word ts
    | '-' :: '>' :: cs, word, ts => do scan cs "" ("->" :: (← flush word ts))
    | c :: cs, word, ts => do
      if c.isWhitespace then scan cs "" (← flush word ts)
      else if ['(', ')', '.', ':', '=', '\\'].contains c then
        scan cs "" (String.singleton c :: (← flush word ts))
      else scan cs (word.push c) ts

private abbrev Parser := StateT (List String) (Except String)

private def takeToken : Parser String := do
  let t :: ts ← get | throw "unexpected end of input"
  set ts
  return t

private def expect (what : String) : Parser Unit := do
  let t ← takeToken
  unless t == what do throw s!"expected '{what}', got '{t}'"

private def binderName : Parser String := do
  let t ← takeToken
  unless identifier t do throw s!"expected binder name, got '{t}'"
  return t

private def marker : Parser (Option Grade) := do
  let t :: ts ← get | return none
  let some q := grade t | return none
  set ts
  return some q

private def namedDomain : List String → Bool
  | "(" :: x :: ":" :: _ => identifier x
  | "(" :: q :: x :: ":" :: _ => (grade q).isSome && identifier x
  | _ => false

-- Each descent consumes a delimiter. The number of tokens bounds nesting.
private def expression : Nat → Parser Expr
  | 0 => throw "expected expression"
  | n+1 => do
    let ts ← get
    if ts.head? == some "\\" then
      expect "\\"
      let mut binders := []
      for _ in ts do
        match (← get).head? with
        | some "->" => break
        | some "(" =>
          expect "("
          let q ← marker
          let x ← binderName
          let a ← if (← get).head? == some ":" then do
              expect ":"
              pure (some (← expression n))
            else pure none
          expect ")"
          binders := (x, q, a) :: binders
        | _ => binders := (← binderName, none, none) :: binders
      if binders.isEmpty then throw "expected a lambda binder"
      expect "->"
      let body ← expression n
      return binders.foldl (fun b (x,q,a) => .lam x q a b) body
    if namedDomain ts then
      expect "("
      let q ← marker
      let x ← binderName
      expect ":"
      let a ← expression n
      expect ")"
      expect "->"
      return .pi (some x) (q.getD .many) a (← expression n)
    let q ← marker
    let mut head : Option Expr := none
    for _ in ts do
      match (← get).head? with
      | none | some ")" | some "->" => break
      | _ =>
        let t ← takeToken
        let atom ← match t with
          | "(" => do
            let a ← expression n
            expect ")"
            pure a
          | "Type" => pure Expr.sort
          | x => do
            unless identifier x do throw s!"unexpected '{x}' in expression"
            if (← get).head? == some "." then
              expect "."
              pure (.name (x ++ "." ++ (← binderName)))
            else pure (.name x)
        head := some (match head with
          | none => atom
          | some f => .app f atom)
    let some a := head | throw "expected expression"
    if (← get).head? == some "->" then
      expect "->"
      return .pi none (q.getD .many) a (← expression n)
    if q.isSome then throw "a graded domain needs an arrow"
    return a

private def complete (ts : List String) : Except String Expr := do
  let (e, rest) ← (expression ts.length).run ts
  if let t :: _ := rest then throw s!"unexpected '{t}'"
  return e

def parse (source : String) : Except String Expr := do
  complete (← lex (← stripComments source.toUTF8))

private def definition (sigLine eqLine : List Char) : Except String Definition := do
  let x :: ":" :: ts ← lex sigLine | throw "expected a signature"
  unless identifier x do throw "expected a definition name"
  let signature ← complete ts
  let y :: rhs ← lex eqLine | throw s!"expected equation for '{x}'"
  unless x == y do throw s!"expected equation for '{x}', got '{y}'"
  let (xs, rest) := rhs.span identifier
  let "=" :: body := rest | throw s!"expected '=' in equation for '{x}'"
  return ⟨x, signature, xs.foldr (fun z b => .lam z none none b) (← complete body)⟩

/-- Start signatures and equations in column one. Indent continuation lines. -/
private def groups (source : ByteArray) : Except String (List (List (List Char))) := do
  let mut blocks := []
  for cs in (← stripComments source).splitOn '\n' do
    if cs.all Char.isWhitespace then continue
    if cs.head?.any Char.isWhitespace then
      let g :: gs := blocks | throw "unexpected indentation"
      blocks := (cs :: g) :: gs
    else blocks := [cs] :: blocks
  if blocks.isEmpty then throw "expected a definition"
  return blocks.reverse.map List.reverse

private def pairs : List (List (List Char)) → Except String (List Definition)
  | [] => pure []
  | [_] => .error "missing equation"
  | s :: e :: rest => do return (← definition s.flatten e.flatten) :: (← pairs rest)

def parseFileBytes (source : ByteArray) : Except String (List Definition) := do
  pairs (← groups source)

def parseFile (source : String) := parseFileBytes source.toUTF8

structure DataDecl where
  name : String
  params : List (String × Expr)
  index : Option Expr
  ctors : List (String × Expr)

private def header : Parser DataDecl := do
  expect "data"
  let name ← binderName
  let mut params : List (String × Expr) := []
  for _ in (← get) do
    if (← get).head? != some "(" then break
    expect "("
    expect "%0"
    let x ← binderName
    if x == name || params.any (fun p => p.1 == x) then throw s!"duplicate parameter '{x}'"
    expect ":"
    let a ← expression (← get).length
    expect ")"
    params := (x,a) :: params
  expect ":"
  let "where" :: ts := (← get).reverse | throw "expected 'where' after family type"
  let ty ← liftM (complete ts.reverse)
  let index ← match ty with
    | .sort => pure none
    | .pi _ .zero a .sort => pure (some a)
    | _ => throw "expected Type or one explicit %0 index followed by -> Type"
  return ⟨name, params.reverse, index, []⟩

-- The first constructor sets the block indentation. A deeper line
-- continues the current signature, even across comments and blank lines.
private def constructors (lines : List (List Char)) : Except String (List (String × Expr)) := do
  let indent := fun (cs : List Char) => (cs.takeWhile Char.isWhitespace).length
  let first :: _ := lines | return []
  let mut blocks := []
  for cs in lines do
    if indent cs < indent first then throw "misaligned constructor"
    if indent cs == indent first then blocks := [cs] :: blocks
    else
      let g :: gs := blocks | throw "missing constructor"
      blocks := (cs :: g) :: gs
  let mut ctors : List (String × Expr) := []
  for block in blocks.reverse do
    let x :: ":" :: ts ← lex block.reverse.flatten | throw "expected a constructor signature"
    unless identifier x && !["elim", "elimW", "elim0"].contains x do
      throw s!"invalid or reserved constructor '{x}'"
    if ctors.any (fun p => p.1 == x) then throw s!"duplicate constructor '{x}'"
    ctors := (x, ← complete ts) :: ctors
  return ctors.reverse

/-- A declaration prefix followed by ordinary signed definitions. -/
def parseSource (source : ByteArray) : Except String (List DataDecl × List Definition) := do
  let mut ds := []
  let blocks ← groups source
  for block in blocks do
    let line :: lines := block | throw "empty block"
    let ts ← lex line
    -- Keep data and where available as ordinary identifiers outside a header.
    let "data" :: x :: _ := ts | break
    unless identifier x do break
    let (decl, _) ← header.run ts
    let ctors ← (constructors lines).mapError fun e => s!"{decl.name}: {e}"
    ds := {decl with ctors} :: ds
  return (ds.reverse, ← pairs (blocks.drop ds.length))

end Linea.Surface
