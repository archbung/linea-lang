import Linea.Core.Grade
import Linea.Surface.Diagnostic

/-! A shared expression grammar for terms, types and their arguments. -/
namespace Linea.Surface
open Core

local instance : BEq String := ⟨fun a b => decide (a = b)⟩

structure Token where
  text : String
  site : Span

/-- An anonymous binder keeps its source token but has no lookup key. -/
def Token.binding (t : Token) : Option String :=
  if t.text == "_" then none else some t.text

inductive Expr where
  | name (token : Token)
  | sort (site : Span)
  | omitted (site : Span)
  -- A module reference can expand to an application. Use the same
  -- expression to determine the family and to apply the eliminator.
  | caseHead (scrutinee : Expr) (labels : List (Token × Nat))
  | pi (site : Span) (x : Option String) (q : Grade) (domain body : Expr) (hidden : Bool)
  | braced (site : Span) (label : Option Token) (value : Expr)
  | lam (binder : Token) (q : Option Grade) (domain : Option Expr) (body : Expr)
  | app (fn arg : Expr)

def Expr.site : Expr → Span
  | .name t | .lam t .. => t.site
  | .caseHead e _ => e.site
  | .sort s | .pi s .. | .omitted s | .braced s .. => s
  | .app f _ => f.site

structure Definition where
  name : Token
  signature : Expr
  body : Expr

private def problem (s : Span) (msg : String) : Diagnostic := ⟨.grammar,s,msg,none⟩

def grade : String → Option Grade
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
private def stripComments (source : ByteArray) : Except Diagnostic (List Char) :=
  scan (source.data.toList.map fun b => Char.ofNat b.toNat) 1 1 [] false []
where
  scan (input : List Char) (line col : Nat) (opens : List (Nat × Nat))
      (inLine : Bool) (out : List Char) : Except Diagnostic (List Char) :=
    match input, opens, inLine with
    | [], [], _ => .ok out.reverse
    | [], (l,c) :: _, _ => .error (problem ⟨l,c,2⟩ "unterminated block comment")
    | '\r' :: '\n' :: cs, _, _ | '\n' :: cs, _, _ | '\r' :: cs, _, _ =>
      scan cs (line+1) 1 opens false ('\n' :: out)
    | _ :: cs, _, true => scan cs line col opens true out
    | '-' :: '-' :: cs, [], false => scan cs line col [] true out
    | '{' :: '-' :: cs, _, false =>
      scan cs line (col+2) ((line,col) :: opens) false (' ' :: ' ' :: out)
    | '-' :: '}' :: _, [], false => .error (problem ⟨line,col,2⟩ "unexpected block comment closer")
    | '-' :: '}' :: cs, _ :: rest, false =>
      scan cs line (col+2) rest false (' ' :: ' ' :: out)
    | c :: cs, [], false =>
      if c.toNat < 128 then scan cs line (col+1) [] false (c :: out)
      else .error (problem ⟨line,col,1⟩ "expected ASCII syntax")
    | c :: cs, _ :: _, false =>
      -- Count a UTF-8 scalar once, at its first byte.
      if 128 ≤ c.toNat && c.toNat < 192 then scan cs line col opens false out
      else scan cs line (col+1) opens false (' ' :: out)

def identifier (s : String) : Bool :=
  (bytes s).head?.any letter && s != "Type" && s != "forall"

-- Explicit Core shares the lexical identifier test above. Only the
-- surface grammar reserves these two words.
def surfaceName (s : String) := identifier s && s != "case" && s != "of"

private def lex (line : Nat) (s : List Char) (levels : Bool) (numbers := false) : Except Diagnostic (List Token) :=
  scan s 1 "" []
where
  flush (col : Nat) (word : String) (ts : List Token) : Except Diagnostic (List Token) := do
    if word.isEmpty then return ts
    let chars := bytes word
    let site := Span.mk line (col - chars.length) chars.length
    unless (!levels && word == "#run") || (grade word).isSome || ((levels || numbers) && chars.all Char.isDigit) ||
        (chars.head?.any letter && chars.all fun c => letter c || c.isDigit) do
      let shown := String.ofList (chars.map fun c => if c.toNat < 32 || c.toNat == 127 then '?' else c)
      throw (problem site s!"invalid token '{shown}'")
    return ⟨word,site⟩ :: ts
  scan : List Char → Nat → String → List Token → Except Diagnostic (List Token)
    | [], col, word, ts => List.reverse <$> flush col word ts
    | '<' :: '-' :: cs, col, word, ts => do
      scan cs (col+2) "" (⟨"<-",⟨line,col,2⟩⟩ :: (← flush col word ts))
    | '-' :: '>' :: cs, col, word, ts => do
      scan cs (col+2) "" (⟨"->",⟨line,col,2⟩⟩ :: (← flush col word ts))
    | c :: cs, col, word, ts => do
      if c.isWhitespace then scan cs (col+1) "" (← flush col word ts)
      else if ['(', ')', '.', ':', '=', '\\', '{', '}'].contains c then
        scan cs (col+1) "" (⟨String.singleton c,⟨line,col,1⟩⟩ :: (← flush col word ts))
      else scan cs (col+1) (word.push c) ts

private abbrev Parser := StateT (List Token) (Except Diagnostic)

private def start (ts : List Token) : Span :=
  (ts.head?.map Token.site).getD ⟨1,1,1⟩

-- A missing token belongs immediately after the preceding token.
private def after (ts : List Token) : Span :=
  match ts.getLast? with
  | some ⟨_,s⟩ => {s with column := s.column+s.width, width := 1}
  | none => ⟨1,1,1⟩

private def missing (msg : String) := problem default msg

private def locate (ts : List Token) (d : Diagnostic) : Diagnostic :=
  if d.site.line == 0 then {d with site := after ts} else d

private def takeToken : Parser Token := do
  let t :: ts ← get | throw (missing "unexpected end of input")
  set ts
  return t

private def peek : Parser (Option String) := do
  return (← get).head?.map Token.text

private def expect (what : String) : Parser Unit := do
  let t ← takeToken
  unless t.text == what do throw (problem t.site s!"expected '{what}', got '{t.text}'")

-- A specialized global can appear as a term or at the head of its
-- declaration. It can never introduce a local variable or field name.
private def localNameOK (s : String) :=
  surfaceName s && (bytes s).all (fun c => letter c || c.isDigit)

private def binderName : Parser Token := do
  let t ← takeToken
  unless surfaceName t.text do throw (problem t.site s!"expected binder name, got '{t.text}'")
  unless localNameOK t.text do throw (problem t.site "expected a plain binder name")
  return t

private def marker : Parser (Option Grade) := do
  let t :: ts ← get | return none
  let some q := grade t.text | return none
  set ts
  return some q

private def namedDomain : List Token → Bool
  | ⟨"(",_⟩ :: x :: ⟨":",_⟩ :: _ => identifier x.text
  | ⟨"(",_⟩ :: q :: x :: ⟨":",_⟩ :: _ => (grade q.text).isSome && identifier x.text
  | _ => false

-- Each descent consumes a delimiter. The number of tokens bounds nesting.
private def expression : Nat → Parser Expr
  | 0 => throw (missing "expected expression")
  | n+1 => do
    let ts ← get
    if (← peek) == some "\\" then
      expect "\\"
      let mut binders := []
      for _ in ts do
        match (← peek) with
        | some "->" => break
        | some "(" =>
          expect "("
          let q ← marker
          let x ← binderName
          let a ← if (← peek) == some ":" then do
              expect ":"
              pure (some (← expression n))
            else pure none
          expect ")"
          binders := (x, q, a) :: binders
        | _ => binders := (← binderName, none, none) :: binders
      if binders.isEmpty then throw (problem (start ts) "expected a lambda binder")
      expect "->"
      let body ← expression n
      return binders.foldl (fun b (x,q,a) => .lam x q a b) body
    if (← peek) == some "{" then
      expect "{"
      expect "%0"
      let x ← binderName
      if x.binding.isNone then throw (problem x.site "a hidden binder needs a name")
      expect ":"
      let a ← expression n
      expect "}"
      expect "->"
      return .pi x.site x.binding .zero a (← expression n) true
    if namedDomain ts then
      expect "("
      let q ← marker
      let x ← binderName
      expect ":"
      let a ← expression n
      expect ")"
      expect "->"
      let site := if x.binding.isNone then x.site else start ts
      return .pi site x.binding (q.getD .many) a (← expression n) false
    let q ← marker
    let mut head : Option Expr := none
    for _ in ts do
      match (← peek) with
      | none | some ")" | some "}" | some "->" => break
      | _ =>
        let t ← takeToken
        let atom ← match t.text with
          | "(" => do
            let a ← expression n
            expect ")"
            pure a
          | "{" => do
            let label ← match ← get with
              | x :: ⟨"=",_⟩ :: rest => do
                unless localNameOK x.text && x.binding.isSome do
                  throw (problem x.site "expected a hidden argument name")
                set rest
                pure (some x)
              | _ => pure none
            let value ← if (← peek) == some "_" then do
                pure (Expr.omitted (← takeToken).site)
              else expression n
            expect "}"
            pure (Expr.braced t.site label value)
          | "Type" => pure (Expr.sort t.site)
          | "_" => do
            if head.isNone then throw ⟨.scope,t.site,"'_' cannot be used as an expression",none⟩
            pure (Expr.omitted t.site)
          | x => do
            unless surfaceName x do throw (problem t.site s!"unexpected '{x}' in expression")
            let mut name := t
            for _ in ts do
              if (← peek) != some "." then break
              expect "."
              let y ← binderName
              if y.binding.isNone then
                throw ⟨.scope,y.site,"'_' cannot be used as a constructor name",none⟩
              let width := if y.site.line == t.site.line then
                  y.site.column + y.site.width - t.site.column else t.site.width
              name := ⟨name.text ++ "." ++ y.text, {t.site with width}⟩
            pure (.name name)
        head := some (match head with
          | none => atom
          | some f => .app f atom)
    let some a := head | do
      let t :: _ ← get | throw (missing "expected expression")
      throw (problem t.site "expected expression")
    if (← peek) == some "->" then
      expect "->"
      return .pi (start ts) none (q.getD .many) a (← expression n) false
    if q.isSome then throw (problem (start ts) "a graded domain needs an arrow")
    return a

private def complete (ts : List Token) : Except Diagnostic Expr := do
  let (e, rest) ← ((expression ts.length).run ts).mapError (locate ts)
  if let t :: _ := rest then throw (problem t.site s!"unexpected '{t.text}'")
  return e

private abbrev Line := List Token
private abbrev Block := List Line

-- Keep physical positions on every token when flattening a logical line.
private def lines (source : ByteArray) (levels := false) (numbers := false) : Except Diagnostic (List Line) := do
  let mut result := []
  for (cs,i) in ((← stripComments source).splitOn '\n').zipIdx do
    if cs.all Char.isWhitespace then continue
    result := (← lex (i+1) cs levels numbers) :: result
  return result.reverse

/-- Explicit Core shares comments and token locations, and accepts decimal levels. -/
def coreTokens (source : ByteArray) : Except Diagnostic (List Token) := do
  return (← lines source true).flatten

def parse (source : String) : Except Diagnostic Expr := do
  complete (← lines source.toUTF8).flatten

-- An experimental flat case occupies the entire equation body.
private def equationBody (ts : Line) : Except Diagnostic Expr := do
  let ⟨"case",_⟩ :: args := ts | return ← complete ts
  let scrut :: rest := args | throw (problem (after ts) "expected a named scrutinee")
  unless surfaceName scrut.text && scrut.binding.isSome do
    throw (problem scrut.site "expected a named scrutinee")
  let ⟨"of",kw⟩ :: branches := rest
    | throw (problem (if rest.isEmpty then after ts else start rest) "expected 'of' after scrutinee")
  let first :: rest := branches | throw (problem (after ts) "expected a case branch")
  unless first.site.line > kw.line do
    throw (problem first.site "start each branch on an indented line")
  let indent := first.site.column
  let mut groups := []
  for t in first :: rest do
    if t.site.column < indent then throw (problem t.site "misaligned branch")
    if t.site.column == indent then groups := [t] :: groups
    else
      let g :: gs := groups | throw (problem t.site "expected a branch")
      groups := (t :: g) :: gs
  let mut labels := []
  let mut methods := []
  for g in groups do
    let branch := g.reverse
    let tag :: row := branch | throw (problem kw "expected a branch")
    unless localNameOK tag.text && tag.binding.isSome do
      throw (problem tag.site "expected a constructor name")
    let (xs,rest) := row.span fun t => localNameOK t.text
    let ⟨"->",_⟩ :: body := rest
      | throw (problem (if rest.isEmpty then after branch else start rest) "expected '->' after pattern")
    if body.isEmpty then throw (problem (after row) "expected a branch body")
    labels := (tag,xs.length) :: labels
    methods := xs.foldr (fun x b => Expr.lam x none none b) (← complete body) :: methods
  return .app (methods.foldl Expr.app (.caseHead (.name scrut) labels)) (.name scrut)

/-- Only the leading telescope of a signature can declare visibility.
A hidden binder also supplies its name to the equation body. -/
def Expr.visibility : Expr → List (Option String)
  | .pi _ x _ _ b hidden => (if hidden then x else none) :: b.visibility
  | _ => []

-- Check the entire telescope even if the equation stops before a hidden
-- binder. Inherited constructor parameters precede all written fields.
def Expr.hiddenConflict (ty : Expr) (seen : List (String × Span) := []) : Option Diagnostic := do
  let .pi site x _ _ rest hidden := ty | none
  if hidden then
    let some label := x | none
    if let some prior := seen.lookup label then
      return ⟨.grammar,site,s!"duplicate hidden binder '{label}'",some (prior,"first declared here")⟩
    rest.hiddenConflict ((label,site) :: seen)
  else rest.hiddenConflict seen

private def equationBinders (signature : Expr) (xs : List Token) :
    Except Diagnostic (List Token) := do
  let mut ty := signature
  let mut rest := xs
  let mut out := []
  if let some issue := signature.hiddenConflict then throw issue
  for _ in signature.visibility do
    let .pi site x _ _ body implicitArg := ty | break
    ty := body
    if implicitArg then
      let some name := x | throw (problem site "a hidden binder needs a name")
      if xs.any (fun t => t.text == name) then
        throw (problem site s!"hidden binder '{name}' conflicts with another equation binder")
      out := Token.mk name site :: out
    else
      let t :: ts := rest | break
      rest := ts
      out := t :: out
  return out.reverse ++ rest

/-- Keep the boundary between equation parameters and written lambdas.
The plain syntax API still exposes the folded definition. -/
structure Equation extends Definition where
  binderCount : Nat

private def definition (sigLine eqLine : Line) : Except Diagnostic Equation := do
  let x :: ⟨":",_⟩ :: ts := sigLine | throw (problem (start sigLine) "expected a signature")
  unless surfaceName x.text do throw (problem x.site s!"expected a definition name, got '{x.text}'")
  if ts.isEmpty then throw (problem (after sigLine) "expected a type")
  let signature ← complete ts
  let y :: rhs := eqLine | throw (problem (after sigLine) s!"expected equation for '{x.text}'")
  unless x.text == y.text do
    throw ⟨.grammar,y.site,s!"expected equation for '{x.text}', got '{y.text}'",
      some (x.site,"signature declared here")⟩
  let (xs, rest) := rhs.span (fun t => localNameOK t.text)
  if let t :: _ := rest then
    if ["case","of"].contains t.text then
      throw (problem t.site s!"reserved word '{t.text}' cannot be an equation parameter")
  let ⟨"=",_⟩ :: body := rest
    | throw (problem (if rest.isEmpty then after eqLine else start rest)
        s!"expected '=' in equation for '{x.text}'")
  if body.isEmpty then throw (problem (after eqLine) "expected an equation body")
  let binders ← equationBinders signature xs
  return ⟨⟨x, signature, binders.foldr (fun z b => .lam z none none b) (← equationBody body)⟩, binders.length⟩

private def groups (source : ByteArray) (numbers := false) : Except Diagnostic (List Block) := do
  let mut blocks := []
  for ts in ← lines source false numbers do
    if (start ts).column > 1 then
      let g :: gs := blocks | throw (problem (start ts) "unexpected indentation")
      blocks := (ts :: g) :: gs
    else blocks := [ts] :: blocks
  if blocks.isEmpty then throw (problem ⟨1,1,1⟩ "expected a definition")
  return blocks.reverse.map List.reverse

private def pairs : List Block → Except Diagnostic (List Equation)
  | [] => pure []
  | s :: tail => do
    let row := s.flatten
    match row with
    | x :: ⟨":",_⟩ :: _ =>
      let e :: rest := tail | throw (problem x.site s!"missing equation for '{x.text}'")
      return (← definition row e.flatten) :: (← pairs rest)
    | x :: rest =>
      if x.text == "data" && rest.any (fun t => t.text == "where") && rest.any (fun t => t.text == ":") then
        throw (problem x.site "put data declarations before definitions")
      if rest.any (fun t => t.text == "=") then
        throw (problem x.site s!"missing signature for '{x.text}' before its equation")
      throw (problem x.site "expected a signature")
    | [] => throw (problem (start row) "expected a signature")

def parseEquations (source : ByteArray) : Except Diagnostic (List Equation) := do
  pairs (← groups source)

def parseFileBytes (source : ByteArray) : Except Diagnostic (List Definition) := do
  return (← parseEquations source).map Equation.toDefinition

def parseFile (source : String) := parseFileBytes source.toUTF8

structure DataDecl where
  name : Token
  params : List (Token × Expr)
  index : Option Expr
  /-- Constructors for data, observation signatures for codata. -/
  ctors : List (Token × Expr)
  codata : Bool := false
  /-- The final Type in the parsed family type. Preserve its site through
  renaming so a module can recover its level without parsing the header again. -/
  sortSite : Span

private def header (codata : Bool) : Parser DataDecl := do
  expect (if codata then "codata" else "data")
  let name ← takeToken
  unless surfaceName name.text do throw (problem name.site s!"expected binder name, got '{name.text}'")
  if name.binding.isNone then
    throw ⟨.declaration,name.site,"expected a family name instead of '_'",none⟩
  let mut params : List (Token × Expr) := []
  for _ in (← get) do
    if (← peek) != some "(" then break
    expect "("
    expect "%0"
    let x ← binderName
    if x.text == name.text then
      throw ⟨.grammar,x.site,s!"parameter '{x.text}' conflicts with the family name",
        some (name.site,"family declared here")⟩
    if x.binding.isSome then
      if let some (first,_) := params.find? (fun p => p.1.text == x.text) then
        throw ⟨.grammar,x.site,s!"duplicate parameter '{x.text}'",some (first.site,"first declared here")⟩
    expect ":"
    let a ← expression (← get).length
    expect ")"
    params := (x,a) :: params
  expect ":"
  let ⟨"where",last⟩ :: ts := (← get).reverse | throw (missing "expected 'where' after family type")
  if ts.isEmpty then throw (problem last "expected a family type")
  let ty ← liftM (complete ts.reverse)
  let (index,site) ← match ty with
    | .sort s => pure (none,s)
    | .pi _ _ .zero a (.sort s) false => pure (some a,s)
    | _ => throw (problem ty.site "expected Type or one explicit %0 index followed by -> Type")
  return ⟨name, params.reverse, index, [], codata, site⟩

-- The ordinary arrow parser defaults an absent grade to %w. Require the
-- actual marker at the anonymous receiver's site before discarding tokens.
private def checkReceiver (indexed : Bool) (ts : List Token) (ty : Expr) :
    Except Diagnostic Unit := do
  let receiver := match indexed, ty with
    | true, .pi _ _ .zero _ body _ => body
    | _, _ => ty
  if let .pi site none _ _ _ false := receiver then
    if ts.any fun t => t.site == site && (t.text == "%1" || t.text == "%w") then return
  throw (problem receiver.site "write the receiver as an anonymous domain with %1 or %w")

private def members (decl : DataDecl) (input : Block) : Except Diagnostic DataDecl := do
  let first :: _ := input | return decl
  let kind := if decl.codata then "observation" else "constructor"
  let article := if decl.codata then "an observation" else "a constructor"
  let reserved := if decl.codata then ["_", "intro", "roll"] else ["_", "elim", "elimW", "elim0"]
  let indent := (start first).column
  let mut blocks := []
  for ts in input do
    if (start ts).column < indent then throw (problem (start ts) s!"misaligned {kind}")
    if (start ts).column == indent then blocks := [ts] :: blocks
    else
      let g :: gs := blocks | throw (problem (start ts) s!"missing {kind}")
      blocks := (ts :: g) :: gs
  let mut ctors : List (Token × Expr) := []
  for block in blocks.reverse do
    let row := block.reverse.flatten
    let x :: ⟨":",_⟩ :: ts := row | throw (problem (start row) s!"expected {article} signature")
    unless localNameOK x.text && !reserved.contains x.text do
      throw ⟨.declaration,x.site,s!"invalid or reserved {kind} '{x.text}'",none⟩
    if let some (prior,_) := ctors.find? (fun p => p.1.text == x.text) then
      throw ⟨.declaration,x.site,s!"duplicate {kind} '{x.text}'",some (prior.site,"first declared here")⟩
    if ts.isEmpty then throw (problem (after row) s!"expected {article} type")
    let ty ← complete ts
    if decl.codata then checkReceiver decl.index.isSome ts ty
    ctors := (x, ty) :: ctors
  return {decl with ctors := ctors.reverse}

private def familyBlock (ts : Line) (rest : Block) : Except Diagnostic DataDecl := do
  let codata := ts.head?.any (·.text == "codata")
  let (decl, _) ← ((header codata).run ts).mapError (locate ts)
  members decl rest

structure Program where
  declarations : List DataDecl
  definitions : List Definition
  runs : List Expr

-- Run expressions follow all declarations and equations. Keep their tokens
-- in the ordinary layout and comment pass so diagnostics use file positions.
def parseProgram (source : ByteArray) : Except Diagnostic (List DataDecl × List Equation × List Expr) := do
  let mut ds := []
  let blocks ← groups source
  for block in blocks do
    let ts :: rest := block | throw (problem ⟨1,1,1⟩ "empty block")
    let keyword :: x :: _ := ts | break
    unless (keyword.text == "data" || keyword.text == "codata") && identifier x.text do break
    ds := (← familyBlock ts rest) :: ds
  let (defs,commands) := (blocks.drop ds.length).span fun b =>
    match b with
    | (⟨"#run",_⟩ :: _) :: _ => false
    | _ => true
  let defs ← pairs defs
  let mut runs := []
  for block in commands do
    let row := block.flatten
    let ⟨"#run",_⟩ :: ts := row | throw (problem (start row) "expected '#run' after run commands")
    if ts.isEmpty then throw (problem (after row) "expected an expression after '#run'")
    runs := (← complete ts) :: runs
  return ⟨ds.reverse, defs, runs.reverse⟩

def parseSource (source : ByteArray) : Except Diagnostic Program := do
  let (decls,defs,runs) ← parseProgram source
  return ⟨decls,defs.map Equation.toDefinition,runs⟩

namespace UniverseSyntax

/-- Keep decimal level arguments and the original source spans. -/
def blocks (input : ByteArray) : Except Diagnostic (List (List (List Token))) :=
  groups input true

def family (ts : List Token) (rest : List (List Token)) : Except Diagnostic DataDecl :=
  familyBlock ts rest

end UniverseSyntax

namespace ModuleSyntax

/-- One header followed by a layout block. Keep original coordinates. -/
def rows (source : ByteArray) : Except Diagnostic (List Token × List (List Token)) := do
  let head :: body ← lines source false true | throw (problem ⟨1,1,1⟩ "expected a module header")
  let indent := (start (body.headD [])).column
  let mut blocks := []
  for row in body do
    if (start row).column < indent then throw (problem (start row) "misaligned module item")
    if (start row).column == indent then blocks := [row] :: blocks
    else
      let g :: gs := blocks | throw (problem (start row) "missing module item")
      blocks := (row :: g) :: gs
  return (head, blocks.reverse.map fun b => b.reverse.flatten)

def term (ts : List Token) := complete ts
def equation (sigLine eqLine : List Token) := definition sigLine eqLine

/-- A data item is a header followed by zero or more indented rows.
The header determines where the constructor sub-block begins. -/
def dataBlock (tokens : List Token) : Except Diagnostic DataDecl := do
  let site := start tokens
  let (head,tail) := tokens.span fun t => t.site.line == site.line
  let (decl, _) ← ((header (head.head?.any (·.text == "codata"))).run head).mapError (locate head)
  let mut rows := []
  for tok in tail do
    match rows with
    | (t :: rest) :: done =>
      if t.site.line == tok.site.line then rows := (tok :: t :: rest) :: done
      else rows := [tok] :: rows
    | _ => rows := [tok] :: rows
  members decl (rows.reverse.map List.reverse)


end ModuleSyntax
end Linea.Surface
