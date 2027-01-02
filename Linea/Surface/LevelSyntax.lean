import Linea.Surface.Elaboration

/-! Resolve level arguments in the declaration telescope. A specialization
request carries a declaration position and the complete ordered tuple. -/
namespace Linea.Surface.Universes
open Core Core.Scheme
local instance : BEq String := ⟨fun a b => decide (a = b)⟩

abbrev Row := List Token
inductive Kind where
  | family | equation | run
  deriving DecidableEq

structure Decl where
  id : Nat
  name : Token
  vars : List String
  kind : Kind
  rows : List Row
  codata : Bool := false
  /-- The prelude opens constructor names at its all-zero instances. -/
  prelude : Bool := false
  /-- Modules have already resolved imports and local scope. Rebuild the
  resolved syntax from the specialized free references. -/
  template : Option (Token → List Row → Except Error (DataDecl ⊕ Equation ⊕ Expr)) := none

def Decl.zeroRequest {p} (d : Decl) : Request p :=
  ⟨d.id,List.replicate d.vars.length .zero⟩

def binder (ts : Row) : Except Error (List String × Row) := do
  let ⟨"{",site⟩::rest := ts | return ([],ts)
  let (names,tail) := rest.span fun t => surfaceName t.text
  let ⟨":",_⟩::⟨"Level",_⟩::⟨"}",_⟩::tail := tail
    | throw (failure .grammar site "expected a declaration binder such as {u v : Level}")
  if names.isEmpty then throw (failure .grammar site "empty level binder")
  let mut vars := []
  for t in names do
    if ["_","max","suc","Level"].contains t.text || vars.contains t.text then
      throw (failure .scope t.site "invalid or repeated level parameter")
    vars := t.text :: vars
  return (vars.reverse,tail)

/-- Data precedes signed equations. Requests come last. -/
def declarationsOfBlocks (blocks : List (List Row)) (prior : List Decl := []) :
    Except Error (List Decl) := do
  let mut rest := blocks
  let mut ds := prior.reverse
  for _ in blocks do
    let (head::body)::tail := rest | break
    let t::ts := head | throw (failure .grammar default "empty declaration")
    let id := ds.length
    rest := tail
    if t.text == "#run" then
      if ts.isEmpty && body.isEmpty then
        let site := {t.site with column := t.site.column + t.site.width, width := 1}
        throw (failure .grammar site "expected an expression after '#run'")
      ds := {id,name := t,vars := [],kind := .run,rows := [ts ++ body.flatten]} :: ds
      continue
    let data := (t.text == "data" || t.text == "codata") && ts.head?.any fun x => identifier x.text
    if ds.any fun d => d.kind == .run then
      throw (failure .grammar t.site "expected '#run' after run commands")
    if data && ds.any (fun d => d.id >= prior.length && d.kind != .family) then
      throw (failure .grammar t.site "put data declarations before definitions")
    let name::args := (if data then ts else head ++ body.flatten)
      | throw (failure .grammar t.site "missing family name")
    if data && name.binding.isNone then
      throw (failure .declaration name.site "expected a family name instead of '_'")
    unless surfaceName name.text do
      throw (failure .grammar name.site s!"expected a declaration name, got '{name.text}'")
    if name.binding.isSome && ds.any (fun d => d.name.text == name.text) then
      throw (failure .scope name.site "invalid or repeated declaration name")
    let (vars,row) ← binder args
    if data then
      -- Constructors must respect earlier family names. A constructor
      -- with a short alias also shares scope with imported definitions.
      if t.text == "data" then
        let indent := (body.headD []).head?.map (·.site.column)
        for r in body do
          let c :: _ := r | continue
          if some c.site.column != indent then continue
          if prior.any (fun d => d.prelude && d.name.text == c.text &&
              (d.kind == .family || vars.isEmpty)) then
            throw (failure .scope c.site s!"duplicate name '{c.text}'")
      ds := {id,name,vars,kind := .family,rows := row::body,codata := t.text == "codata"} :: ds
    else
      unless row.head?.any (·.text == ":") do
        if row.any (·.text == "=") then
          throw (failure .grammar name.site s!"missing signature for '{name.text}' before its equation")
        throw (failure .grammar name.site "expected a signature")
      let eq::more := tail | throw (failure .grammar name.site s!"missing equation for '{name.text}'")
      let x::rhs := eq.flatten | throw (failure .grammar name.site "empty equation")
      unless x.text == name.text do
        throw (failure .grammar x.site s!"expected equation for '{name.text}', got '{x.text}'"
          (some (name.site,"signature declared here")))
      rest := more
      ds := {id,name,vars,kind := .equation,rows := [row,rhs]} :: ds
  return ds.reverse

def declarations (input : ByteArray) (prior : List Decl := []) : Except Error (List Decl) := do
  declarationsOfBlocks (← (UniverseSyntax.blocks input).mapError Error.invalid) prior

variable {p : Nat}
abbrev Vars (p : Nat) := List (String × Level p)

private def decimal (s : String) : Option Nat := do
  let bytes := s.toUTF8.data.toList
  if bytes.isEmpty then none else
    let mut n := 0
    for c in bytes do
      if c.toNat < 48 || c.toNat > 57 then return ← none
      n := min 1025 (10*n + (c.toNat-48))
    return n

private def levelHead (vars : Vars p) (ts : Row) : Bool :=
  (ts.dropWhile fun x => x.text == "(").head?.any fun x =>
    (decimal x.text).isSome || (vars.lookup x.text).isSome || ["suc","max"].contains x.text

/-- A braced term such as List.Nil {Bit} stays a term. A named hidden
argument remains a term even if its label is also a level variable. -/
def startsLevel (vars : Vars p) : Row → Bool
  | ⟨"{",_⟩ :: _ :: ⟨"=",_⟩ :: _ => false
  | ⟨"{",_⟩ :: rest => levelHead vars rest
  | _ => false

def level (vars : Vars p) (site : Span) : Nat → Row → Except Error (Level p × Row)
  | 0,_ | _,[] => throw (failure .grammar site "missing level expression")
  | n+1,t::ts => do
    if t.text == "(" then
      let (u,⟨")",_⟩::rest) ← level vars t.site n ts
        | throw (failure .grammar t.site "expected ')' after level")
      return (u,rest)
    if t.text == "suc" then
      let (u,rest) ← level vars t.site n ts
      return (.succ u,rest)
    if t.text == "max" then
      let (u,rest) ← level vars t.site n ts
      let (v,rest) ← level vars t.site n rest
      return (.max u v,rest)
    if let some u := vars.lookup t.text then return (u,ts)
    if let some i := decimal t.text then
      if i > 1024 then throw (.levelLimit t.site)
      return (Nat.repeat Level.succ i .zero,ts)
    throw (failure .scope t.site s!"unknown level '{t.text}'")

def argument (vars : Vars p) (site : Span) (ts : Row) : Except Error (Level p × Row) := do
  let ⟨"{",_⟩::rest := ts | throw (failure .grammar site "missing explicit level argument")
  let (u,⟨"}",_⟩::tail) ← level vars site rest.length rest
    | throw (failure .grammar site "expected '}' after level")
  return (u,tail)

def gradeOf : String → Option Grade
  | "elim" => some .one
  | "elimW" => some .many
  | "elim0" => some .zero
  | _ => none

inductive Part (p : Nat) where
  | token (t : Token)
  | sort (t : Token) (u : Level p)
  | ref (t : Token) (request : Request p) (suffix : Row) (answer : Option (Grade × Level p))
  | intro (t : Token) (request : Request p) (seed : Level p)

structure Block (p : Nat) where
  decl : Decl
  key : Request p
  rows : List (List (Part p))
  /-- Nonempty for a receiver. The seed is independent of the owner tuple. -/
  seeds : List (Level p) := []
  /-- Source response instances paired with required linear motive levels. -/
  extra : List (Request p × Level p) := []
  /-- Response parameter ordinal paired with its formal universe position. -/
  carriers : List (Nat × Nat) := []
  /-- Open short constructors only when the user actually requested the
  canonical prelude instance. Coincidences alone grant no new names. -/
  openCtors : Bool := false

-- An indexed family can parenthesize either the result sort or the
-- whole arrow. Only the final sort determines the family's level.
def headerSort (header : List (Part p)) : Option (Token × Level p) := do
  let .token ⟨"where",_⟩ :: rest := header.reverse | none
  let .sort t u :: _ := rest.dropWhile fun
      | .token ⟨")",_⟩ => true
      | _ => false
    | none
  return (t,u)

private def headerHeight (header : List (Part p)) : Level p :=
  ((headerSort header).map Prod.snd).getD .zero

def Block.height (b : Block p) : Level p := headerHeight (b.rows.headD [])

def readRow (ds : List Decl) (vars : Vars p) (ts : Row) : Except Error (List (Part p)) := do
  let mut rest := ts
  let mut out := []
  for _ in ts do
    let t::tail := rest | break
    rest := tail
    if t.text == "Type" then
      if levelHead vars tail then
        let (u,more) ← level vars t.site tail.length tail
        rest := more
        out := Part.sort t u :: out
      else out := Part.sort t .zero :: out
      continue
    let some d := ds.find? (fun d => d.kind != .run && d.name.binding.isSome && d.name.text == t.text)
      | do out := Part.token t :: out; continue
    let mut suffix := []
    if let dot::field::more := tail then
      if dot.text == "." && d.kind == .family then
        suffix := [dot,field]
        rest := more
    -- Delay the all-zero tuple for bare names until we know which
    -- occurrences are local binders or references to them.
    let explicit := startsLevel vars rest
    if !explicit && suffix.isEmpty then
      out := Part.ref t ⟨d.id,[]⟩ [] none :: out
      continue
    let mut us := []
    if explicit then
      for _ in d.vars do
        let (u,more) ← argument vars t.site rest
        rest := more
        us := u :: us
    else us := List.replicate d.vars.length .zero
    if d.codata then
      if suffix[1]?.any (fun tok => tok.text == "intro") then
        let mut seed := Level.zero
        if explicit then
          let (u,more) ← argument vars t.site rest
          rest := more
          seed := u
        out := Part.intro t ⟨d.id,us.reverse⟩ seed :: out
      else out := Part.ref t ⟨d.id,us.reverse⟩ suffix none :: out
      continue
    let mut answer := none
    if let some q := suffix[1]?.bind (fun tok => gradeOf tok.text) then
      if startsLevel vars rest then
        let (u,more) ← argument vars t.site rest
        rest := more
        answer := some (q,u)
    out := Part.ref t ⟨d.id,us.reverse⟩ suffix answer :: out
  return out.reverse

abbrev ScopedNames := List (Token × List String)

-- Equation parameters have already become lambdas. An annotation sees
-- the outer scope, and only the body gains the new name.
def scopedNames (locals : List String) (e : Expr) (rest : ScopedNames := []) : ScopedNames :=
  match e with
  | .name t => (t,locals) :: rest
  | .pi _ x _ a b _ => scopedNames locals a (scopedNames (x.toList ++ locals) b rest)
  | .lam x _ a b =>
    let body := scopedNames (x.text :: locals) b rest
    match a with | some ty => scopedNames locals ty body | none => body
  | .app t x => scopedNames locals t (scopedNames locals x rest)
  | .caseHead x _ | .braced _ _ x => scopedNames locals x rest
  | .sort _ | .omitted _ => rest

def scopedDataNames (d : DataDecl) : ScopedNames := Id.run do
  let mut locals := []
  let mut names := []
  for (x,t) in d.params do
    names := names ++ scopedNames locals t
    locals := x.text :: locals
  if let some i := d.index then names := names ++ scopedNames locals i
  return names ++ d.ctors.flatMap fun (_,ty) => scopedNames locals ty

private def compareSite : Span → Span → Ordering :=
  compareLex (compareOn Span.line) (compareLex (compareOn Span.column) (compareOn Span.width))

private def bareRow (row : List (Part p)) : Row :=
  row.flatMap fun part => match part with
    | .token t | .sort t _ => [t]
    | .intro t .. => [t,⟨".",t.site⟩,⟨"intro",t.site⟩]
    | .ref t _ suffix _ => t :: suffix

private def bareFamily (d : Decl) (head : Row) (rest : List Row) : Except Error DataDecl :=
  if let some build := d.template then do
    let .inl family ← build d.name (head :: rest)
      | throw (failure .scope d.name.site "expected a family template")
    return family
  else
  let header := ⟨if d.codata then "codata" else "data",d.name.site⟩ :: d.name :: head
  (UniverseSyntax.family header rest).mapError Error.invalid

-- Level arguments have been consumed. Recover binding structure with the
-- ordinary parser before deciding which bare names request a definition.
private def resolveBare (byId : Array Decl) (d : Decl) (rows : List (List (Part p))) :
    Except Error (List (List (Part p)) × List (Request p)) := do
  let candidate := fun (part : Part p) => match part with
    | .ref _ ⟨i,_⟩ [] none => byId[i]?.any fun x => x.kind == .equation || !x.vars.isEmpty
    | _ => false
  -- A short prelude constructor can request a zero instance missing
  -- from a symbolic plan. Keep all its owners so ambiguity is diagnosed.
  let ctors := byId.toList.flatMap fun family =>
    if family.id < d.id && family.prelude && family.kind == .family
    then (family.rows.drop 1).filterMap fun row => row.head?.map fun c => (c.text,family)
    else []
  let short := rows.flatten.filterMap fun part => do
    let .token t := part | none
    guard (ctors.any fun c => c.1 == t.text)
    return t
  unless !short.isEmpty || rows.any (·.any candidate) do return (rows,[])
  let ts := rows.map bareRow
  let names ← if d.template.isSome then pure [] else match d.kind, ts with
    | .equation, [sig,rhs] => do
      let e ← (ModuleSyntax.equation (d.name::sig) (d.name::rhs)).mapError Error.invalid
      pure (scopedNames [] e.signature ++ scopedNames [] e.body)
    | .family, head::rest => do
      pure (scopedDataNames (← bareFamily d head rest))
    | .run, [row] => do pure (scopedNames [] (← (ModuleSyntax.term row).mapError Error.invalid))
    | _,_ => throw (failure .grammar d.name.site "incomplete declaration")
  let free := names.filterMap fun (t,locals) => if locals.contains t.text then none else some t.site
  -- Case expansion can repeat the scrutinee out of source order. Sort once
  -- so each candidate can look up its exact occurrence by binary search.
  let sites := (free.mergeSort fun a b => (compareSite a b).isLE).toArray
  let global := fun site =>
    d.template.isSome || sites.binSearchContains site (fun a b => (compareSite a b).isLT)
  let deps := ctors.filterMap fun (x,family) =>
    if short.any (fun t => t.text == x && global t.site) then some family.zeroRequest else none
  let rows ← rows.mapM fun row => row.mapM fun part => do
    let .ref t key [] none := part | return part
    unless candidate part do return part
    unless global t.site do
      -- A specialization cannot turn a local into a global or erase
      -- a level application on a binder, even when all levels are zero.
      if key.levels.isEmpty then return .token t
      if names.any (fun (x,_) => x.site == t.site) then
        throw (failure .scope t.site "a local variable shadows this declaration")
      throw (failure .grammar t.site "expected a plain binder name")
    let some owner := byId[key.origin]? | return part
    if key.levels.isEmpty then return .ref t owner.zeroRequest [] none
    return part
  return (rows,deps)

private def rootsAt (ds : List Decl) (d : Decl) (levels : List (Level p)) : List (Request p) :=
  -- Resolved module templates carry every free family occurrence,
  -- including constructors. Standalone short names still need the
  -- earlier monomorphic families to resolve ambiguous constructors.
  if d.template.isSome && !d.prelude then [⟨d.id,levels⟩] else
  ⟨d.id,levels⟩ :: (ds.filterMap fun x =>
    if x.id < d.id && x.kind == .family && x.vars.isEmpty && !x.prelude then some ⟨x.id,[]⟩ else none)

def roots (ds : List Decl) (d : Decl) : List (Request d.vars.length) :=
  rootsAt ds d ((List.finRange d.vars.length).map Level.var)

/-- Reserve the last variable for the arbitrary seed, outside the owner tuple. -/
def codataRoots (ds : List Decl) (d : Decl) : List (Request (d.vars.length + 1)) :=
  rootsAt ds d ((List.finRange d.vars.length).map fun i => Level.var i.castSucc)

-- Read the response header with *formal* variables. Even if both arguments
-- of Pair have the same level here, only one slot is replaced in the source.
private def carrierSlots (ds : List Decl) (d : Decl) : Except Error (List (Nat × Nat)) := do
  if d.kind != .family || d.codata || d.vars.isEmpty then return []
  let vars := List.finRange d.vars.length
  -- A resolved module template stores parameter references after its sort row.
  let rows := if d.template.isSome then d.rows else d.rows.take 1
  let parts ← rows.mapM (readRow (ds.take (d.id+1)) (d.vars.zip (vars.map Level.var)))
  let head :: body := parts.map bareRow | throw (failure .grammar d.name.site "missing header")
  let family ← bareFamily d head body
  let header := parts.flatten
  return family.params.zipIdx.filterMap fun ((_,ty),i) => do
    let site ← match ty with
      | .sort s | .pi _ _ .zero _ (.sort s) false => some s
      | _ => none
    let u ← header.findSome? fun part => do
      let .sort t u := part | none
      if t.site == site then some u else none
    let j ← vars.find? fun j => u.equal (.var j)
    return (i,j.val)

private def application (e : Expr) (args : List Expr := []) : Option (Token × List Expr) :=
  match e with
  | .app f x => application f (x :: args)
  | .name t => some (t,args)
  | _ => none

private def resultApplication (locals : List String) (ty : Expr) :
    Option (Token × List Expr × List String) :=
  match ty with
  | .pi _ x _ _ body _ => resultApplication (x.toList ++ locals) body
  | _ => do
    let (t,args) ← application ty
    if locals.contains t.text then none else some (t,args,locals)

-- Discover dependencies before allocating slots. Elaboration checks the
-- fully resolved receiver, response parameters and admissibility of its fields.
private def layerDemands (ds : List Decl) (b : Block p) :
    Except Error (List (Request p × Level p)) := do
  let head::rest := b.rows.map bareRow | return []
  let family ← bareFamily b.decl head rest
  let parts := b.rows.flatten
  let mut demands := []
  for (_,ty) in family.ctors do
    let some (t,args,locals) := resultApplication (family.params.map (·.1.text)) ty | continue
    let some target := parts.findSome? fun part => do
        let .ref x r [] none := part | none
        if x.site == t.site then some r else none
      | continue
    let some d := ds[target.origin]? | continue
    if d.codata || d.kind != .family || locals.contains b.decl.name.text then continue
    let some i := args.findIdx? fun x => (application x).any (·.1.text == b.decl.name.text)
      | continue
    let some j := (← carrierSlots ds d).lookup i | continue
    let header ← readRow (ds.take (d.id+1)) (d.vars.zip target.levels) (d.rows.headD [])
    let height := headerHeight header
    for seed in b.seeds do
      let source := { target with levels := target.levels.set j seed }
      demands := (source,height) :: demands
  return demands.eraseDups

/-- Dependencies point strictly backwards, except references to a family
in its own constructors or observations. Process each declaration once. -/
def expand (ds : List Decl) (seeds : List (Request p))
    (fresh : Option (Nat × Level p) := none) : Except Error (List (Block p)) := do
  let byId := ds.toArray
  let mut pending := seeds
  let mut intros := []
  let mut blocks : List (Block p) := []
  for d in ds.reverse do
    let needed := (pending.filter fun x => x.origin == d.id).eraseDups
    if needed.isEmpty then continue
    let isResponse := blocks.any fun b => b.extra.any fun (r,_) => r.origin == d.id
    let carriers ← if isResponse then carrierSlots ds d else pure []
    let visible := ds.take (if d.kind == .family then d.id+1 else d.id)
    for key in needed do
      let rows ← d.rows.mapM (readRow visible (d.vars.zip key.levels))
      let (rows,deps) ← resolveBare byId d rows
      pending := deps ++ pending
      for part in rows.flatten do
        if let .intro t r v := part then
          if r.origin >= d.id then throw (failure .scope t.site "expected an earlier receiver")
          pending := r :: pending
          intros := (r,v) :: intros
        if let .ref t r _ _ := part then
          if r.origin > d.id || (r.origin == d.id && (d.kind != .family || !(r.levels.zip key.levels).all (fun z => z.1.equal z.2))) then
            throw (failure .scope t.site "expected an earlier declaration or this family at its declared levels")
          if r.origin < d.id then pending := r :: pending
      let openCtors := key.levels.isEmpty || (d.prelude && key.levels.all (·.equal .zero))
      let mut b : Block p := { decl := d, key, rows, carriers, openCtors }
      if d.codata then
        let mut vs := intros.filterMap fun (r,v) => if r == key then some v else none
        if let some (i,v) := fresh then
          if d.id == i then vs := v :: vs
        b := { b with seeds := if vs.isEmpty then [.zero] else vs.eraseDups }
        let extra ← layerDemands ds b
        pending := extra.map Prod.fst ++ pending
        b := { b with extra }
      blocks := b :: blocks
  return blocks

end Linea.Surface.Universes
