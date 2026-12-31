import Linea.Library

/-! Static modules over one admitted prelude. See `link` for the two checks.
All generated binders and definition names contain '@', outside the lexer. -/
namespace Linea.Modules
open Surface
local instance : BEq String := ⟨fun a b => decide (a = b)⟩

structure Input where
  path : String
  bytes : ByteArray

private structure Import where
  target : Token
  args : List Token
  alias : Token

private structure File where
  input : Input
  name : Token
  interface : Bool
  params : List (Token × Token)
  ascribed : Option Token
  imports : List Import
  fields : List (Token × Expr)
  defs : List Equation
  runs : List Expr

private def validName (t : Token) : Except Error Unit := do
  unless surfaceName t.text && t.binding.isSome && !["import","as"].contains t.text do
    throw (failure .grammar t.site "expected a name")

private def problem (t : Token) (msg : String) := failure .scope t.site msg

private def parseImport (row : List Token) : Except Error Import := do
  let kw :: target :: rest := row
    | throw (failure .grammar ((row.head?.map Token.site).getD default) "expected import target")
  validName target
  let (args,tail) := rest.span (·.text != "as")
  for a in args do validName a
  match tail with
  | [] => return ⟨target,args,target⟩
  | [_,a] => validName a; return ⟨target,args,a⟩
  | _ => throw (failure .grammar kw.site "expected import NAME [ARG ...] [as NAME]")

private def parseFile (input : Input) : Except Error File := do
  let (head,items) ← (ModuleSyntax.rows input.bytes).mapError Error.invalid
  let kw :: name :: tail := head | throw (failure .grammar ⟨1,1,1⟩ "expected module or signature")
  validName name
  let interface := kw.text == "signature"
  unless interface || kw.text == "module" do throw (failure .grammar kw.site "expected module or signature")
  let mut rest := tail
  let mut params := []
  unless interface do
    for _ in tail do
      let ⟨"(",_⟩ :: x :: ⟨":",_⟩ :: ty :: ⟨")",_⟩ :: more := rest | break
      validName x
      validName ty
      params := (x,ty) :: params
      rest := more
  let ascribed ← match rest with
    | [⟨"where",_⟩] => pure none
    | [⟨":",_⟩,ty,⟨"where",_⟩] => do
      if interface then throw (failure .grammar ty.site "cannot seal a signature")
      validName ty
      pure (some ty)
    | _ => throw (failure .grammar name.site "expected a header ending in 'where'")
  let (imports,body) := items.span fun row => row.head?.any fun x => x.text == "import"
  if interface && !imports.isEmpty then throw (problem name "a signature uses only the prelude")
  let imports ← imports.mapM parseImport
  let mut todo := body
  let mut fields := []
  let mut defs := []
  let mut runs := []
  for _ in body do
    let row :: rows := todo | break
    let x :: more := row | throw (problem name "empty item")
    if x.text == "#run" then
      if interface || !params.isEmpty || ascribed.isSome || name.text != "Main" then
        throw (problem x "only an unsealed, closed Main may run expressions")
      runs := (← (ModuleSyntax.term more).mapError Error.invalid) :: runs
      todo := rows
      continue
    if !runs.isEmpty then throw (problem x "expected #run after run commands")
    let ⟨":",_⟩ :: ty := more | throw (failure .grammar x.site "expected a field or definition signature")
    if interface then validName x
    if interface && !(rows.head?.any fun next => next.head?.any fun y => y.text == x.text &&
        !(next[1]?.any (·.text == ":"))) then
      fields := (x,← (ModuleSyntax.term ty).mapError Error.invalid) :: fields
      todo := rows
    else
      let eqn :: tail := rows | throw (failure .grammar x.site s!"missing equation for '{x.text}'")
      defs := (← (ModuleSyntax.equation row eqn).mapError Error.invalid) :: defs
      todo := tail
  return ⟨input,name,interface,params.reverse,ascribed,imports,fields.reverse,defs.reverse,runs.reverse⟩

private abbrev Names := List (String × Expr)

-- Point the generated application spine at the use, even if the import
-- or the original definition came from a different line.
private def atUse (site : Span) : Expr → Expr
  | .name t => .name {t with site}
  | .app f a => .app (atUse site f) (atUse site a)
  | e => e

-- Substitutions insert only generated names. Respect all local shadowing.
private def resolve (scope : Names) (e : Expr) : Expr :=
  match e with
  | .name t =>
    match scope.lookup t.text with
    | some value => atUse t.site value
    | none => e
  | .pi s x q a b h =>
    .pi s x q (resolve scope a) (resolve (scope.filter fun p => some p.1 != x) b) h
  | .lam x q a b =>
    let domain := match a with | some v => some (resolve scope v) | none => none
    .lam x q domain (resolve (scope.filter fun p => p.1 != x.text) b)
  | .caseHead scrut labels => .caseHead (resolve scope scrut) labels
  | .braced s x a => .braced s x (resolve scope a)
  | .app f a => .app (resolve scope f) (resolve scope a)
  | _ => e

private def ref (name : String) (site : Span) := Expr.name ⟨name,site⟩
private def call (name : String) (site : Span) (args : List Expr) :=
  args.foldl Expr.app (ref name site)

private structure Binder where
  name : Token
  type : Expr
  grade : Core.Grade

private abbrev Telescope := List Binder

private def vars (ps : Telescope) := ps.map fun b => Expr.name b.name

private def close (ps : Telescope) (e : Equation) : Equation :=
  let ty := ps.foldr (fun p t => Expr.pi e.signature.site p.name.binding p.grade p.type t false) e.signature
  let body := ps.foldr (fun p t => Expr.lam p.name (some p.grade) none t) e.body
  ⟨⟨e.name,ty,body⟩,ps.length + e.binderCount⟩

private def isFamily : Expr → Bool
  | .sort _ => true
  | .pi _ _ _ _ t _ => isFamily t
  | _ => false

-- Each occurrence of the same origin contributes just one telescope.
private structure Instance where
  origin : String
  spec : File
  actual : List Expr

private def abstractFields (inst : Instance) (site : Span) : Telescope := Id.run do
  let mut scope := []
  let mut ps := []
  for (x,ty) in inst.spec.fields do
    let name := "@@" ++ inst.origin ++ "." ++ x.text
    let grade := if isFamily ty then Core.Grade.zero else .many
    ps := Binder.mk ⟨name,site⟩ (resolve scope ty) grade :: ps
    scope := (x.text,ref name site) :: scope
  return ps.reverse

private def fieldNames (inst : Instance) (site : Span) : Names :=
  let args := vars (abstractFields inst site)
  let abstractNames := (inst.spec.fields.map (·.1.text)).zip args
  let derived := inst.spec.defs.map fun e =>
    (e.name.text,call ("@" ++ inst.spec.name.text ++ "." ++ e.name.text) site args)
  abstractNames ++ derived

private structure Template where
  file : File
  deps : List Instance
  result : Option File

private structure Context where
  specs : List (String × File) := []
  templates : List (String × Template) := []

private def signatureOf (ctx : Context) (ty : Token) : Except Error File := do
  let some spec := ctx.specs.lookup ty.text | throw (problem ty s!"unknown signature '{ty.text}'")
  return spec

private def qualify (alias : Token) (xs : Names) : Names :=
  xs.map fun (k,v) => (alias.text ++ "." ++ k,v)

private def ensureFresh (s : Source) (names : List String) (x : Token) : Except Error Unit := do
  if names.contains x.text || s.families.contains x.text || (s.env.names.lookup x.text).isSome ||
      s.env.ambiguous.contains x.text || (s.definitions.lookup x.text).isSome then
    throw (problem x s!"duplicate or reserved name '{x.text}'")

private def addOrigins (deps more : List Instance) : List Instance := Id.run do
  let mut out := deps
  for i in more do
    unless out.any (·.origin == i.origin) do out := out ++ [i]
  return out

private structure Scope where
  deps : List Instance := []
  names : Names := []
  aliases : List String := []
  supplies : List (String × Instance) := []
  trace : List String := []

private def connect (s : Source) (ctx : Context) (file : File) : Except Error Scope := do
  let mut scope : Scope := {}
  for imp in file.imports do
    ensureFresh s scope.aliases imp.alias
    let some m := ctx.templates.lookup imp.target.text
      | throw (problem imp.target s!"unknown module '{imp.target.text}'")
    unless imp.args.length == m.file.params.length do
      throw (problem imp.target s!"expected {m.file.params.length} module arguments")
    let mut supplied := []
    for (arg,(_,ty)) in imp.args.zip m.file.params do
      let some inst := scope.supplies.lookup arg.text
        | throw (problem arg s!"expected an earlier sealed import '{arg.text}'")
      unless inst.spec.name.text == ty.text do
        throw (problem arg s!"expected signature '{ty.text}', got '{inst.spec.name.text}'")
      supplied := inst :: supplied
    let sources := m.deps ++ supplied.reverse
    let key := "@" ++ m.file.name.text ++ "."
    let path := file.name.text ++ "." ++ imp.alias.text
    let inputs := String.join (supplied.reverse.map fun inst => " " ++ inst.origin)
    let mut report := path ++ " -> " ++ m.file.name.text ++ inputs
    let visible ← match m.result with
      | some spec => do
        -- Importing a closed provider twice shares it. A new named
        -- application of a parameterized provider makes a fresh seal.
        let origin := if imp.args.isEmpty then m.file.name.text
                      else path
        let witnesses := sources.flatMap (·.actual)
        let actual := spec.fields.map fun (x,_) => call (key ++ x.text) imp.alias.site witnesses
        let inst : Instance := ⟨origin,spec,actual⟩
        report := report ++ " sealed as " ++ origin
        scope := {scope with
          deps := addOrigins scope.deps [inst]
          supplies := (imp.alias.text,inst) :: scope.supplies}
        pure (fieldNames inst imp.alias.site)
      | none => do
        scope := {scope with deps := addOrigins scope.deps m.deps}
        let args := sources.flatMap fun i => vars (abstractFields i imp.alias.site)
        pure (m.file.defs.filterMap fun e => do
          let x ← e.name.binding
          return (x,call (key ++ x) imp.alias.site args))
    scope := {scope with
      aliases := imp.alias.text :: scope.aliases
      names := qualify imp.alias visible ++ scope.names
      trace := report :: scope.trace}
  return scope


-- Lift each definition over its dependencies. Earlier members remain
-- available through applications to exactly those parameters.
private def definitions (s : Source) (file : File) (ps : Telescope) (scope : Names)
    (reserved : List String) : Except Error (List Equation × Names) := do
  let mut seen := reserved
  let mut equations := []
  let mut names := scope
  for e in file.defs do
    let key := "@" ++ file.name.text ++ "." ++ e.name.text
    -- A type definition such as Key n = S.Key n computes a type as
    -- its result. Its body is live when checked in isolation. Allow
    -- access to the family there, while clients still pass it erased
    -- inside types and as a witness to the signature.
    let params := if isFamily e.signature then ps.map (fun p => {p with grade := .many}) else ps
    equations := close params { e with
      name := if e.name.binding.isSome then {e.name with text := key} else e.name
      signature := resolve names e.signature
      body := resolve names e.body } :: equations
    if let some name := e.name.binding then
      ensureFresh s seen e.name
      seen := name :: seen
      names := (name,call key e.name.site (vars ps)) :: names
  return (equations.reverse,names)

private def bitEquation (site : Span) (value : Expr) : Equation :=
  ⟨⟨⟨"_",site⟩,ref "Bit" site,value⟩,0⟩

-- A function over the signature checks formation even with no provider.
-- Applying that same function checks every witness at its dependent type.
private def checkKey (spec : File) := "@" ++ spec.name.text ++ ".@accept"

private def checkSpec (s : Source) (file : File) : Except Error Source := do
  let mut seen := []
  for (x,ty) in file.fields do
    ensureFresh s seen x
    if file.defs.any (·.name.site.line < x.site.line) then
      throw (problem x "put abstract fields before shared definitions")
    if ty.visibility.any Option.isSome then
      throw (problem x "abstract fields require explicit parameters")
    seen := x.text :: seen
  let inst : Instance := ⟨file.name.text,file,[]⟩
  let ps := abstractFields inst file.name.site
  let names := (file.fields.map (·.1.text)).zip (vars ps)
  let (defs,_) ← definitions s file ps names seen
  let e := bitEquation file.name.site (ref "On" file.name.site)
  s.checkBlock (close ps {e with name := ⟨checkKey file,file.name.site⟩} :: defs) []

-- A run can observe public data. Reject an opaque result even if its
-- witness will turn out to be Bit. Inspect the abstract result type.
private def observable {d n : Nat} (env : Environment d) (count : Nat)
    (ty : Core.Term (d+n)) : Bool :=
  match count,ty with
  | k+1,.pi _ _ body => observable (n := n+1) env k body
  | 0,.var i => Core.Slot.split (n := n) (fun _ => false)
      (fun j => ["Bit","Nat"].contains (globalName env.library env.names j)) i
  | _,_ => false

private def checkModule (s : Source) (ctx : Context) (file : File) :
    Except Error (Source × Template × List Expr × List String) := do
  let scope ← connect s ctx file
  let mut names := scope.names
  let mut aliases := scope.aliases
  let mut ps := scope.deps.flatMap fun i => abstractFields i file.name.site
  for (x,ty) in file.params do
    ensureFresh s aliases x
    aliases := x.text :: aliases
    let inst : Instance := ⟨file.name.text ++ ".@" ++ x.text,← signatureOf ctx ty,[]⟩
    ps := ps ++ abstractFields inst x.site
    names := qualify x (fieldNames inst x.site) ++ names
  let (defs,locals) ← definitions s file ps names []
  let result ← file.ascribed.mapM (signatureOf ctx)
  let mut checks := defs
  if let some spec := result then
    for e in spec.defs do
      if (locals.lookup e.name.text).isSome then
        throw (problem file.name s!"cannot override shared definition '{e.name.text}'")
    let args ← spec.fields.mapM fun (x,_) => do
      let some value := locals.lookup x.text
        | throw (problem file.name s!"missing field '{x.text}' for '{spec.name.text}'")
      pure value
    checks := checks ++ [close ps (bitEquation file.name.site (call (checkKey spec) file.name.site args))]
  -- Abstract equations must pass before concrete witnesses can reduce.
  let openRuns := file.runs.map fun e =>
    ps.foldr (fun p t => Expr.lam p.name (some p.grade) (some p.type) t) (resolve locals e)
  let s ← s.checkBlock checks openRuns
  let mut requests := []
  let mut bindings := []
  for ((e,c),i) in (file.runs.zip s.runs).zipIdx do
    let ty ← normal (n := 0) e.site s.env c.type
    unless observable (n := 0) s.env ps.length ty do
      throw (failure .typing e.site "module #run expects a public Bit or Nat")
    let name := "@run" ++ toString i
    bindings := (name,c) :: bindings
    requests := call name e.site (scope.deps.flatMap (·.actual)) :: requests
  let trace := scope.trace.reverse ++ ps.zipIdx.map fun (p,i) =>
    s!"{file.name.text} parameter {i} = {p.name.text}"
  return ({s with definitions := s.definitions ++ bindings, runs := []},
    ⟨file,scope.deps,result⟩,requests.reverse,trace)

structure Issue where
  input : Input
  error : Error

private def atFile (i : Input) (action : Except Error α) : Except Issue α :=
  action.mapError fun e => ⟨i,e⟩

/-- Check all supplied files, regardless of order. Only the closed Main
can request evaluation. An unfinished pass has a missing edge or cycle. -/
def link (inputs : List Input) : Except Issue (Source × List String) := do
  let mut todo := []
  let mut seen := []
  for input in inputs do
    let f ← atFile input (parseFile input)
    if seen.contains f.name.text then
      throw ⟨input,problem f.name s!"duplicate unit '{f.name.text}'"⟩
    seen := f.name.text :: seen
    todo := f :: todo
  let mut s ← atFile ⟨"Prelude.linea",Linea.Library.source.toUTF8⟩ Linea.Library.preludeFile
  let mut ctx : Context := {}
  let mut entry := none
  let mut trace := []
  let modules := todo.filter (!·.interface)
  for f in todo do
    if f.interface then
      s ← atFile f.input (checkSpec s f)
      ctx := {ctx with specs := (f.name.text,f) :: ctx.specs}
    for imp in f.imports do
      unless modules.any (·.name.text == imp.target.text) do
        throw ⟨f.input,problem imp.target s!"unknown module '{imp.target.text}'"⟩
  todo := modules
  for _ in todo do
    let mut pending := []
    for f in todo do
      if f.imports.any (fun imp => (ctx.templates.lookup imp.target.text).isNone) then
        pending := f :: pending
      else
        let (next,m,requests,steps) ← atFile f.input (checkModule s ctx f)
        if !requests.isEmpty then entry := some (f.input,requests)
        trace := trace ++ steps
        s := next
        ctx := {ctx with templates := (f.name.text,m) :: ctx.templates}
    if pending.length == todo.length then break
    todo := pending.reverse
  if let f :: _ := todo then
    throw ⟨f.input,problem f.name "cyclic module imports"⟩
  let some (input,runs) := entry | return (s,trace)
  return (← atFile input (s.checkBlock [] runs),trace)

end Linea.Modules
