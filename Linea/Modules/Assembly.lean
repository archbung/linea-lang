import Linea.Modules.Link
import Linea.Modules.Levels
import Linea.Surface.Effects

/-! Static modules over one jointly admitted declaration table. See `assemble` for the two checks.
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
  offset : Nat
  name : Token
  interface : Bool
  params : List (Token × Token)
  ascribed : Option Token
  imports : List Import
  decls : List DataDecl
  fields : List (Token × Expr)
  defs : List Equation
  runs : List Expr
  levels : Levels.Notes
  effects : List Effects.Signature
  items : List Universes.Row

private def validName (t : Token) : Except Error Unit := do
  unless surfaceName t.text && t.binding.isSome && !["import","as"].contains t.text do
    throw (failure .grammar t.site "expected a name")

private def problem (t : Token) (msg : String) := failure .scope t.site msg

private def unitName (first : Token) (tokens : List Token) : Except Error (Token × List Token) := do
  validName first
  let mut rest := tokens
  let mut name := first
  for _ in tokens do
    let ⟨".",_⟩ :: part :: more := rest | break
    validName part
    name := {name with text := name.text ++ "." ++ part.text}
    rest := more
  return (name,rest)

private def parseImport (row : List Token) : Except Error Import := do
  let kw :: target :: rest := row
    | throw (failure .grammar ((row.head?.map Token.site).getD default) "expected import target")
  let (target,rest) ← unitName target rest
  let (args,tail) := rest.span (·.text != "as")
  for a in args do validName a
  match tail with
  | [] =>
    let parts := (target.text.toUTF8.data.toList.map fun b => Char.ofNat b.toNat).splitOn '.'
    let short := String.ofList (parts.getLast?.getD [])
    return ⟨target,args,{target with text := short}⟩
  | [_,a] => validName a; return ⟨target,args,a⟩
  | _ => throw (failure .grammar kw.site "expected import NAME [ARG ...] [as NAME]")

private def parseHeader (input : Input) (offset : Nat) : Except Error File := do
  let shift := fun (s : Span) => {s with line := s.line + offset}
  let move := fun (t : Token) => {t with site := shift t.site}
  let (header,rows) ← (ModuleSyntax.rows input.bytes).mapError fun d =>
    Error.invalid {d with site := shift d.site}
  let head := header.map move
  let items := rows.map (List.map move)
  let kw :: name :: tail := head | throw (failure .grammar ⟨offset+1,1,1⟩ "expected module or signature")
  let (name,tail) ← unitName name tail
  let interface := kw.text == "signature"
  unless interface || kw.text == "module" do throw (failure .grammar kw.site "expected module or signature")
  let mut rest := tail
  let mut params := []
  unless interface do
    for _ in tail do
      let ⟨"(",_⟩ :: x :: ⟨":",_⟩ :: first :: names := rest | break
      let (ty,after) ← unitName first names
      let ⟨")",_⟩ :: more := after | throw (problem ty "expected ')'")
      validName x
      validName ty
      params := (x,ty) :: params
      rest := more
  let ascribed ← match rest with
    | [⟨"where",_⟩] => pure none
    | ⟨":",_⟩ :: first :: names => do
      let (ty,after) ← unitName first names
      unless after.map Token.text == ["where"] do throw (problem ty "expected 'where'")
      if interface then throw (failure .grammar ty.site "cannot seal a signature")
      validName ty
      pure (some ty)
    | _ => throw (failure .grammar name.site "expected a header ending in 'where'")
  let (imports,body) := items.span fun row => row.head?.any fun x => x.text == "import"
  let imports ← imports.mapM parseImport
  let (effects,items) ← Effects.moduleFamilies body
  return ⟨input,offset,name,interface,params.reverse,ascribed,imports,[],[],[],[],{},effects,items⟩

private def parseBody (files : List File) (f : File) : Except Error File := do
  let name := f.name
  let interface := f.interface
  let params := f.params
  let ascribed := f.ascribed
  let mut ops := f.effects
  let mut aliases := []
  for imp in f.imports do
    let some owner := files.find? (·.name.text == imp.target.text) | continue
    if owner.interface || owner.ascribed.isSome || !owner.params.isEmpty then continue
    if owner.name.text == "Std.Rows" then aliases := imp.alias.text :: aliases
    for sig in owner.effects do
      let label := {sig.name with text := imp.alias.text ++ "." ++ sig.name.text}
      ops := {sig with name := label} :: ops
  let body ← Effects.moduleEquations f.items ops aliases
  let (body,levels) ← Levels.rows body
  let (blocks,body) := body.span fun row => row.head?.any fun x => x.text == "data" || x.text == "codata"
  if !blocks.isEmpty && (interface || !params.isEmpty) then
    throw (problem name "data declarations require a parameterless module")
  let decls ← blocks.mapM fun row => (ModuleSyntax.dataBlock row).mapError Error.invalid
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
      if (levels.binders.lookup x.site).isSome then
        throw (problem x "signature fields require concrete levels")
      fields := (x,← (ModuleSyntax.term ty).mapError Error.invalid) :: fields
      todo := rows
    else
      let eqn :: tail := rows | throw (failure .grammar x.site s!"missing equation for '{x.text}'")
      defs := (← (ModuleSyntax.equation row eqn).mapError Error.invalid) :: defs
      todo := tail
  let names := decls.flatMap Universes.scopedDataNames ++
    fields.flatMap (fun (_,ty) => Universes.scopedNames [] ty) ++
    defs.flatMap (fun e => Universes.scopedNames [] e.signature ++ Universes.scopedNames [] e.body) ++
    runs.flatMap (fun e => Universes.scopedNames [] e)
  levels.check names
  return {f with decls,fields := fields.reverse,defs := defs.reverse,runs := runs.reverse,levels}

private abbrev Names := List (String × Expr)

-- Point only the head at the use. Level arguments on that head must
-- never migrate onto generated witness arguments.
private def atUse (site : Span) : Expr → Expr
  | .name t => .name {t with site}
  | .app f a => .app (atUse site f) a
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

-- Use generated names even for constructors. Otherwise the shared
-- admission table would make a sealed constructor visible by short name.
-- The owner may itself contain dots. A source component can never
-- consume the marker before the family or the exported name.
private def memberKey (owner : String) := "@term." ++ owner ++ ".@"
private def familyKey (owner name : String) := "@data." ++ owner ++ ".@" ++ name
private def ctorKey (owner family name : String) := "@ctor." ++ owner ++ ".@" ++ family ++ ".@" ++ name

private def members (owner : String) (d : DataDecl) : Names := Id.run do
  let family := d.name.text
  let key := familyKey owner family
  let mut out := [(family,ref key d.name.site)]
  if d.codata then
    for m in ["roll","intro"] ++ d.ctors.map (·.1.text) do
      out := (family ++ "." ++ m,ref (key ++ "." ++ m) d.name.site) :: out
    return out
  for suffix in [".elim",".elimW",".elim0"] do
    out := (family ++ suffix,ref (key ++ suffix) d.name.site) :: out
  for (x,_) in d.ctors do
    let value := ref (ctorKey owner family x.text) x.site
    out := (x.text,value) :: (family ++ "." ++ x.text,value) :: out
  return out

private def dataNames (file : File) : Names :=
  file.decls.flatMap (members file.name.text)

-- Renaming must respect erased parameters, just as ordinary expression
-- resolution respects lambdas and dependent products.
private def renameData (owner : String) (scope : Names) (d : DataDecl) : DataDecl := Id.run do
  let family := familyKey owner d.name.text
  let mut ctx := scope
  let mut params := []
  for (x,ty) in d.params do
    params := (x,resolve ctx ty) :: params
    ctx := ctx.filter (·.1 != x.text)
  let index := d.index.map (resolve ctx)
  let body := (d.name.text,ref family d.name.site) :: ctx
  let ctors := d.ctors.map fun (x,ty) =>
    (if d.codata then x else {x with text := ctorKey owner d.name.text x.text},resolve body ty)
  return {d with name := {d.name with text := family}, params := params.reverse, index, ctors}


private structure Binder where
  key : Link.Key
  site : Span
  type : Expr
  grade : Core.Grade

private def Binder.name (p : Binder) : Token := ⟨Link.binder p.key,p.site⟩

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
  origin : Link.Origin
  spec : File
  actual : List Expr

private def abstractFields (inst : Instance) (site : Span) : Telescope := Id.run do
  let mut scope := []
  let mut ps := []
  for (x,ty) in inst.spec.fields do
    let key := (inst.origin,x.text)
    let grade := if isFamily ty then Core.Grade.zero else .many
    ps := Binder.mk key site (resolve scope ty) grade :: ps
    scope := (x.text,ref (Link.binder key) site) :: scope
  return ps.reverse

private def fieldNames (inst : Instance) (site : Span) : Names :=
  let args := vars (abstractFields inst site)
  let abstractNames := (inst.spec.fields.map (·.1.text)).zip args
  let derived := inst.spec.defs.map fun e =>
    (e.name.text,call (memberKey inst.spec.name.text ++ e.name.text) site args)
  abstractNames ++ derived

private structure Template where
  file : File
  deps : List Instance
  result : Option File

private structure Context where
  specs : List File := []
  templates : List Template := []

private def signatureOf (ctx : Context) (ty : Token) : Except Error File := do
  let some spec := Link.selectNamed (·.name.text) ctx.specs ty.text | throw (problem ty s!"unknown signature '{ty.text}'")
  return spec

private def qualify (alias : Token) (xs : Names) : Names :=
  xs.map fun (k,v) => (alias.text ++ "." ++ k,v)

private def ensureFresh (s : Source) (names : List String) (x : Token) : Except Error Unit := do
  if names.contains x.text || s.families.contains x.text || (s.env.names.lookup x.text).isSome ||
      s.env.ambiguous.contains x.text || (s.definitions.lookup x.text).isSome then
    throw (problem x s!"duplicate or reserved name '{x.text}'")

private def addOrigins := Link.merge Instance.origin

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
    let some m := Link.selectNamed (·.file.name.text) ctx.templates imp.target.text
      | throw (problem imp.target s!"unknown module '{imp.target.text}'")
    let supplied ← Link.supply (·.spec.name.text) scope.supplies imp.target imp.args m.file.params
    let sources := m.deps ++ supplied.val
    let key := memberKey m.file.name.text
    let path := file.name.text ++ "." ++ imp.alias.text
    let inputs := String.join (supplied.val.map fun inst => " " ++ inst.origin.render)
    let mut report := path ++ " -> " ++ m.file.name.text ++ inputs
    let visible ← match m.result with
      | some spec => do
        -- Importing a closed provider twice shares it. A new named
        -- application of a parameterized provider makes a fresh seal.
        let origin := Link.origin file.name.text m.file.name.text imp.alias.text imp.args
        let witnesses := sources.flatMap (·.actual)
        let actual := spec.fields.map fun (x,_) =>
          ((dataNames m.file).lookup x.text).getD (call (key ++ x.text) imp.alias.site witnesses)
        let inst : Instance := ⟨origin,spec,actual⟩
        report := report ++ " sealed as " ++ origin.render
        scope := {scope with
          deps := addOrigins scope.deps [inst]
          supplies := (imp.alias.text,inst) :: scope.supplies}
        pure (fieldNames inst imp.alias.site)
      | none => do
        scope := {scope with deps := addOrigins scope.deps m.deps}
        let args := sources.flatMap fun i => vars (abstractFields i imp.alias.site)
        pure (dataNames m.file ++ m.file.defs.filterMap fun e => do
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
    let key := memberKey file.name.text ++ e.name.text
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

-- A closed linear identity needs no imported data or free variables.
private def acceptance (site : Span) (value : Option Expr := none) : Equation :=
  let a := ref "@A" site
  let ty := Expr.pi site (some "@A") .zero (.sort site) (.pi site none .one a a false) false
  let id := Expr.lam ⟨"@A",site⟩ (some .zero) none
    (.lam ⟨"@x",site⟩ (some .one) none (ref "@x" site))
  ⟨⟨⟨"_",site⟩,ty,value.getD id⟩,if value.isSome then 0 else 2⟩

-- A function over the signature checks formation even with no provider.
-- Applying that same function checks every witness at its dependent type.
private def checkKey (spec : File) := memberKey spec.name.text ++ "@accept"

private def specEquations (s : Source) (file : File) : Except Error (List Equation) := do
  let mut seen := []
  for imp in file.imports do ensureFresh s [] imp.alias
  for (x,ty) in file.fields do
    ensureFresh s seen x
    if file.defs.any (·.name.site.line < x.site.line) then
      throw (problem x "put abstract fields before shared definitions")
    if ty.visibility.any Option.isSome then
      throw (problem x "abstract fields require explicit parameters")
    seen := x.text :: seen
  let inst : Instance := ⟨.provider file.name.text,file,[]⟩
  let ps := abstractFields inst file.name.site
  let names := (file.fields.map (·.1.text)).zip (vars ps)
  let (defs,_) ← definitions s file ps names seen
  let e := acceptance file.name.site
  return close ps {e with name := ⟨checkKey file,file.name.site⟩} :: defs

-- A run can observe public data. Reject an opaque result even if its
-- witness will turn out to be Bit. Inspect the abstract result type.
-- Check the selected public declarations before granting a result printer.
-- Neither equal shape elsewhere nor a sealed implementation is sufficient.
private def printable (files : List File) : List String := Id.run do
  let mut names := ["Bit","Nat"]
  for (owner,name) in [("Prelude.Foundation","Bit"),("Prelude.Nat","Nat")] do
    let some f := files.find? (·.name.text == owner) | continue
    if f.ascribed.isSome then continue
    let some d := f.decls.find? (·.name.text == name) | continue
    if d.codata || !d.params.isEmpty || d.index.isSome || (f.levels.binders.lookup d.name.site).isSome then
      continue
    if f.levels.uses.any (fun (site,args) =>
        site.line == d.sortSite.line && site.column == d.sortSite.column &&
        args.map Token.text != ["0"]) then continue
    let ok := match name,d.ctors with
      | "Bit",[(⟨"Off",_⟩,.name x),(⟨"On",_⟩,.name y)] => x.text == name && y.text == name
      | "Nat",[(⟨"Zero",_⟩,.name x),(⟨"Succ",_⟩,.pi _ none .one (.name y) (.name z) false)] =>
        x.text == name && y.text == name && z.text == name
      | _,_ => false
    if ok then names := familyKey owner name :: names
  return names

private def observable (allowed : List String) {d n : Nat} (env : Environment d) (count : Nat)
    (ty : Core.Term (d+n)) : Bool :=
  match count,ty with
  | k+1,.pi _ _ body => observable allowed (n := n+1) env k body
  | 0,.var i => Core.Slot.split (n := n) (fun _ => false)
      (fun j => allowed.contains (globalName env.library env.names j)) i
  | _,_ => false

private structure ModulePlan where
  equations : List Equation
  template : Template
  abstracts : List Expr
  witnesses : List Expr
  depth : Nat
  trace : List String

private def planModule (s : Source) (ctx : Context) (file : File)
    (stepOwner : Option String := none) : Except Error ModulePlan := do
  let scope ← connect s ctx file
  let mut names := dataNames file ++ scope.names
  let mut aliases := scope.aliases
  let mut ps := scope.deps.flatMap fun i => abstractFields i file.name.site
  for (x,ty) in file.params do
    ensureFresh s aliases x
    aliases := x.text :: aliases
    let inst : Instance := ⟨.parameter file.name.text x.text,← signatureOf ctx ty,[]⟩
    ps := ps ++ abstractFields inst x.site
    names := qualify x (fieldNames inst x.site) ++ names
  unless decide (Link.Layout (ps.map Binder.key)) do
    throw (problem file.name "ambiguous generated module parameter")
  for d in file.decls do
    for tok in d.name :: (if d.codata then [] else d.ctors.map Prod.fst) do
      ensureFresh s [] tok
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
    checks := checks ++ [close ps (acceptance file.name.site (some (call (checkKey spec) file.name.site args)))]
  -- Abstract equations must pass before concrete witnesses can reduce.
  let mut requests := file.runs
  if let some owner := stepOwner then
    if file.name.text == "Main" then
      -- Check the transition before the witnesses can identify two
      -- distinct abstract states with the same representation.
      let some start := file.defs.find? (·.name.text == "start")
        | throw (problem file.name "missing start : S")
      let some advance := file.defs.find? (·.name.text == "advance")
        | throw (problem file.name "missing advance : %1 S -> Step S")
      for e in [start,advance] do
        if (file.levels.binders.lookup e.name.site).isSome then
          throw (problem e.name "expected a monomorphic entry")
      let state := resolve locals start.signature
      let site := file.name.site
      let result := Expr.app (ref (familyKey owner "Step") site) state
      let ty := Expr.pi site none .one state result false
      let check : Equation := ⟨⟨⟨"_",site⟩,ty,resolve locals (.name advance.name)⟩,0⟩
      checks := checks ++ [close ps check]
      requests := [.name start.name,.name advance.name]
  let openRuns := requests.map fun e =>
    ps.foldr (fun p t => Expr.lam p.name (some p.grade) (some p.type) t) (resolve locals e)
  let trace := scope.trace.reverse ++ ps.zipIdx.map fun (p,i) =>
    s!"{file.name.text} parameter {i} = {p.name.text}"
  return ⟨checks,⟨file,scope.deps,result⟩,openRuns,scope.deps.flatMap (·.actual),ps.length,trace⟩

structure Issue where
  input : Input
  error : Error

-- Put abstract data names in scope only through unsealed imports.
-- Constructors and generated eliminators obey exactly the family boundary.
private def importedData (done : List File) (file : File) : Except Error Names := do
  let mut names := []
  let mut aliases := []
  for imp in file.imports do
    if aliases.contains imp.alias.text then throw (problem imp.alias "duplicate import")
    aliases := imp.alias.text :: aliases
    let some m := Link.selectNamed (·.name.text) done imp.target.text
      | throw (problem imp.target s!"unknown module '{imp.target.text}'")
    if file.interface && (m.ascribed.isSome || !m.params.isEmpty || !imp.args.isEmpty) then
      throw (problem imp.target "a signature can import only public data from closed modules")
    if m.ascribed.isNone then names := qualify imp.alias (dataNames m) ++ names
  return names

private def prepare (done : List File) (f : File) : Except Error (File × List DataDecl) := do
  let mut names ← importedData done f
  if f.interface then
    let fields := f.fields.map fun (x,ty) => (x,resolve names ty)
    let defs := f.defs.map fun d => {d with
      signature := resolve names d.signature
      body := resolve names d.body}
    return ({f with fields,defs},[])
  let mut seen := []
  let mut ds := []
  for d in f.decls do
    for tok in d.name :: (if d.codata then [] else d.ctors.map Prod.fst) do
      if seen.contains tok.text || f.imports.any (·.alias.text == tok.text) ||
          f.defs.any (·.name.text == tok.text) then
        throw (problem tok s!"conflicting data name '{tok.text}'")
      seen := tok.text :: seen
    ds := renameData f.name.text names d :: ds
    names := members f.name.text d ++ names
  return (f,ds.reverse)

-- Declaration admission spans several files. Reserve disjoint line
-- ranges while parsing so a rejection can be mapped back to its input.
private def located (input : Input) (offset : Nat) (e : Error) : Issue :=
  let localSite := fun (s : Span) => {s with line := s.line - offset}
  let err : Error := match e with
    | .invalid d => .invalid {d with
        site := localSite d.site
        note := d.note.bind fun (s,msg) =>
          if offset < s.line && s.line ≤ offset + input.bytes.size + 1 then
            some (localSite s,msg) else none}
    | .exhausted s => .exhausted (localSite s)
    | .levelLimit s => .levelLimit (localSite s)
  ⟨input,err⟩

-- The file list is a set of inputs. Order independent units by their
-- declared names so permuting arguments cannot renumber the table.
private def ordered (files : List File) : Except Issue (List File) := do
  let mut pending := files.mergeSort fun a b => decide (a.name.text ≤ b.name.text)
  let mut done := []
  for _ in files do
    let mut later := []
    for f in pending do
      let mut ready := true
      for imp in f.imports do
        unless files.any (fun g => !g.interface && g.name.text == imp.target.text) do
          throw (located f.input f.offset (problem imp.target s!"unknown module '{imp.target.text}'"))
        if !(done.contains imp.target.text) then ready := false
      if ready then done := f.name.text :: done
      else later := f :: later
    if later.length == pending.length then break
    pending := later.reverse
  if let f :: _ := pending then throw (located f.input f.offset (problem f.name "cyclic module imports"))
  return done.reverse.filterMap fun name => Link.selectNamed (·.name.text) files name


private def atUnit (f : File) (action : Except Error α) : Except Issue α :=
  action.mapError (located f.input f.offset)

/-- The public surface projection of a set of closed library modules. -/
structure Bundle where
  data : List DataDecl
  defs : List Equation
  concrete : List String

private def issueAt (files : List File) (e : Error) : Issue :=
  let site := match e with | .invalid d => d.site | .exhausted s | .levelLimit s => s
  match files.find? (fun f => f.offset < site.line && site.line ≤ f.offset + f.input.bytes.size + 1) with
  | some f => located f.input f.offset e
  | none => ⟨⟨"Prelude",ByteArray.empty⟩,e⟩

private def parseUnits (inputs : List Input) : Except Issue (List File) := do
  let mut offset := 0
  let mut todo := []
  let mut seen := []
  for input in inputs do
    let f ← (parseHeader input offset).mapError (located input offset)
    if seen.contains f.name.text then
      throw (located input offset (problem f.name s!"duplicate unit '{f.name.text}'"))
    seen := f.name.text :: seen
    todo := f :: todo
    offset := offset + input.bytes.size + 1
  todo.reverse.mapM fun f => atUnit f (parseBody todo f)

-- Remove import qualifiers on the public view of a closed library.
-- Only actual exports can lose a qualifier. The private module check
-- has already rejected references outside the declared dependencies.
private def publicNames (f : File) : Names :=
  let data := (dataNames f).map fun (x,e) => (x,ref x e.site)
  data ++ f.defs.filterMap fun e => do
    let x ← e.name.binding
    return (x,ref x e.name.site)

private def project (prior : List File) (f : File) : Except Error (List DataDecl × List Equation) := do
  let mut names := []
  for imp in f.imports do
    let some dep := Link.selectNamed (·.name.text) prior imp.target.text
      | throw (problem imp.target "a library import must precede its client")
    names := qualify imp.alias (publicNames dep) ++ names
  let ds := f.decls.map fun d => {d with
    params := d.params.map fun (x,e) => (x,resolve names e)
    index := d.index.map (resolve names)
    ctors := d.ctors.map fun (x,e) => (x,resolve names e)}
  let defs := f.defs.map fun e => {e with
    signature := resolve names e.signature
    body := resolve names e.body}
  return (ds,defs)

-- Reject accidental capture while opening imports. Names may change,
-- but slots, types and the checked definitions must agree exactly.
def sameProgram (a b : Source) : Bool := Id.run do
  unless a.env.visibility == b.env.visibility do return false
  if h : a.size = b.size then
    for i in List.finRange b.size do
      let ty : Core.Term b.size := h ▸ a.env.library.types (i.cast h.symm)
      unless ty == b.env.library.types i do return false
    unless a.definitions.length == b.definitions.length do return false
    for ((_,x),(_,y)) in a.definitions.zip b.definitions do
      let term : Core.Term b.size := h ▸ x.term
      let ty : Core.Term b.size := h ▸ x.type
      unless term == y.term && ty == y.type && x.visibility == y.visibility do return false
    return true
  return false

private def flatBundle (files : List File) : Except Issue Bundle := do
  let mut prior := []
  let mut data := []
  let mut defs := []
  let mut concrete := []
  for f in files do
    if f.interface || f.ascribed.isSome || !f.params.isEmpty || !f.runs.isEmpty then
      throw (located f.input f.offset (problem f.name "expected a closed, transparent library module"))
    let (ds,es) ← atUnit f (project prior f)
    prior := f :: prior
    data := data ++ ds
    defs := defs ++ es
    for e in es do
      if (f.levels.binders.lookup e.name.site).isNone then
        if let some name := e.name.binding then concrete := name :: concrete
  return ⟨data,defs,concrete.reverse⟩

private def standardMembers (d : Universes.Decl) : Levels.Members :=
  if d.kind != .family then [] else
    let owner := d.name.text
    let ctor := (d.rows.drop 1).filterMap fun row => row.head?.map (·.text)
    (["elim","elimW","elim0"] ++ ctor).map fun x => (owner ++ "." ++ x,owner,x)

private def specialize (prior : Universes.Prefix) (files : List File) (data : List DataDecl)
    (defs : List Equation) (runs : List Expr) (library : Bool) : Except Error Source := do
  let notes := files.foldl (fun n f => Levels.Notes.append n f.levels) {}
  if data.isEmpty && notes.binders.isEmpty && notes.uses.isEmpty then
    return ← prior.file.source.checkBlock defs runs
  let members := data.flatMap Levels.members ++ prior.decls.flatMap standardMembers
  let start := prior.decls.length
  let mut ds := []
  for d in data do
    let x ← Levels.declare notes members (start + ds.length) d.name (.inl d)
    ds := {x with prelude := library} :: ds
  for e in defs do
    let x ← Levels.declare notes members (start + ds.length) e.name (.inr (.inl e))
    ds := {x with prelude := library} :: ds
  for e in runs do
    let x ← Levels.declare notes members (start + ds.length) ⟨"#run",e.site⟩ (.inr (.inr e))
    ds := x :: ds
  return (← prior.extend ds.reverse).source

-- Resolve aliases and seals before selecting any instances. Both abstract
-- and instantiated runs use the same table and the same binder telescope.
private def assemble (prior : Universes.Prefix) (units : List File) (library : Bool)
    (stepOwner : Option String := none) :
    Except Issue (Source × List String) := do
  let mut files := []
  let mut blocks := []
  for f in units do
    let (ready,ds) ← atUnit f (prepare files f)
    files := ready :: files
    blocks := ds :: blocks
  files := files.reverse
  let base := prior.file.source
  let mut ctx : Context := {}
  let mut entry := none
  let mut trace := []
  let mut defs := []
  for f in files do
    if f.interface then
      defs := defs ++ (← atUnit f (specEquations base f))
      ctx := {ctx with specs := f :: ctx.specs}
  let mut runs := []
  for f in files do
    unless f.interface do
      let m ← atUnit f (planModule base ctx f stepOwner)
      defs := defs ++ m.equations
      trace := trace ++ m.trace
      ctx := {ctx with templates := m.template :: ctx.templates}
      if !m.abstracts.isEmpty then
        entry := some (f,m.depth)
        runs := m.abstracts ++ m.abstracts.map (fun e => m.witnesses.foldl Expr.app e)
  let s ← (specialize prior files blocks.reverse.flatten defs runs library).mapError (issueAt files)
  let some (f,depth) := entry | return (s,trace)
  if stepOwner.isSome then
    let [_,_,start,advance] := s.runs
      | throw (located f.input f.offset (problem f.name "expected two checked exports"))
    -- Only the closed, rechecked pair reaches protocol validation.
    return ({s with definitions := [("start",start),("advance",advance)],runs := []},trace)
  for (e,c) in f.runs.zip s.runs do
    let ty ← atUnit f (normal (n := 0) e.site s.env c.type)
    unless observable (printable files) (n := 0) s.env depth ty do
      throw (located f.input f.offset (failure .typing e.site "module #run expects a public Bit or Nat"))
  return ({s with runs := s.runs.drop f.runs.length},trace)

def linkWith (prior : Universes.Prefix) (inputs : List Input) :
    Except Issue (Source × List String) := do
  assemble prior (← ordered (← parseUnits inputs)) false

/-- Check all supplied files without opening any ambient names. -/
def explicit (inputs : List Input) : Except Issue (Source × List String) := do
  let files ← parseUnits inputs
  let empty ← (Universes.checkedPrefix []).mapError (issueAt files)
  assemble empty (← ordered files) false

/-- The driver names a public family and its required level tuple.
Project its declaration position and its generated names together. -/
structure FamilySelection where
  owner : String
  family : String
  levels : List Nat := []

def transition (inputs : List Input) (stepOwner : String) (required : List FamilySelection) :
    Except Issue (Source × List Nat) := do
  let files ← parseUnits inputs
  let main :: _ := files | throw ⟨⟨"entry",.empty⟩,failure .scope default "missing entry"⟩
  let reject := fun msg => located main.input main.offset (problem main.name msg)
  unless main.name.text == "Main" && !main.interface && main.params.isEmpty &&
      main.ascribed.isNone && files.all (·.runs.isEmpty) do
    throw (reject "expected an unsealed, closed Main without #run")
  let units ← ordered files
  let empty ← (Universes.checkedPrefix []).mapError (issueAt files)
  let (s,_) ← assemble empty units false (some stepOwner)
  let families := units.flatMap fun f => f.decls.map (f,·)
  let mut origins := []
  let mut names := []
  for request in required do
    let owner := request.owner
    let family := request.family
    let some ((f,d),i) := families.zipIdx.find? (fun ((f,d),_) =>
      f.name.text == owner && d.name.text == family && f.ascribed.isNone && !d.codata)
      | throw (reject s!"missing public family {owner}.{family}")
    let arity := ((f.levels.binders.lookup d.name.site).getD []).length
    unless arity == request.levels.length do throw (reject s!"unexpected levels for {family}")
    origins := i :: origins
    let key := request.levels.foldl (fun x u => x ++ "{" ++ toString u ++ "}") (familyKey owner family)
    let mut fields := [(family,key)]
    for (x,_) in d.ctors do
      fields := (family ++ "." ++ x.text,key ++ "." ++ ctorKey owner family x.text) :: fields
    for (publicName,internalName) in fields do
      let some slot := s.env.names.lookup internalName
        | throw (reject s!"missing instance of {publicName}")
      names := (publicName,slot) :: names
  return ({s with env := {s.env with names}},origins.reverse)

/-- Render only after the abstract observation check. Find constructor slots
in this allocation, including when an unrelated specialization moved them. -/
def results (s : Source) : List String := Id.run do
  let mut names := s.env.names
  for (owner,family,labels) in [("Prelude.Foundation","Bit",["Off","On"]),
      ("Prelude.Nat","Nat",["Zero","Succ"])] do
    for label in labels do
      let key := familyKey owner family ++ "." ++ ctorKey owner family label
      if let some slot := s.env.names.lookup key then names := (label,slot) :: names
  return s.runs.map fun e =>
    showTerm (globalName s.env.library names) (n := 0) [] (Core.Checker.evaluateTotal e.valid).value

/-- The search graph includes type dependencies. Only the import graph
determines implementation order in ordered. -/
def dependencies (input : Input) : Except Issue (Token × List Token × Bool) := do
  let f ← (parseHeader input 0).mapError (located input 0)
  return (f.name, f.imports.map (·.target) ++ f.params.map Prod.snd ++ f.ascribed.toList,
    f.items.any (fun row => row.head?.any (·.text == "#run")))

private def closed (files : List File) (empty : Universes.Prefix) : Except Issue (Bundle × Source) := do
  let bundle ← flatBundle files
  let (linked,_) ← assemble empty files true
  return (bundle,linked)

/-- Check an ordered manifest with explicit imports. A caller opening the
library must compare its checked projection using `sameProgram`. -/
def linked (inputs : List Input) : Except Issue (Bundle × Source) := do
  let files ← parseUnits inputs
  closed files (← (Universes.checkedPrefix []).mapError (issueAt files))

/-- Check a closed worker and compare its public projection. -/
def bootstrap (inputs : List Input) : Except Issue (Bundle × Source) := do
  let files ← parseUnits inputs
  let empty ← (Universes.checkedPrefix []).mapError (issueAt files)
  let (bundle,linked) ← closed files empty
  let opened ← (specialize empty files bundle.data bundle.defs [] true).mapError (issueAt files)
  unless sameProgram linked opened do
    throw ⟨⟨"Prelude",ByteArray.empty⟩,failure .typing ⟨1,1,1⟩ "opening the library changed a Core term"⟩
  return (bundle,opened)

end Linea.Modules
