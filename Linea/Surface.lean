import Linea.Surface.Explain

/-! Elaborate explicit arguments with expected types and local demand.
Only the final Core checker can produce a checked definition. -/
namespace Linea.Surface
open Core

local instance : BEq String := ⟨fun a b => decide (a = b)⟩

variable {d n : Nat}

/-- Resolve source names to external declaration names, independently of slot order. -/
structure Environment (d : Nat) where
  library : Library d
  names : List (String × Nat) := []
  fuel : Nat := 128
  ambiguous : List String := []
  unavailable : List String := []


/-- The guarantee applies to the elaborated Core pair. Source correspondence
and completeness of elaboration are separate questions. -/
structure Checked (ds : Library d) where
  term : Term d
  type : Term d
  valid : Checker.Judgment ds .empty term type Budget.empty

private abbrev Pair (k : Nat) := Term k × Term k
private abbrev Scope (k : Nat) := String → Option (Pair k)

private def extend (ctx : Scope n) (name : Option String) (a : Term n) : Scope (n+1) :=
  fun x => if name == some x then some (.var 0, a.weaken)
    else (ctx x).map fun (t,b) => (t.weaken, b.weaken)

private def initial (env : Environment d) : Scope d := fun x => do
  let key ← env.names.lookup x
  let level ← env.library.resolve key
  let i := Slot.decl (n := 0) level
  return (.var i, env.library.types i)

private def normal (site : Span) (env : Environment d) (a : Term (d+n)) : Except Error (Term (d+n)) := do
  let some r := Checker.search env.library a env.fuel | throw (.exhausted site)
  return r.val

private def sortLevel (site : Span) (env : Environment d) (a : Term (d+n)) : Except Error Nat := do
  match ← normal site env a with
  | .univ i => return i
  | actual =>
    let ty := showTerm (globalName env.library env.names) [] actual
    throw (failure .typing site s!"expected a type, found a term of type {ty}")

/-- In a live body, the newest slot has the least demand allowed by
the scanner. Applications and shared alternatives are charged by Core. -/
def demand (s : Signature d) (b : Term (d+(n+1))) : Option Grade :=
  ((Usage.scan s (n := n+1) b).out.infer).map fun cost => cost 0

/-- A successful inference comes from an attainable budget. -/
theorem demand_attained (s : Signature d) (b : Term (d+(n+1))) {q : Grade}
    (h : demand s (n := n) b = some q) :
    ∃ u, Use (Usage.scan s (n := n+1) b).out u ∧ u 0 = q := by
  unfold demand at h
  cases e : (Usage.scan s (n := n+1) b).out.infer with
  | none => simp [e] at h
  | some u => exact ⟨u, Cost.sound e, by simpa [e] using h⟩

theorem demand_le (s : Signature d) (b : Term (d+(n+1))) {q : Grade}
    (h : demand s (n := n) b = some q) {u : Budget (n+1)}
    (ok : Usage.Demand s (n := n+1) b u) : q ≤ u 0 := by
  obtain ⟨a, ha, fit⟩ := Use.principal ok
  simp only [demand, ha, Option.map_some, Option.some.injEq] at h
  rw [← h]
  exact fit (Slot.loc (d := d) (0 : Fin (n+1)))

-- Read only uniform parameters, in declaration order, from the expected
-- family. Never solve an index equation or fill an ordinary erased field.
private def fillParameter (env : Environment d) (site : Span) (fn : Term (d+n))
    (remaining : Nat) (expected : Option (Term (d+n))) : Except Error (Term (d+n)) := do
  let invalid := failure .scope site "'_' cannot be used as an expression"
  let some (key,args) := Dispatch.view (d := d) (n := n) fn [] | throw invalid
  let some f := env.library.find? fun f => (Dispatch.pick f key).isSome | throw invalid
  let some ctor := Dispatch.pick f key | throw invalid
  unless args.length < f.arity do
    throw (failure .typing site "only uniform constructor parameters can be inferred")
  unless args.length + 1 + remaining == (Dispatch.ctorGrades f ctor).length do
    throw (failure .typing site "supply every constructor field when inferring parameters")
  let needed := failure .typing site "cannot infer this parameter without a matching expected family"
  let some ty := expected | throw needed
  let some (owner,params) := Dispatch.view (d := d) (n := n) (← normal site env ty) [] | throw needed
  unless owner.val == f.key.level.val && params.length == f.arity + f.index.isSome.toNat do throw needed
  let some (.zero,v) := params[args.length]? | throw needed
  return v

-- This pilot handles only the two flat constructors of Bit or Decision.
-- Resolve labels through the owner even if a local shadows a short name.
private def caseHead (env : Environment d) (ctx : Scope (d+n)) (scrut : Token)
    (expected : Option (Term (d+n))) (labels : List (Token × Nat)) :
    Except Error (Pair (d+n)) := do
  let some (_,ty) := ctx scrut.text | throw (failure .scope scrut.site s!"unknown name '{scrut.text}'")
  let some result := expected | throw (failure .typing scrut.site "expected a result type for case")
  let domain ← normal scrut.site env ty
  let bad := failure .typing scrut.site "expected a flat Bit or Decision scrutinee"
  let some (key,args) := Dispatch.view (d := d) (n := n) domain [] | throw bad
  let some f := env.library.find? fun f => f.key.level.val == key.val | throw bad
  let family := globalName env.library env.names key
  unless ["Bit","Decision"].contains family && !f.recursive && f.index.isNone &&
      f.arity == args.length && f.ctors.length == 2 && f.scrut == .one do throw bad
  if let some (extra,_) := labels[2]? then throw (failure .grammar extra.site "extra case branch")
  for (c,i) in f.ctors.zipIdx do
    let name := globalName env.library env.names c.key.level
    let some (label,count) := labels[i]? | throw (failure .grammar scrut.site s!"missing branch for {name}")
    unless env.names.lookup (family ++ "." ++ label.text) == some c.key.name do
      throw (failure .grammar label.site s!"expected branch for {name} in declaration order")
    let arity := (Dispatch.fieldGrades c.fields).length
    unless count == arity do
      throw (failure .grammar label.site s!"expected {arity} field binders for {name}")
  -- Instantiate just the uniform parameters and the constant motive.
  -- Ordinary application then checks the methods and the scrutinee.
  let motive := Term.lam .zero domain result.weaken
  let params := args ++ [(.zero,motive)]
  let mut headTy := f.eliminatorType.rename fun i => Slot.decl (n := n) i.rev
  for (_,arg) in params do
    let .pi .zero _ body := headTy | throw bad
    headTy := body.instantiate arg
  return (Dispatch.applyArgs f.elim.term params, headTy)

private def Expr.omission : Expr → Option Span
  | .omitted site => some site
  | _ => none

-- In a direct lambda application, an untyped binder needs a domain
-- from its argument. Ordinary calls go in the other direction.
private def needsDomain : Expr → Nat → Bool
  | .app f _, i => needsDomain f (i+1)
  | .lam _ _ a _, 0 => a.isNone
  | .lam _ _ _ b, i+1 => needsDomain b i
  | _, _ => false

/-- Each pending application contributes one slot, even for an annotated
binder. The result expectation is available after these slots are consumed. -/
private def elaborate (env : Environment d) {n : Nat} (ctx : Scope (d+n))
    (e : Expr) (expected : Option (Term (d+n)))
    (pending : List (Option (Term (d+n)))) : Except Error (Pair (d+n)) := do
  match e with
  | .sort _ => return (.univ 0, .univ 1)
  | .omitted site => throw (failure .scope site "'_' cannot be used as an expression")
  | .caseHead scrut labels => caseHead env ctx scrut expected labels
  | .name tok =>
    let x := tok.text
    if let some p := ctx x then return p
    if env.ambiguous.contains x then
      let candidates := env.names.filterMap fun (name,_) => do
        let [_,short] := (name.toUTF8.data.toList.map fun b => Char.ofNat b.toNat).splitOn '.'
          | none
        if String.ofList short == x then some name else none
      let choices := String.intercalate " or " candidates.reverse
      throw (failure .scope tok.site s!"ambiguous constructor '{x}', use {choices}")
    if env.unavailable.contains x then
      throw (failure .scope tok.site s!"'{x}' requires exactly one fieldless constructor")
    throw (failure .scope tok.site s!"unknown name '{x}'")
  | .pi _ x q domain body =>
    let (a,ta) ← elaborate env ctx domain none []
    let i ← sortLevel domain.site env ta
    let (b,tb) ← elaborate env (n := n+1) (extend ctx x a) body none []
    let j ← sortLevel body.site env (n := n+1) tb
    return (.pi q a b, .univ (max i j))
  | .lam tok written annotation body =>
    let x := tok.text
    let (grade, hint, result) ← match pending, expected with
      | [], some ty => do
        let .pi q a b ← normal tok.site env ty | throw (failure .typing tok.site s!"expected a function for '{x}'")
        pure (some q, some a, some b)
      | _, _ => pure (none, pending.head?.join, expected.map Term.weaken)
    if let (some q, some r) := (written, grade) then
      unless q == r do throw (failure .typing tok.site s!"grade conflicts with signature for '{x}'")
    let a ← match annotation, hint with
      | some domain, _ => do
        let (a,ta) ← elaborate env ctx domain none []
        let _ ← sortLevel domain.site env ta
        pure a
      | none, some a => pure a
      | none, none => throw (failure .typing tok.site s!"missing domain for '{x}'")
    let (b,tb) ← elaborate env (n := n+1) (extend ctx tok.binding a) body result
      (pending.drop 1 |>.map (Option.map Term.weaken))
    let some q := written <|> grade <|> demand env.library.signature (n := n) b
      | throw (failure .usage tok.site s!"cannot infer demand for '{x}'")
    return (.lam q a b, .pi q a tb)
  | .app f arg =>
    let supplied ← if needsDomain f 0 then do
        pure (some (← elaborate env ctx arg none []))
      else pure none
    let (fn,ty) ← elaborate env ctx f expected (supplied.map Prod.snd :: pending)
    let actual ← normal f.site env ty
    let .pi q a b := actual | do
      let ty := showTerm (globalName env.library env.names) [] actual
      throw (failure .typing f.site s!"expected a function, found {ty}")
    if let some site := arg.omission then
      let v ← fillParameter env site fn pending.length expected
      return (.app q fn v, b.instantiate v)
    let (v,_) ← match supplied with
      | some p => pure p
      | none => elaborate env ctx arg (some a) []
    return (.app q fn v, b.instantiate v)
termination_by sizeOf e
decreasing_by all_goals simp_all <;> omega

private def verify (env : Environment d) (ctx : Scope d) (body : Expr)
    (signature : Option Expr) : Except Error (Checked env.library) := do
  let expected ← signature.mapM fun s => do
    let (a,ta) ← elaborate env (n := 0) ctx s none []
    let _ ← sortLevel s.site env (n := 0) ta
    pure a
  let (t,inferred) ← elaborate env (n := 0) ctx body expected []
  let a := expected.getD inferred
  match Checker.tryCheck env.library env.fuel .empty t a Budget.empty with
  | none => throw (.exhausted body.site)
  | some (.isFalse _) => throw (.invalid (explain env.library env.names env.fuel body signature t a))
  | some (.isTrue h) => return ⟨t,a,h⟩

/-- Check one expression, optionally against a written signature. -/
def check (env : Environment d) (source : String) (signature : Option String := none) :
    Except Error (Checked env.library) := do
  let body ← (parse source).mapError Error.invalid
  let ty ← (signature.mapM parse).mapError Error.invalid
  verify env (initial env) body ty

private def checkProgram (env : Environment d) (prior : List (String × Checked env.library))
    (defs : List Definition) (runs : List Expr) :
    Except Error (List (String × Checked env.library) × List (Checked env.library)) := do
  let mut ctx := initial env
  for (name,c) in prior do
    let prev := ctx
    ctx := fun x => if x == name then some (c.term,c.type) else prev x
  let mut entries := []
  for decl in defs do
    if decl.name.binding.isSome &&
        ((ctx decl.name.text).isSome || env.ambiguous.contains decl.name.text) then
      throw (failure .scope decl.name.site s!"duplicate name '{decl.name.text}'")
    let checked ← (verify env ctx decl.body (some decl.signature)).mapError fun
      | .invalid d =>
        if d.site.line < decl.body.site.line then .invalid d
        else .invalid {d with note := d.note <|> some (decl.signature.site,"signature declared here")}
      | e => e
    let some name := decl.name.binding | continue
    entries := (name, checked) :: entries
    let prev := ctx
    ctx := fun x => if x == name then some (checked.term,checked.type) else prev x
  let values ← runs.mapM fun e => verify env ctx e none
  return (entries.reverse,values)

/-- A definition-only client never executes commands. -/
private def checkDefinitions (env : Environment d) (prior : List (String × Checked env.library))
    (defs : List Definition) : Except Error (List (String × Checked env.library)) :=
  Prod.fst <$> checkProgram env prior defs []

/-- Check every signed equation in order. Only named definitions are
returned and available for expansion in later equations. -/
def checkFileBytes (env : Environment d) (source : ByteArray) :
    Except Error (List (String × Checked env.library)) := do
  checkDefinitions env [] (← (parseFileBytes source).mapError Error.invalid)

def checkFile (env : Environment d) (source : String) := checkFileBytes env source.toUTF8

/-- A checked source file keeps admission and the named definitions
indexed by the very same table. -/
structure Source where
  size : Nat
  env : Environment size
  admitted : env.library.admit = true
  families : List String
  definitions : List (String × Checked env.library)
  runs : List (Checked env.library)

/-- A run result is the complete source normal form in the admitted table. -/
def Source.results (s : Source) : List String :=
  s.runs.map fun e =>
    showTerm (globalName s.env.library s.env.names) (n := 0) [] (Checker.evaluateTotal e.valid).value

namespace DataDecl

-- Size the table before elaboration. Generation and admission independently
-- check the actual slots, including eligibility for the last one.
private def width (decl : DataDecl) : Nat :=
  3 + decl.ctors.length + match decl.ctors with
    | [(_, .pi ..)] => 0
    | [_] => 1
    | _ => 0

private def key (site : Span) (i : Nat) : Except Error (Key d) :=
  if h : i < d then .ok ⟨i,i,h⟩ else .error (failure .declaration site "declaration table overflow")

private structure Params (d : Nat) where
  count : Nat
  params : Parameters d count
  ctx : Scope (d+count)

private def domain (env : Environment d) (ctx : Scope (d+n)) (e : Expr) :
    Except Error (Term (d+n)) := do
  let (a,t) ← elaborate env ctx e none []
  let _ ← sortLevel e.site env t
  return a

private def parameters (env : Environment d) (decl : DataDecl) : Except Error (Params d) := do
  let mut p : Params d := ⟨0, .nil, initial env⟩
  for (x,e) in decl.params do
    let a ← domain env p.ctx e
    p := ⟨p.count+1, p.params.snoc a, extend p.ctx x.binding a⟩
  return p

-- Match the fully applied family with its original parameters under
-- the current field binders. Only the final index may vary.
private def resultIndex (self t : Term (d+n)) : (b : Bool) → Option (Index d b n)
  | false => if t == self then some .none else none
  | true => match t with
    | .app .zero f i => if f == self then some (.atTerm i) else none
    | _ => none

private def resultSite : Expr → Span
  | .pi _ _ _ _ body => resultSite body
  | e => e.site

private def fields (site : Span) (b : Bool) {n : Nat} (self t : Term (d+n)) :
    Except Error (Fields d b n) := do
  match t with
  | .pi q a body =>
    let rest ← fields site b (n := n+1) self.weaken body
    if let some i := resultIndex self a b then return .child q i rest
    return .field q a rest
  | _ =>
    let some i := resultIndex self t b
      | throw (failure .declaration site "expected the family applied to its uniform parameters and any index")
    return .result i
termination_by sizeOf t
decreasing_by simp_all <;> omega

private def family (env : Environment d) (decl : DataDecl) (start : Nat) :
    Except Error (Family d) := do
  let p ← parameters env decl
  let ix ← decl.index.mapM (domain env p.ctx)
  let elim := start + 1 + decl.ctors.length
  let f : Family d := {
    key := ← key decl.name.site start, arity := p.count, params := p.params,
    index := ix, universeLevel := 0, ctors := [], elim := ← key decl.name.site elim }
  let ctx : Scope (d+p.count) := fun x =>
    if x == decl.name.text then
      some (f.key.term, f.familyType.rename fun i => Slot.decl (n := p.count) i.rev)
    else p.ctx x
  let mut cs : List f.Ctor := []
  for (name,e) in decl.ctors do
    let t ← domain env ctx e
    let body ← fields (resultSite e) f.index.isSome (f.head f.key) t
    cs := ⟨← key name.site (start + 1 + cs.length), body⟩ :: cs
  let block := {f with ctors := cs.reverse}
  -- Localize only after the original block check. A later constructor may
  -- still exhaust fuel during elaboration.
  unless block.annotations do
    for ((_,e),c) in decl.ctors.zip block.ctors do
      unless c.fields.before block.key.level do
        throw (failure .declaration e.site "only direct, uniform recursive fields are allowed")
    throw (failure .declaration decl.name.site "invalid dependency in family header")
  let some result := block.generate (elim+1) (elim+2)
    | throw (failure .declaration decl.name.site "cannot allocate eliminators")
  return result

private def add (env : Environment d) (decl : DataDecl) (start : Nat)
    (owners : List String) : Except Error (Environment d) := do
  let name := decl.name.text
  if (env.names.lookup name).isSome || env.ambiguous.contains name then
    throw (failure .declaration decl.name.site "duplicate family or constructor name")
  let f ← family env decl start
  let mut names := (name,start) :: env.names
  let mut ambiguous := env.ambiguous
  for ((tok,_),c) in decl.ctors.zip f.ctors do
    let x := tok.text
    if x == name || owners.contains x then throw (failure .declaration tok.site s!"constructor '{x}' conflicts with family")
    names := (name ++ "." ++ x,c.key.name) :: names
    if ambiguous.contains x then continue
    if (names.lookup x).isSome then
      names := names.filter fun p => p.1 != x
      ambiguous := x :: ambiguous
    else names := (x,c.key.name) :: names
  for r in f.rules do
    let suffix := match r.scrut with
      | .one => ".elim"
      | .many => ".elimW"
      | .zero => ".elim0"
    names := (name ++ suffix,r.key.name) :: names
  let unavailable := if f.singleton then env.unavailable else (name ++ ".elim0") :: env.unavailable
  return {env with library := env.library ++ [f], names, ambiguous, unavailable}

end DataDecl

/-- Elaborate declarations in order, admit the complete table, then check
all definitions. No partially populated table escapes on failure. -/
def loadBytes (source : ByteArray) (fuel := 128) : Except Error Source := do
  let ⟨ds,defs,runs⟩ ← (parseSource source).mapError Error.invalid
  let size := (ds.map DataDecl.width).sum
  let mut env : Environment size := {library := [], fuel}
  let mut start := 0
  let mut owners := []
  for decl in ds do
    env ← decl.add env start owners
    start := start + decl.width
    owners := decl.name.text :: owners
  if h : env.library.admit = true then
    let (checked,requests) ← checkProgram env [] defs runs
    return ⟨size, env, h, owners.reverse, checked, requests⟩
  else
    for (decl,f) in ds.zip env.library do
      for ((x,e),c) in decl.ctors.zip f.ctors do
        unless decide (Literal.infer (f.params.context env.library.types) (f.constructorBody c) =
            some (.univ f.universeLevel)) do
          throw (failure .declaration e.site s!"invalid type or universe for constructor '{x.text}'"
            (some (decl.name.site,"family declared here")))
      unless Library.sorted env.library.types f.key.level.rev do
        throw (failure .declaration decl.name.site s!"invalid family type for '{decl.name.text}'")
    throw (failure .declaration ((ds.head?.map fun d => d.name.site).getD ⟨1,1,1⟩)
      "Core rejected the declaration table")

def load (source : String) (fuel := 128) := loadBytes source.toUTF8 fuel

/-- Check additional signed equations against a previously checked file. -/
def Source.checkBytes (s : Source) (source : ByteArray) :
    Except Error (List (String × Checked s.env.library)) := do
  checkDefinitions s.env s.definitions (← (parseFileBytes source).mapError Error.invalid)

/-- Check a client with the available declarations and earlier definitions.
Only the new definitions and requests are returned. -/
def Source.client (s : Source) (input : ByteArray) : Except Error Source := do
  let prog ← (parseSource input).mapError Error.invalid
  if let decl :: _ := prog.declarations then
    throw (failure .declaration decl.name.site "cannot add data declarations to a loaded table")
  let (defs,runs) ← checkProgram s.env s.definitions prog.definitions prog.runs
  return {s with definitions := defs, runs}

end Linea.Surface
