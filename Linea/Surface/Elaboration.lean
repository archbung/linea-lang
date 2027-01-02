import Linea.Surface.Arguments

/-! Elaborate surface arguments with expected types and local demand.
Only the final Core checker can produce a checked definition. -/
namespace Linea.Surface
open Core

local instance : BEq String := ⟨fun a b => decide (a = b)⟩

variable {d n : Nat}

/-- The guarantee applies to the elaborated Core pair. Source correspondence
and completeness of elaboration are separate questions. -/
structure Checked (ds : Library d) where
  term : Term d
  type : Term d
  valid : Checker.Judgment ds .empty term type Budget.empty
  visibility : List (Option String) := []

private abbrev Pair (k : Nat) := Term k × Term k
private abbrev Scope (k : Nat) := String → Option (Pair k × List (Option String))

private def extend (ctx : Scope n) (name : Option String) (a : Term n) : Scope (n+1) :=
  fun x => if name == some x then some ((.var 0, a.weaken),[])
    else (ctx x).map fun ((t,b),slots) => ((t.weaken, b.weaken),slots)

private def initial (env : Environment d) : Scope d := fun x => do
  if let some i := env.sorts.lookup x then return ((.univ i,.univ (env.universeSucc i)),[])
  let key ← env.names.lookup x
  let level ← env.library.resolve key
  let i := Slot.decl (n := 0) level
  -- Hand-built environments may have no source labels. In that case
  -- inherited parameters are still hidden and can be supplied by position.
  let slots := (env.visibility.lookup key).getD <| Id.run do
    let some f := env.library.families.find? fun f => (Dispatch.pick f level).isSome | return []
    return List.replicate f.arity (some "_")
  return ((.var i, env.library.types i),slots)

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

-- This pilot handles only the two flat constructors of Bit or Decision.
-- Resolve labels through the owner even if a local shadows a short name.
private def caseHead (env : Environment d) (scrut : Expr) (ty : Term (d+n))
    (expected : Option (Term (d+n))) (labels : List (Token × Nat)) :
    Except Error (Pair (d+n)) := do
  let some result := expected | throw (failure .typing scrut.site "expected a result type for case")
  let domain ← normal scrut.site env ty
  let bad := failure .typing scrut.site "expected a flat Bit or Decision scrutinee"
  let some (key,args) := Dispatch.view (d := d) (n := n) domain [] | throw bad
  let some f := env.library.families.find? fun f => f.key.level.val == key.val | throw bad
  let family := globalName env.library env.names key
  -- The module resolver generates these keys only for the selected owners.
  -- A label is interpreted inside the scrutinee family, never as a free name.
  let owner := match family with
    | "@data.Prelude.Foundation.@Bit" => some "@ctor.Prelude.Foundation.@Bit.@"
    | "@data.Std.Scoped.@Decision" => some "@ctor.Std.Scoped.@Decision.@"
    | "@data.Std.Control.@Decision" => some "@ctor.Std.Control.@Decision.@"
    | _ => none
  unless (owner.isSome || ["Bit","Decision"].contains family) && !f.recursive && f.index.isNone &&
      f.arity == args.length && f.ctors.length == 2 && f.scrut == .one do throw bad
  if let some prefixKey := owner then
    let expected := match family with
      | "@data.Prelude.Foundation.@Bit" => (0,["Off","On"])
      | "@data.Std.Scoped.@Decision" => (1,["Resume","Cancel"])
      | _ => (1,["Stop","Reply"])
    unless f.universeLevel == 0 && f.arity == expected.1 do throw bad
    for (c,x) in f.ctors.zip expected.2 do
      unless env.names.lookup (family ++ "." ++ prefixKey ++ x) == some c.key.name do throw bad
  if let some (extra,_) := labels[2]? then throw (failure .grammar extra.site "extra case branch")
  for (c,i) in f.ctors.zipIdx do
    let full := globalName env.library env.names c.key.level
    let name := match (full.toUTF8.data.toList.map fun b => Char.ofNat b.toNat).splitOn '.' with
      | [_,short] => String.ofList short
      | _ => full
    let some (label,count) := labels[i]? | throw (failure .grammar scrut.site s!"missing branch for {name}")
    let field := (owner.getD "") ++ label.text
    unless env.names.lookup (family ++ "." ++ field) == some c.key.name do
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

private def Expr.direct : Expr → Bool
  | .name _ => true
  | .app f _ => f.direct
  | _ => false

-- In a direct lambda application, an untyped binder needs a domain
-- from its argument. Ordinary calls go in the other direction.
private def needsDomain : Expr → Nat → Bool
  | .app f _, i => needsDomain f (i+1)
  | .lam _ _ a _, 0 => a.isNone
  | .lam _ _ _ b, i+1 => needsDomain b i
  | _, _ => false

-- Retain written applications such as add Zero x before definitions expand.
private def endpoint (e : Expr) (nested := false) : Option String := do
  match e with
  | .name tok => return tok.text
  | .sort _ => return "Type"
  | .app f x =>
    let text := (← endpoint f false) ++ " " ++ (← endpoint x true)
    return if nested then "(" ++ text ++ ")" else text
  | _ => none

private def equationSides (goal : Option Expr) : Option (String × String) := do
  let some (.app (.app (.app (.name head) _) lhs) rhs) := goal | none
  guard (head.text == "Id")
  return (← endpoint lhs, ← endpoint rhs)

-- A folded equation can start with binders copied from the signature.
-- When search gives no inner location, point past the leading lambdas.
private def Expr.bodySite : Expr → Span
  | .lam _ _ _ body => body.bodySite
  | e => e.site

-- Receiver operations are qualified by their owner. A same-named local
-- hides that qualification, just as it hides a universe instance.
private def shadowedReceiver (env : Environment d) (ctx : Scope (d+n)) (x : String) : Bool :=
  Id.run do
    if n == 0 then return false
    let [cs,_] := (x.toUTF8.data.toList.map fun b => Char.ofNat b.toNat).splitOn '.'
      | return false
    let owner := String.ofList cs
    let some ((.var i,_),_) := ctx owner | return false
    unless i.val < n do return false
    let some k := env.names.lookup owner | return false
    return env.library.any fun
      | .codata D => D.key.name == k
      | .data _ => false

/-- A named head receives delayed callArgs in the caller's scope. For a
direct lambda, pendingDomains has one slot per application, even when an
annotation supplies the domain. Consume these slots before matching the
remaining binders against the expected result type. -/
private def elaborate (env : Environment d) {n : Nat} (ctx : Scope (d+n))
    (e : Expr) (expected : Option (Term (d+n)))
    (pendingDomains : List (Option (Term (d+n))))
    (callArgs : List (Arguments.Graded (d+n)) := []) (signature := false) (live := false)
    (goal : Option Expr := none) (equationBinders := 0) :
    Except Error (Arguments.Expansion (d+n)) := do
  match e with
  | .sort _ => return ⟨.univ 0, .univ (env.universeSucc 0),e⟩
  | .omitted site => throw (failure .scope site "'_' cannot be used as an expression")
  | .braced site .. => throw (failure .typing site "expected a direct call with a hidden binder")
  | .caseHead scrut labels =>
    let ty ← match scrut with
      | .name tok => do
        let some ((_,ty),_) := ctx tok.text | do
          if env.ambiguous.contains tok.text then
            throw (failure .scope tok.site s!"ambiguous constructor '{tok.text}', bind a qualified constructor to a name before case")
          throw (failure .scope tok.site s!"unknown name '{tok.text}'")
        pure ty
      | _ => do pure (← elaborate env ctx scrut none []).type
    let (t,a) ← caseHead env scrut ty expected labels
    return ⟨t,a,e⟩
  | .name tok =>
    let x := tok.text
    if let some ((fn,ty),slots) := ctx x then
      if shadowedReceiver env ctx x then
        throw (failure .scope tok.site "a local variable shadows this declaration")
      return ← Arguments.applyGraded env tok fn ty slots callArgs expected (equationSides goal)
    if env.ambiguous.contains x then
      let candidates := env.names.filterMap fun (name,k) => do
        let [_,short] := (name.toUTF8.data.toList.map fun b => Char.ofNat b.toNat).splitOn '.'
          | none
        guard (String.ofList short == x)
        -- An observation or generated producer can share this suffix.
        guard (env.library.catalog.any fun a => a.family.ctors.any fun c => c.key.name == k)
        some name
      let choices := String.intercalate " or " candidates.reverse
      throw (failure .scope tok.site s!"ambiguous constructor '{x}', use {choices}")
    if env.unavailable.contains x then
      throw (failure .scope tok.site s!"'{x}' requires exactly one fieldless constructor")
    throw (failure .scope tok.site s!"unknown name '{x}'")
  | .pi site x q domain body hidden =>
    if hidden then
      unless signature do
        throw (failure .typing site "hidden binders require a direct definition or constructor signature")
    let ⟨a,ta,src⟩ ← elaborate env ctx domain none []
    let i ← sortLevel domain.site env ta
    let ⟨b,tb,rest⟩ ← elaborate env (n := n+1) (extend ctx x a) body none [] [] signature
    let j ← sortLevel body.site env (n := n+1) tb
    return ⟨.pi q a b, .univ (env.universeMax i j), .pi site x q src rest hidden⟩
  | .lam tok written annotation body =>
    let x := tok.text
    let (grade, domainHint, bodyExpected) ← match pendingDomains, expected with
      | [], some ty => do
        let expectedType ← (normal tok.site env ty).mapError fun
          | .exhausted _ => .exhausted body.bodySite
          | err => err
        let .pi q a b := expectedType | do
          let want := showTerm (globalName env.library env.names) [] expectedType
          let found := if equationBinders != 0 then s!"extra parameter '{x}'" else s!"function binding '{x}'"
          throw (failure .typing tok.site s!"expected {want}, found {found}")
        pure (some q, some a, some b)
      | _, _ => pure (none, pendingDomains.head?.join, expected.map Term.weaken)
    if let (some q, some r) := (written, grade) then
      unless q == r do throw (failure .typing tok.site s!"grade conflicts with signature for '{x}'")
    let (a,domainSrc) ← match annotation, domainHint with
      | some domain, _ => do
        let ⟨a,ta,src⟩ ← elaborate env ctx domain none []
        let _ ← sortLevel domain.site env ta
        pure (a,some src)
      | none, some a => pure (a,none)
      | none, none => throw (failure .typing tok.site s!"missing domain for '{x}'")
    let bodyGoal := match pendingDomains,goal with
      | [],some (.pi _ _ _ _ result _) => some result
      | _,_ => none
    let ⟨b,tb,bodySrc⟩ ← elaborate env (n := n+1) (extend ctx tok.binding a) body bodyExpected
      (pendingDomains.drop 1 |>.map (Option.map Term.weaken)) (live := live)
      (goal := bodyGoal) (equationBinders := equationBinders - 1)
    let some q := written <|> grade <|> demand env.library.signature (n := n) b
      | do
        -- An erased argument need not pay for its binders. Until the
        -- caller's grade is known, report only the failed inference.
        if live then
          if let some problem := usageProblem env.library.signature (n := n+1) bodySrc b then
            throw (.invalid problem)
        throw (failure .usage tok.site s!"cannot infer demand for '{x}'")
    return ⟨.lam q a b, .pi q a tb, .lam tok written domainSrc bodySrc⟩
  | .app f arg =>
    if f.direct then
      -- Delay the whole spine so later inputs can determine earlier
      -- parameters. The arguments share the unmodified caller scope.
      let actual : Arguments.Graded (d+n) := match arg with
        | .braced site label value =>
          let placeholder := match value with | .omitted _ => true | _ => false
          let read := fun hint => elaborate env ctx value hint []
          ⟨⟨if placeholder then value.site else site, true, label, placeholder,read⟩,read⟩
        | value =>
          let placeholder := match value with | .omitted _ => true | _ => false
          ⟨⟨value.site, false, none, placeholder, fun hint => elaborate env ctx value hint []⟩,
            fun hint => elaborate env ctx value hint [] (live := live)⟩
      return ← elaborate env ctx f expected [] (actual :: callArgs) (live := live) (goal := goal)
    -- Only a missing domain requires reading the argument before the function.
    let earlyArgument ← if needsDomain f 0 then do
        pure (some (← elaborate env ctx arg none []))
      else pure none
    let ⟨fn,ty,fnSrc⟩ ← elaborate env ctx f expected
      (earlyArgument.map Arguments.Expansion.type :: pendingDomains) (live := live)
    let actual ← normal f.site env ty
    let .pi q a b := actual | do
      let ty := showTerm (globalName env.library env.names) [] actual
      throw (failure .typing f.site s!"expected a function, found {ty}")
    let ⟨v,_,argSrc⟩ ← match earlyArgument with
      | some p => pure p
      | none => elaborate env ctx arg (some a) [] (live := live && q != .zero)
    return ⟨.app q fn v, b.instantiate v, .app fnSrc argSrc⟩
termination_by structural e

-- Elaboration proposes a pair. Explain only a definitive Core rejection,
-- using the aligned source trees for both sides.
private def verify (env : Environment d) (admission : Decidable (env.library.admit = true))
    (ctx : Scope d) (body : Expr)
    (signature : Option Expr) (equationBinders := 0) : Except Error (Checked env.library) := do
  let declared ← signature.mapM fun s => do
    if let some issue := s.hiddenConflict then throw (.invalid issue)
    let ⟨a,ta,src⟩ ← elaborate env (n := 0) ctx s none [] [] true
    let _ ← sortLevel s.site env (n := 0) ta
    pure (a,src)
  let expectedType := declared.map Prod.fst
  let ⟨t,inferred,src⟩ ← elaborate env (n := 0) ctx body expectedType [] (live := true) (goal := signature)
    (equationBinders := equationBinders)
  let target := expectedType.getD inferred
  match Checker.tryCheckWithAdmission env.library admission env.fuel .empty t target Budget.empty with
  | none => throw (.exhausted body.bodySite)
  | some (.isFalse _) =>
    throw (.invalid (explain env.library env.names env.fuel src (declared.map Prod.snd) t target))
  | some (.isTrue h) => return ⟨t,target,h,(signature.map Expr.visibility).getD []⟩

/-- Check one expression, optionally against a written signature. -/
def check (env : Environment d) (source : String) (signature : Option String := none) :
    Except Error (Checked env.library) := do
  let body ← (parse source).mapError Error.invalid
  let ty ← (signature.mapM parse).mapError Error.invalid
  verify env inferInstance (initial env) body ty

private def checkProgram (env : Environment d) (admission : Decidable (env.library.admit = true))
    (prior : List (String × Checked env.library))
    (defs : List Equation) (runs : List Expr) :
    Except Error (List (String × Checked env.library) × List (Checked env.library)) := do
  let mut ctx := initial env
  for (name,c) in prior do
    let prev := ctx
    ctx := fun x => if x == name then some ((c.term,c.type),c.visibility) else prev x
  let mut entries := []
  for decl in defs do
    if decl.name.binding.isSome &&
        ((ctx decl.name.text).isSome || env.ambiguous.contains decl.name.text) then
      throw (failure .scope decl.name.site s!"duplicate name '{decl.name.text}'")
    let proposed := verify env admission ctx decl.body (some decl.signature) decl.binderCount
    let checked ← proposed.mapError fun
      | .invalid d =>
        if d.site.line < decl.body.site.line then .invalid d
        else .invalid {d with note := d.note <|> some (decl.signature.site,"signature declared here")}
      | e => e
    let some name := decl.name.binding | continue
    entries := (name, checked) :: entries
    let prev := ctx
    ctx := fun x => if x == name then some ((checked.term,checked.type),checked.visibility) else prev x
  let values ← runs.mapM fun e => verify env admission ctx e none
  return (entries.reverse,values)

/-- A definition-only client never executes commands. -/
private def checkDefinitions (env : Environment d) (admission : Decidable (env.library.admit = true))
    (prior : List (String × Checked env.library))
    (defs : List Equation) : Except Error (List (String × Checked env.library)) :=
  Prod.fst <$> checkProgram env admission prior defs []

/-- Check every signed equation in order. Only named definitions are
returned and available for expansion in later equations. -/
def checkFileBytes (env : Environment d) (source : ByteArray) :
    Except Error (List (String × Checked env.library)) := do
  checkDefinitions env inferInstance [] (← (parseEquations source).mapError Error.invalid)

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
def width (decl : DataDecl) : Nat :=
  if decl.codata then 3 + decl.ctors.length else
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

private def domain (env : Environment d) (ctx : Scope (d+n)) (e : Expr) (signature := false) :
    Except Error (Term (d+n)) := do
  let ⟨a,t,_⟩ ← elaborate env ctx e none [] [] signature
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
  | .pi _ _ _ _ body _ => resultSite body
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

-- For a forbidden dependency, follow the written application down to
-- the argument that mentions the current family.
private def dependencySite {n : Nat} (level : Fin d) (e : Expr) (t : Term (d+n)) : Span :=
  match e,t with
  | .app f a, .app _ fn arg =>
    if Literal.inScope (earlier level) fn then dependencySite level a arg
    else dependencySite level f fn
  | .pi _ _ _ a body _, .pi _ domain rest =>
    if Literal.inScope (earlier level) domain then dependencySite (n := n+1) level body rest
    else dependencySite level a domain
  | .lam _ _ annotation body, .lam _ domain rest =>
    if Literal.inScope (earlier level) domain then dependencySite (n := n+1) level body rest
    else match annotation with
      | some a => dependencySite level a domain
      | none => e.site
  | _,_ => e.site
termination_by structural e

private def literalSite {k : Nat} (ctx : Context k) (src : Expr) (t : Term k)
    (limit : Option Nat := none) : Span :=
  match src,t with
  | .app f a, .app _ fn arg =>
    if (Literal.infer ctx fn).isNone then literalSite ctx f fn
    else if (Literal.infer ctx arg).isNone then literalSite ctx a arg
    else a.site
  | .pi _ _ _ a body _, .pi _ domain rest =>
    match Literal.infer ctx domain with
    | some (.univ i) =>
      if limit.any (fun bound => decide (bound < i)) then literalSite ctx a domain limit
      else literalSite (Context.push ctx domain) body rest limit
    | _ => literalSite ctx a domain
  | .lam _ _ annotation body, .lam _ domain rest =>
    match Literal.infer ctx domain,annotation with
    | some (.univ _),_ => literalSite (Context.push ctx domain) body rest
    | _,some a => literalSite ctx a domain
    | _,none => src.site
  | _,_ => src.site
termination_by structural src

-- The family type binds uniform parameters before its optional index.
private def headerSite {k : Nat} (ctx : Context k) (domains : List Expr) (ty : Term k) :
    Option Span :=
  match domains,ty with
  | src :: rest, .pi _ a body =>
    match Literal.infer ctx a with
    | some (.univ _) => headerSite (Context.push ctx a) rest body
    | _ => some (literalSite ctx src a)
  | _,_ => none
termination_by structural domains

private def indexSite (e : Expr) : Span :=
  match e with
  | .app _ arg => arg.site
  | _ => e.site

private def annotationProblem {b : Bool} {n : Nat} (level : Fin d) (src : Expr)
    (fs : Fields d b n) : Error :=
  let badIndex := fun (e : Expr) (i : Index d b n) role =>
    let site := match e,i with
      | .app _ a, .atTerm t => dependencySite level a t
      | _,_ => e.site
    failure .declaration site s!"{role} cannot refer to the family being declared"
  match src,fs with
  | .pi _ _ _ a body _, .field _ t rest =>
    if Literal.inScope (earlier level) t then annotationProblem level body rest
    else failure .declaration (dependencySite level a t) "only direct, uniform recursive fields are allowed"
  | .pi _ _ _ a body _, .child _ i rest =>
    if i.before level then annotationProblem level body rest
    else badIndex a i "recursive child index"
  | _, .result i => badIndex src i "result index"
  | _,_ => failure .declaration src.site "invalid dependency in constructor"
termination_by structural src

-- Replay literal formation only after admission fails. Walk each domain
-- in the context of earlier fields, keeping its original source line.
private def fieldProblem {n : Nat} (Γ : Context (d+n)) (self t : Term (d+n)) (indexed : Bool)
    (src : Expr) (level : Nat) : Span × String :=
  match src,t with
  | .pi _ _ _ a body _, .pi _ domain rest =>
    if decide (Literal.infer Γ domain = some (.univ level)) then
      fieldProblem (n := n+1) (Context.push Γ domain) self.weaken rest indexed body level
    else if indexed && (resultIndex self domain indexed).isSome then
      (indexSite a,"invalid recursive child index")
    else (literalSite Γ a domain (some level),"invalid field type or universe")
  | _,_ => if indexed then (indexSite src,"invalid result index")
    else (src.site,"invalid constructor result")
termination_by structural src

private def family (env : Environment d) (decl : DataDecl) (start height : Nat) :
    Except Error (Family d) := do
  let p ← parameters env decl
  let ix ← decl.index.mapM (fun e => domain env p.ctx e)
  let elim := start + 1 + decl.ctors.length
  let f : Family d := {
    key := ← key decl.name.site start, arity := p.count, params := p.params,
    index := ix, universeLevel := height, ctors := [], elim := ← key decl.name.site elim }
  let ctx : Scope (d+p.count) := fun x =>
    if x == decl.name.text then
      some ((f.key.term, f.familyType.rename fun i => Slot.decl (n := p.count) i.rev),[])
    else p.ctx x
  let mut cs : List f.Ctor := []
  let inherited := decl.params.map fun (x,_) => (x.text,x.site)
  for (name,e) in decl.ctors do
    if let some issue := e.hiddenConflict inherited then throw (.invalid issue)
    let t ← domain env ctx e true
    let body ← fields (resultSite e) f.index.isSome (f.head f.key) t
    cs := ⟨← key name.site (start + 1 + cs.length), body⟩ :: cs
  let block := {f with ctors := cs.reverse}
  -- Localize only after the original block check. A later constructor may
  -- still exhaust fuel during elaboration.
  unless block.annotations do
    for ((_,e),c) in decl.ctors.zip block.ctors do
      unless c.fields.before block.key.level do
        throw (annotationProblem block.key.level e c.fields)
    throw (failure .declaration decl.name.site "invalid dependency in family header")
  let some result := block.generate (elim+1) (elim+2)
    | throw (failure .declaration decl.name.site "cannot allocate eliminators")
  return result

-- After marking fails, replay the failing row to identify the first
-- offending field, including a later use of a changed successor.
private def responseProblem {b : Bool} (indexed : Bool) {k : Nat}
    (i x : Nat) (ok : Fin (d+k) → Bool) : Fields d b k → String
  | .result _ => "result index"
  | .child .. => s!"recursive field {i}"
  | .field _ a rest =>
    if Literal.inScope ok a then
      responseProblem indexed (k := k+1) (i+1) (x+1) (Slot.cons true ok) rest
    else if (Mixed.position indexed x ok a).isSome then
      responseProblem indexed (k := k+1) (i+1) (x+1) (Slot.cons false ok) rest
    else s!"field {i}"

-- The user named the original family. Layout-specific label suffixes
-- belong to the elaborated instance, even when reporting a bad field.
private def responseName (name : String) : String := Id.run do
  let chars := name.toUTF8.data.toList.map fun b => Char.ofNat b.toNat
  let (owner,rest) := chars.span fun c => c != '{' && c != '@'
  return String.ofList (owner ++ rest.dropWhile (· != '.'))

-- A layer must use one uniform parameter of an earlier family. Its
-- universe slot comes from the formal declaration, before two levels
-- may have become equal. The other arguments and selector stay fixed.
private def layer (env : Environment d) (carrierLevel : Nat → Nat → Option Nat)
    (boundary : Fin d) (indexed : Bool) (site : Span) (self t : Term (d+n)) :
    Except Error (Mixed.Layer d n) := do
  let invalid := failure .declaration site "expected a direct successor or an earlier response family"
  let some (j,spine) := Dispatch.view (d := d) t [] | throw invalid
  if j.val == boundary.val then
    throw (failure .declaration site "a successor must preserve the receiver parameters")
  let some a := env.library.catalog.find? (fun x => x.family.key.level.val == j.val)
    | throw invalid
  let f := a.family
  unless spine.length == f.arity + f.index.isSome.toNat && spine.all (·.1 == .zero) do
    throw (failure .declaration site "expected a fully applied response family")
  let args := spine.map Prod.snd
  let params := args.take f.arity
  let [carrier] := params.zipIdx.filterMap fun (x,i) => if x == self then some i else none
    | throw (failure .declaration site "use the receiver as exactly one response parameter")
  let some levelSlot := carrierLevel a.id.origin carrier
    | throw (failure .declaration site "the response carrier needs its own level parameter")
  let fixed := params.eraseIdx carrier
  let selector := args[f.arity]?
  unless fixed.all (Literal.inScope (earlier boundary)) &&
      selector.all (Literal.inScope (earlier boundary)) do
    throw (failure .declaration site "other response arguments cannot mention the receiver")
  if (Mixed.header indexed carrier f none).isNone then
    throw (failure .declaration site "invalid carrier or dependency in the response header")
  for c in f.ctors do
    if (Mixed.mark indexed carrier f c).isNone then
      let name := responseName (globalName env.library env.names c.key.level)
      let field := responseProblem indexed 1 (f.arity - 1 - carrier)
        (Mixed.fixedSlot carrier f.arity) c.fields
      throw (failure .declaration site
        s!"unsupported successor occurrence in response constructor '{name}', {field}")
  return ⟨a.id,levelSlot,carrier,fixed,selector⟩

-- Check independence before decomposing arrows. A returned function
-- with no successor is forwarded verbatim, even at an open variable.
private def result (env : Environment d) (carrierLevel : Nat → Nat → Option Nat)
    (boundary : Fin d) (indexed : Bool) {n : Nat} (src : Expr) (self t : Term (d+n)) :
    Except Error (Mixed.Result d indexed n) := do
  if Literal.inScope (earlier boundary) t then return .fixed t
  if let some i := resultIndex self t indexed then
    unless i.before boundary do
      throw (failure .declaration src.site "a successor index cannot mention the receiver")
    return .direct i
  match src,t with
  | .pi _ _ _ a body _, .pi q dom rest =>
    unless Literal.inScope (earlier boundary) dom do
      throw (failure .declaration a.site "a request domain cannot mention the receiver")
    return .request q dom
      (← result env carrierLevel boundary indexed (n := n+1) body self.weaken rest)
  | _,_ => return .layer (← layer env carrierLevel boundary indexed src.site self t)
termination_by structural src

private def observation (env : Environment d) (carrierLevel : Nat → Nat → Option Nat)
    (boundary : Fin d) (indexed : Bool) (ctx : Scope (d+n)) (self current : Term (d+n))
    (k : Key d) (src : Expr) : Except Error (Mixed.Method d indexed n) := do
  let .pi _ none q a body false := src
    | throw (failure .declaration src.site "expected a graded receiver before the result")
  unless q != .zero && (← domain env ctx a) == current do
    throw (failure .declaration a.site "expected this receiver at its declared parameters and current index")
  let t ← domain env ctx body
  return ⟨k,q,← result env carrierLevel boundary indexed body self t⟩

-- Bind the optional erased index in the result. The receiver itself
-- introduces no variable into that scope.
private def method (env : Environment d) (carrierLevel : Nat → Nat → Option Nat)
    (boundary : Fin d) (ctx : Scope (d+n)) (self : Term (d+n))
    (k : Key d) (src : Expr) (ix : Option (Term (d+n))) :
    Except Error (Mixed.Method d ix.isSome (Mixed.depth n ix.isSome)) :=
  match ix with
  | none => observation env carrierLevel boundary false ctx self self k src
  | some ty => do
    let .pi _ x .zero a body false := src
      | throw (failure .declaration src.site "expected an erased index before the receiver")
    unless (← domain env ctx a) == ty do
      throw (failure .declaration a.site "expected the declared receiver index type")
    observation env carrierLevel boundary true (n := n+1) (extend ctx x ty) self.weaken
      (.app .zero self.weaken (.var 0)) k body

private def addReceiver (env : Environment d) (decl : DataDecl) (start height : Nat)
    (id : Mixed.InstanceId) (intros : List (String × Nat))
    (carrierLevel : Nat → Nat → Option Nat) : Except Error (Environment d) := do
  let name := decl.name.text
  let site := decl.name.site
  if decl.ctors.isEmpty then
    throw (failure .declaration site "expected at least one observation")
  let p ← parameters env decl
  let index ← decl.index.mapM fun e => domain env p.ctx e
  let roll := start + 1 + decl.ctors.length
  let mut names := (name,start) :: (name ++ ".roll",roll) :: env.names
  let mut seeds := []
  for ((x,u),i) in intros.zipIdx do
    names := (x,roll+1+i) :: names
    seeds := Mixed.Intro.mk (← key (d := d) site (roll+1+i)) u :: seeds
  let D : Mixed.Receiver d := {
    id, key := ← key site start, arity := p.count, params := p.params, index,
    level := height, methods := [], roll := ← key site roll, intros := seeds.reverse }
  let ctx : Scope (d+p.count) := fun x =>
    if x == name then
      some ((D.key.term, (Mixed.receiverType D).rename fun i => Slot.decl (n := p.count) i.rev),[])
    else p.ctx x
  let mut ms := []
  for ((tok,e),i) in decl.ctors.zipIdx do
    let k ← key (d := d) tok.site (start+1+i)
    let m ← method env carrierLevel D.key.level ctx (Mixed.receiverHead D) k e index
    ms := m :: ms
    names := (name ++ "." ++ tok.text,k.name) :: names
  let receiver := {D with methods := ms.reverse}
  -- Only Core may validate the generated operation types. In particular,
  -- a symbolic layout can be unreachable under its equality assumptions.
  return {env with library := env.library ++ [.codata receiver], names}

def add (env : Environment d) (decl : DataDecl) (start : Nat)
    (owners : List String) (height := 0) (answers : List (String × ElimMode) := [])
    (qualifiedOnly := false) (id : Mixed.InstanceId := ⟨start,[]⟩)
    (intros : List (String × Nat) := [(decl.name.text ++ ".intro",0)])
    (carrierLevel : Nat → Nat → Option Nat := fun _ _ => none) :
    Except Error (Environment d) := do
  let name := decl.name.text
  if (env.names.lookup name).isSome || env.ambiguous.contains name then
    throw (failure .declaration decl.name.site "duplicate family or constructor name")
  if decl.codata then return ← addReceiver env decl start height id intros carrierLevel
  let base ← family env decl start height
  let mut extra := []
  for ((_,mode),i) in answers.zipIdx do
    let k ← key (d := d) decl.name.site (start + decl.width + i)
    extra := (k,mode) :: extra
  let f := {base with additional := base.additional ++ extra.reverse}
  let mut names := (name,start) :: env.names
  let mut ambiguous := env.ambiguous
  let mut visibility := env.visibility
  let inherited := decl.params.map (fun p => some p.1.text)
  for ((tok,e),c) in decl.ctors.zip f.ctors do
    visibility := (c.key.name, inherited ++ e.visibility) :: visibility
    let x := tok.text
    if x == name || owners.contains x then throw (failure .declaration tok.site s!"constructor '{x}' conflicts with family")
    names := (name ++ "." ++ x,c.key.name) :: names
    if qualifiedOnly || ambiguous.contains x then continue
    if (names.lookup x).isSome then
      names := names.filter fun p => p.1 != x
      ambiguous := x :: ambiguous
    else names := (x,c.key.name) :: names
  for ((alias,_),k) in answers.zip extra.reverse do
    names := (alias,k.1.name) :: names
  for r in base.rules do
    let suffix := match r.scrut with
      | .one => ".elim"
      | .many => ".elimW"
      | .zero => ".elim0"
    names := (name ++ suffix,r.key.name) :: names
  let unavailable := if f.singleton then env.unavailable else (name ++ ".elim0") :: env.unavailable
  return {env with library := env.library ++ [.data ⟨id,f⟩], names, ambiguous, unavailable, visibility}

end DataDecl

/-- Elaborate annotated templates without asserting that numeric labels
are concrete levels. Scheme checking supplies the evidence separately. -/
def propose (env : Environment d) (defs : List Equation) :
    Except Error (List (Scheme.Definition d)) := do
  let mut ctx := initial env
  let mut entries := []
  for decl in defs do
    if let some issue := decl.signature.hiddenConflict then throw (.invalid issue)
    let ⟨a,ta,_⟩ ← elaborate env (n := 0) ctx decl.signature none [] [] true
    let _ ← sortLevel decl.signature.site env (n := 0) ta
    let ⟨t,_,_⟩ ← elaborate env (n := 0) ctx decl.body (some a) [] (live := true)
      (goal := some decl.signature) (equationBinders := decl.binderCount)
    entries := Scheme.Definition.mk t a :: entries
    let some name := decl.name.binding | continue
    if (ctx name).isSome || env.ambiguous.contains name then
      throw (failure .scope decl.name.site s!"duplicate name '{name}'")
    let prev := ctx
    ctx := fun x => if x == name then some ((t,a),decl.signature.visibility) else prev x
  return entries.reverse

/-- Explain a failed concrete admission at the offending source field. -/
def admissionError (ds : List DataDecl) (env : Environment d) : Except Error α := do
  for (decl,block) in ds.zip env.library do
    if let .codata D := block then
      for ((x,e),m) in decl.ctors.zip D.methods do
        unless Library.sorted env.library.types m.key.level.rev do
          throw (failure .declaration e.site s!"invalid result in observation '{x.text}'")
      unless Mixed.smallReceiver env.library.catalog env.library.types D do
        throw (failure .declaration decl.name.site "observation types must fit the receiver universe")
    let .data inst := block | continue
    let f := inst.family
    let ctx := f.params.context env.library.types
    unless Library.sorted env.library.types f.key.level.rev do
      let domains := decl.params.map Prod.snd ++ decl.index.toList
      if let some site := DataDecl.headerSite env.library.types domains f.familyType then
        throw (failure .declaration site s!"invalid type or index argument in family header '{decl.name.text}'")
      throw (failure .declaration decl.name.site s!"invalid family type for '{decl.name.text}'")
    for ((x,e),c) in decl.ctors.zip f.ctors do
      let body := f.constructorBody c
      unless decide (Literal.infer ctx body = some (.univ f.universeLevel)) do
        let (site,reason) := DataDecl.fieldProblem ctx (f.head f.key) body f.index.isSome e f.universeLevel
        throw (failure .declaration site s!"{reason} in constructor '{x.text}'"
          (some (decl.name.site,"family declared here")))
  throw (failure .declaration ((ds.head?.map fun d => d.name.site).getD ⟨1,1,1⟩)
    "Core rejected the declaration table")

/-- Check additional signed equations against a previously checked file. -/
def Source.checkBytes (s : Source) (source : ByteArray) :
    Except Error (List (String × Checked s.env.library)) := do
  let defs ← (parseEquations source).mapError Error.invalid
  checkDefinitions s.env (.isTrue s.admitted) s.definitions defs

/-- Check a client with the available declarations and earlier definitions.
Only the new definitions and requests are returned. -/
def Source.client (s : Source) (input : ByteArray) : Except Error Source := do
  let (decls,defs,runs) ← (parseProgram input).mapError Error.invalid
  if let decl :: _ := decls then
    throw (failure .declaration decl.name.site "cannot add data declarations to a loaded table")
  let (defs,runs) ← checkProgram s.env (.isTrue s.admitted) s.definitions defs runs
  return {s with definitions := defs, runs}

/-- Check an elaborated block against earlier checked definitions, retaining
the common admitted table. No run expression is evaluated here. -/
def Source.checkBlock (s : Source) (defs : List Equation) (runs : List Expr) :
    Except Error Source := do
  let (entries,values) ← checkProgram s.env (.isTrue s.admitted) s.definitions defs runs
  return {s with definitions := s.definitions ++ entries, runs := values}

end Linea.Surface
