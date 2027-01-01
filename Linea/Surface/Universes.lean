import Linea.Surface.Bindings

/-! Check every quantified declaration at arbitrary levels, including
unreferenced declarations. Then admit and check the concrete client by
the usual Core path. The parsed source to layout translation is tested. -/
namespace Linea.Surface.Universes
open Core Core.Scheme Core.Mixed.Spec

structure Uniform where
  name : String
  /-- For codata, the last variable is the independent seed level.
  It is supplied only on intro, never on the receiver type. -/
  arity : Nat
  plan : Plan arity
  certified : ∀ ρ, (plan.run ρ).Certified ρ

theorem Uniform.valid (u : Uniform) (ρ : Val u.arity) : (u.plan.emit ρ).valid :=
  (u.certified ρ).valid

structure CheckedFile where
  schemes : List Uniform
  source : Source

def unpaid {p : Nat} : Plan p → Bool
  | .pure b => b.defs.any fun e => !Usage.check (n := 0) b.ds.signature e.term Budget.empty
  | .branch _ _ l r => unpaid l || unpaid r

-- Retry only to classify a failed comparison. Treat an unfinished beta
-- search as inconclusive. This predicate never admits a definition.
def unfinished {p : Nat} (fuel : Nat) : Plan p → Bool
  | .branch _ _ l r => unfinished fuel l || unfinished fuel r
  | .pure b => b.defs.any fun e => Id.run do
    if checkDef b.labels b.ds fuel e then return false
    let possible := fun {n} (x y : Scheme.Expr p n) =>
      let a := x.reduce fuel
      let z := y.reduce fuel
      a.eq z || !a.eq a.pass || !z.eq z.pass
    let infer := Scheme.Expr.inferWith (@possible) (fun i => Scheme.Expr.read b.labels (b.ds.types i))
    let some (.univ _) := infer (Scheme.Expr.read b.labels e.type) | return false
    let some t := infer (Scheme.Expr.read b.labels e.term) | return false
    return possible t (Scheme.Expr.read b.labels e.type)

private def validateBlocks {p : Nat} (blocks : List (Block p)) (d : Decl)
    (fuel splitLimit : Nat) : Except Error Uniform := do
  -- Enumerating partitions can grow much faster than the input.
  let levels := comparisons blocks
  let uncertain := levels.filter fun u =>
    levels.any fun v => !u.equal v && !apart [] u v
  if uncertain.length > splitLimit then throw (.levelLimit d.name.site)
  let plan ← layouts blocks fuel (classes levels)
  if h : plan.check fuel [] = true then
    return ⟨d.name.text,p,plan,Plan.certify h⟩
  if unpaid plan then
    throw (failure .usage d.name.site s!"invalid demand in scheme '{d.name.text}'")
  if unfinished fuel plan then throw (.exhausted d.name.site)
  if d.kind == .family then
    throw (failure .declaration d.name.site
      s!"cannot establish universe bounds and formation for every instance of '{d.name.text}'")
  throw (failure .typing d.name.site
    s!"cannot establish the type of '{d.name.text}' for all levels with symbolic conversion")

def validate (ds : List Decl) (d : Decl) (fuel splitLimit : Nat) : Except Error Uniform := do
  if d.codata then
    let seed : Level (d.vars.length + 1) := .var ⟨d.vars.length, Nat.lt_succ_self _⟩
    let blocks ← expand ds (codataRoots ds d) (some (d.id, seed))
    return ← validateBlocks blocks d fuel splitLimit
  validateBlocks (← expand ds (roots ds d)) d fuel splitLimit

/-- Validate unused schemes too. An immutable prefix retains its certificates. -/
private def certify (ds : List Decl) (start fuel splitLimit : Nat) :
    Except Error (List Uniform) := do
  let mut schemes := []
  for d in ds.drop start do
    if d.codata || !d.vars.isEmpty then
      schemes := (← validate ds d fuel splitLimit) :: schemes
  return schemes.reverse

private def concrete (ds : List Decl) (fuel : Nat) (start := 0)
    (prior : Option Source := none) : Except Error Source := do
  let seeds := ds.filterMap fun d =>
    if d.prelude || d.vars.isEmpty then some (d.zeroRequest (p := 0)) else none
  let blocks ← expand ds seeds
  let a := allocate blocks {}
  -- Reuse the admitted table only after resolving the complete namespace.
  -- Even an unused family can reserve a name or disambiguate a constructor.
  if let some base := prior then
    if a.levels.all (·.base == 0) &&
        a.blocks.all (fun b => if b.decl.id < start then b.key.levels.all (·.base == 0)
          else b.decl.kind != .family) then
      let client ← a.program start
      let s ← base.checkBlock client.defs client.runs
      return {s with definitions := s.definitions.drop base.definitions.length}
  let prog ← a.program
  let env ← prog.environment a fuel
  if h : env.library.admit = true then
    let families := prog.data.map fun d => d.decl.name.text
    let base : Source := ⟨prog.size,env,h,families,[],[]⟩
    let src ← base.checkBlock prog.defs prog.runs
    if start == 0 then return src
    -- Count all imported instances before returning the client definitions.
    let n := a.blocks.countP fun b =>
      b.decl.id < start && b.decl.kind == .equation && b.decl.name.binding.isSome
    return {src with definitions := src.definitions.drop n}
  admissionError (prog.data.map (·.decl)) env

def checkDecls (ds : List Decl) (fuel := 128) (splitLimit := 7) : Except Error CheckedFile := do
  return ⟨← certify ds 0 fuel splitLimit, ← concrete ds fuel⟩

def load (input : ByteArray) (fuel := 128) (prior : List Decl := [])
    (splitLimit := 7) : Except Error CheckedFile := do
  checkDecls (← declarations input prior) fuel splitLimit

structure Prefix where
  private mk ::
  decls : List Decl
  file : CheckedFile

def checkedPrefix (ds : List Decl) : Except Error Prefix := do
  return ⟨ds,← checkDecls ds⟩

def Prefix.extend (prior : Prefix) (client : List Decl) (fuel := 128)
    (splitLimit := 7) : Except Error CheckedFile := do
  let ds := prior.decls ++ client
  let start := prior.decls.length
  return ⟨← certify ds start fuel splitLimit, ← concrete ds fuel⟩

def Prefix.clientBlocks (prior : Prefix) (blocks : List (List Row)) : Except Error CheckedFile := do
  let ds ← declarationsOfBlocks blocks prior.decls
  let start := prior.decls.length
  let base := if prior.decls.all (·.prelude) then some prior.file.source else none
  return ⟨← certify ds start 128 7, ← concrete ds 128 start base⟩

def Prefix.client (prior : Prefix) (input : ByteArray) : Except Error CheckedFile := do
  prior.clientBlocks (← (UniverseSyntax.blocks input).mapError Error.invalid)

end Linea.Surface.Universes
