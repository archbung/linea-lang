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
  if uncertain.length > splitLimit then throw (.exhausted d.name.site)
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

def load (input : ByteArray) (fuel := 128) (prior : List Decl := [])
    (splitLimit := 7) : Except Error CheckedFile := do
  let ds ← declarations input prior
  let mut schemes := []
  let mut seeds : List (Request 0) := []
  for d in ds do
    if d.vars.isEmpty then seeds := ⟨d.id,[]⟩ :: seeds
    -- Even an unused monomorphic receiver must accept arbitrary seed levels.
    if d.codata || !d.vars.isEmpty then
      schemes := (← validate ds d fuel splitLimit) :: schemes
  let blocks ← expand ds seeds.reverse
  let a := allocate blocks {}
  let prog ← a.program
  let env ← prog.environment a fuel
  if h : env.library.admit = true then
    let families := prog.data.map fun d => d.decl.name.text
    let base : Source := ⟨prog.size,env,h,families,[],[]⟩
    return ⟨schemes.reverse,← base.checkBlock prog.defs prog.runs⟩
  throw (failure .declaration ((ds.head?.map fun d => d.name.site).getD default)
    "Core rejected the concrete declaration table")

end Linea.Surface.Universes
