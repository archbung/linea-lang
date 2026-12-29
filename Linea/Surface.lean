import Linea.Surface.Parser
import Linea.Core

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

inductive Error where
  | invalid (message : String)
  | exhausted
  deriving DecidableEq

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

private def normal (env : Environment d) (a : Term (d+n)) : Except Error (Term (d+n)) := do
  let some r := Checker.search env.library a env.fuel | throw .exhausted
  return r.val

private def sortLevel (env : Environment d) (a : Term (d+n)) : Except Error Nat := do
  let .univ i ← normal env a | throw (.invalid "expected a type")
  return i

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
  | .sort => return (.univ 0, .univ 1)
  | .name x =>
    let some p := ctx x | throw (.invalid s!"unknown name '{x}'")
    return p
  | .pi x q domain body =>
    let (a,ta) ← elaborate env ctx domain none []
    let i ← sortLevel env ta
    let (b,tb) ← elaborate env (n := n+1) (extend ctx x a) body none []
    let j ← sortLevel env (n := n+1) tb
    return (.pi q a b, .univ (max i j))
  | .lam x written annotation body =>
    let (grade, hint, result) ← match pending, expected with
      | [], some ty => do
        let .pi q a b ← normal env ty | throw (.invalid s!"expected a function for '{x}'")
        pure (some q, some a, some b)
      | _, _ => pure (none, pending.head?.join, expected.map Term.weaken)
    if let (some q, some r) := (written, grade) then
      unless q == r do throw (.invalid s!"grade conflicts with signature for '{x}'")
    let a ← match annotation, hint with
      | some domain, _ => do
        let (a,ta) ← elaborate env ctx domain none []
        let _ ← sortLevel env ta
        pure a
      | none, some a => pure a
      | none, none => throw (.invalid s!"missing domain for '{x}'")
    let (b,tb) ← elaborate env (n := n+1) (extend ctx (some x) a) body result
      (pending.drop 1 |>.map (Option.map Term.weaken))
    let some q := written <|> grade <|> demand env.library.signature (n := n) b
      | throw (.invalid s!"cannot infer demand for '{x}'")
    return (.lam q a b, .pi q a tb)
  | .app f arg =>
    let supplied ← if needsDomain f 0 then do
        pure (some (← elaborate env ctx arg none []))
      else pure none
    let (fn,ty) ← elaborate env ctx f expected (supplied.map Prod.snd :: pending)
    let .pi q a b ← normal env ty | throw (.invalid "expected a function in application")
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
    let _ ← sortLevel env (n := 0) ta
    pure a
  let (t,inferred) ← elaborate env (n := 0) ctx body expected []
  let a := expected.getD inferred
  match Checker.tryCheck env.library env.fuel .empty t a Budget.empty with
  | none => throw .exhausted
  | some (.isFalse _) => throw (.invalid "Core rejected the type or usage")
  | some (.isTrue h) => return ⟨t,a,h⟩

/-- Check one expression, optionally against a written signature. -/
def check (env : Environment d) (source : String) (signature : Option String := none) :
    Except Error (Checked env.library) := do
  let body ← (parse source).mapError Error.invalid
  let ty ← (signature.mapM parse).mapError Error.invalid
  verify env (initial env) body ty

/-- Signed, nonrecursive definitions in source order. References to earlier
definitions expand to their checked closed terms. -/
def checkFileBytes (env : Environment d) (source : ByteArray) :
    Except Error (List (String × Checked env.library)) := do
  let defs ← (parseFileBytes source).mapError Error.invalid
  let mut ctx := initial env
  let mut entries := []
  for decl in defs do
    if (ctx decl.name).isSome then throw (.invalid s!"duplicate name '{decl.name}'")
    let checked ← (verify env ctx decl.body (some decl.signature)).mapError fun
      | .invalid msg => .invalid s!"{decl.name}: {msg}"
      | .exhausted => .exhausted
    entries := (decl.name, checked) :: entries
    let prev := ctx
    ctx := fun x => if x == decl.name then some (checked.term,checked.type) else prev x
  return entries.reverse

def checkFile (env : Environment d) (source : String) := checkFileBytes env source.toUTF8

end Linea.Surface
