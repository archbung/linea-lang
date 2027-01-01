import Linea.Surface.Explain

/-! Align arguments with the declared telescope and infer erased slots
from independently known types. No metavariables enter Core. -/
namespace Linea.Surface
open Core

local instance : BEq String := ⟨fun a b => decide (a = b)⟩

variable {d n k : Nat}

/-- Resolve source names to external declaration names, independently of slot order. -/
structure Environment (d : Nat) where
  library : Library d
  names : List (String × Nat) := []
  fuel : Nat := 128
  ambiguous : List String := []
  unavailable : List String := []
  /-- Constructor labels by external key. A visible slot has no label. -/
  visibility : List (Nat × List (Option String)) := []
  /-- Internal names for explicit universe annotations in a template. -/
  sorts : List (String × Nat) := []
  universeSucc : Nat → Nat := Nat.succ
  universeMax : Nat → Nat → Nat := max

def normal (site : Span) (env : Environment d) (a : Term (d+n)) : Except Error (Term (d+n)) := do
  let some r := Checker.search env.library a env.fuel | throw (.exhausted site)
  return r.val

namespace Arguments

/-- Keep the source spine aligned with the generated applications for
type and usage diagnostics. An inserted argument has the call's span. -/
structure Expansion (k : Nat) where
  term : Term k
  type : Term k
  source : Expr

/-- The callback closes over the caller's scope, including any shadowing.
It can synthesize a type or check the expression with a given domain. -/
structure Written (k : Nat) where
  site : Span
  braced : Bool
  label : Option Token
  placeholder : Bool
  read : Option (Term k) → Except Error (Expansion k)

/-- The same argument can report a stronger usage error once its slot
is known to be live. Neither reader changes the elaborated term. -/
structure Graded (k : Nat) extends Written k where
  readLive : Option (Term k) → Except Error (Expansion k)

private def Graded.atGrade (arg : Graded k) (q : Grade) :=
  if q == .zero then arg.read else arg.readLive

private inductive Item (k : Nat) where
  | infer (site : Span) (name : String)
  | given (arg : Graded k)

private def visible (a : Graded k) : Except Error (Item k) := do
  if let some label := a.label then
    throw (failure .typing label.site s!"unexpected hidden argument '{label.text}' here")
  if a.braced then throw (failure .typing a.site "no hidden argument here")
  if a.placeholder then throw (failure .scope a.site "'_' cannot be used as an expression")
  return .given a

-- Emit one item per consumed binder. Labels can skip only hidden slots.
-- A placeholder keeps its own site. An omission uses the call head.
private def align (head : Span) (slots : List (Option String)) (args : List (Graded k)) :
    Except Error (List (Item k)) := do
  let mut remaining := args
  let mut reversed := []
  for slot in slots do
    match slot, remaining with
    | none, [] => break
    | none, arg :: tail =>
      reversed := (← visible arg) :: reversed
      remaining := tail
    | some label, _ =>
      if let arg :: tail := remaining then
        if arg.braced && (arg.label.map Token.text).getD label == label then
          reversed := (if arg.placeholder then .infer arg.site label else .given arg) :: reversed
          remaining := tail
          continue
      reversed := .infer head label :: reversed
  return reversed.reverse ++ (← remaining.mapM visible)

private structure Candidate (k : Nat) where
  value : Term k
  input : Option Span -- none means the expected result

private def Candidate.origin (candidate : Candidate k) : String :=
  match candidate.input with
  | some s => s!"input at {s.line}:{s.column}"
  | none => "expected result"

-- A failed speculative read matters only if its slot has no other evidence.
private abbrev Hints (k : Nat) := List (Nat × Except Diagnostic (Candidate k))

-- Compare only a variable itself or immediate arguments of the same
-- declared family. A variable under Succ or append is never a clue.
-- The extra binders in the pattern are *only* used to identify slots.
-- Every candidate already lives in the caller's scope.
private def inspect (env : Environment d) (site : Span) (pat : Term (d+k))
    (depth : Nat) (missing : List Nat) (input : Option Span)
    : Option (List Nat × (Term (d+n) → Except Error (Hints (d+n)))) := do
  let slot := fun (t : Term (d+k)) => do
    let .var i := t | none
    guard (i.val < depth)
    let j := depth - 1 - i.val
    guard (missing.contains j)
    some j
  if let some j := slot pat then return ([j], fun actual => pure [(j,.ok ⟨actual,input⟩)])
  let (f,ps) ← Dispatch.view (d := d) pat []
  let matchesHead := fun (key : Key d) (arity : Nat) (indexed : Bool) =>
    key.level.val == f.val && ps.length == arity + indexed.toNat
  guard (env.library.any fun
    | .data a => matchesHead a.family.key a.family.arity a.family.index.isSome
    | .codata r => matchesHead r.key r.arity r.index.isSome)
  let keys := ps.map (fun p => slot p.2)
  guard (keys.any Option.isSome)
  return (keys.filterMap id, fun ty => do
    let sameHead := (Dispatch.view (d := d) ty []).any fun (g,_) => f.val == g.val
    let actual ← if sameHead then pure ty else normal site env ty
    let some (g,xs) := Dispatch.view (d := d) actual [] | return []
    unless f.val == g.val && ps.length == xs.length do return []
    return (keys.zip xs).filterMap fun (j,_,v) => j.map (·,.ok ⟨v,input⟩))

-- Walk the *uninstantiated* telescope. Substitution or reduction here
-- could accidentally turn a computed index into a matching variable.
private def collect {k : Nat} (env : Environment d) (site : Span) (depth : Nat) (missing : List Nat)
    (telescope : Term (d+k)) (items : List (Item (d+n))) (expected : Option (Term (d+n))) :
    Except Error (Hints (d+n) × List (Item (d+n))) := do
  match items with
  | [] =>
    let some target := expected | return ([],[])
    let some (_,extract) := inspect (n := n) env site telescope depth missing none | return ([],[])
    return (← extract target,[])
  | arg :: rest =>
    let .pi q domain codomain := telescope | return ([],items)
    -- Visit the result first, then prepend input evidence in source order.
    let (laterHints,laterItems) ←
      collect (k := k+1) env site (depth+1) missing codomain rest expected
    let .given written := arg | return (laterHints,arg :: laterItems)
    let some (slots,extract) :=
        inspect (n := n) env written.site domain depth missing (some written.site)
      | return (laterHints,arg :: laterItems)
    match written.atGrade q none with
    | .error (.invalid problem) =>
      -- A lambda or nested call may still need an expected domain.
      -- Name resolution and grammar errors are independent of it.
      if problem.category = .typing then
        return (slots.map (·,.error problem) ++ laterHints,arg :: laterItems)
      throw (.invalid problem)
    | .error (.exhausted s) => throw (.exhausted s)
    | .ok inferred =>
      let hints ← extract inferred.type
      -- Reuse independently synthesized inputs during expansion.
      let cached := {written with read := fun _ => pure inferred, readLive := fun _ => pure inferred}
      return (hints ++ laterHints, .given cached :: laterItems)
termination_by items.length

-- Match the resolved constructor and the repeated endpoint in its type.
-- A local or a constructor in another family can also be called Refl.
private def reflexivity (env : Environment d) (fn ty : Term (d+n)) : Bool := Id.run do
  let some (ctor,[]) := Dispatch.view (d := d) fn [] | return false
  let some key := env.names.lookup "Id.Refl" | return false
  unless (env.library.resolve key).any (fun i => i.val == ctor.val) do return false
  let .pi .zero (.univ 0) (.pi .zero (.var a) result) := ty | return false
  let some (family,[(.zero,.var t),(.zero,.var x),(.zero,.var y)]) :=
    Dispatch.view (d := d) (n := n+2) result [] | return false
  let some idKey := env.names.lookup "Id" | return false
  return (env.library.resolve idKey).any (fun i => i.val == family.val) && a.val == 0 && t.val == 1 &&
    x.val == 0 && y.val == 0

-- Candidates must agree. Insert the first in its original form.
-- Report a speculative failure only when this slot has no candidate.
private def solution (env : Environment d) (site : Span) (name : String) (position : Nat)
    (hints : Hints (d+n)) (reflHead : Option Span) (equation : Option (String × String)) : Except Error (Term (d+n)) := do
  let override := if name == "_" then "{value}" else "{" ++ name ++ " = value}"
  let relevant := hints.filterMap fun (slot,evidence) => if position == slot then some evidence else none
  let candidates := relevant.filterMap Except.toOption
  let first :: more := candidates | do
    if let .error problem :: _ := relevant then throw (.invalid problem)
    throw (failure .typing site s!"cannot infer '{name}', supply {override}")
  for other in more do
    if first.value == other.value then continue
    let left ← normal site env first.value
    let right ← normal site env other.value
    if left != right then
      let showValue := showTerm (globalName env.library env.names) (n := n) []
      if first.input.isNone && other.input.isNone then
        if let some head := reflHead then
          let (lhs,rhs) := equation.getD (showValue left,showValue right)
          throw (failure .typing head
            s!"Refl cannot establish this equality by computation: {lhs} and {rhs} reduce to different forms")
      throw (failure .typing site (s!"conflicting evidence for '{name}' from " ++
        s!"{first.origin} ({showValue left}) and {other.origin} ({showValue right})"))
  return first.value

/-- Align the whole call, collect evidence only for omitted slots, then
instantiate left to right. Each step extends the source and Core trees together. -/
def applyGraded (env : Environment d) (tok : Token) (fn ty : Term (d+n))
    (slots : List (Option String)) (args : List (Graded (d+n))) (expected : Option (Term (d+n)))
    (writtenGoal : Option (String × String) := none) :
    Except Error (Expansion (d+n)) := do
  let head := tok.site
  let items ← align head slots args
  let missing := items.zipIdx.filterMap fun (item,position) => match item with
    | .infer .. => some position
    | .given _ => none
  let (hints,prepared) ← if missing.isEmpty then pure ([],items)
    else collect env head 0 missing ty items expected
  let mut source := Expr.name tok
  let mut applied := fn
  let mut result := ty
  for (item,position) in prepared.zipIdx do
    let actual ← normal head env result
    let .pi q domain codomain := actual | do
      let found := showTerm (globalName env.library env.names) [] actual
      throw (failure .typing head s!"expected a function, found {found}")
    let (argument,argumentSource) ← match item with
      | .given arg => do
        -- Retry any speculative typing failure with the instantiated domain.
        let expanded ← arg.atGrade q (some domain)
        pure (expanded.term,expanded.source)
      | .infer site name => do
        unless q == .zero do throw (failure .typing site "expected an erased binder")
        let reflHead := if position == 1 && reflexivity env fn ty then some head else none
        pure (← solution env site name position hints reflHead writtenGoal,Expr.omitted site)
    source := .app source argumentSource
    applied := .app q applied argument
    result := codomain.instantiate argument
  return ⟨applied,result,source⟩

def apply (env : Environment d) (tok : Token) (fn ty : Term (d+n))
    (slots : List (Option String)) (args : List (Written (d+n))) (expected : Option (Term (d+n))) :
    Except Error (Expansion (d+n)) :=
  applyGraded env tok fn ty slots (args.map fun arg => ⟨arg,arg.read⟩) expected

end Arguments
end Linea.Surface
