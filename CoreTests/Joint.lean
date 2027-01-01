import CoreTests.Reify
import CoreTests.Semantics
import CoreTests.Mirror
import CoreTests.Choice
import Linea.Core.Mixed.Joint
import CoreTests.Mixed.Runtime

/-! Recheck the elaborated programs as literal Core syntax. The guards
test source correspondence. The kernel checks the judgments independently
of the frontend, including the budgets of the open bodies. -/
namespace Tests.Clients
open Linea.Core Linea.Core.Mixed.Checker Tests.Prelude
open SemanticTests.Observations.Prelude (table admitted globalAt)
local instance : BEq String := ⟨fun a b => decide (a = b)⟩

-- Existing clients can still unpack a judgment as the original conjunction.
example {d n : Nat} {ds : Library d} {l : Locals d n} {t a : Term (d+n)} {u : Budget n} :
    Judgment ds l t a u ↔
      Mixed.admit ds = true ∧ l.Valid (Mixed.signature ds) (Mixed.Conv (Mixed.program ds)) ∧
      HasType d (Mixed.Conv (Mixed.program ds)) (l.context (Mixed.signature ds)) t a ∧
      Usage.Demand (Mixed.signature ds) t u :=
  Iff.rfl

def entry (s : Linea.Surface.Source) (name : String) : Option (Term width × Term width) := do
  let e ← s.definitions.lookup name
  if h : s.size = width then return (h ▸ e.term, h ▸ e.type)
  none

-- Import terms and signatures only. No proof or checker result is quoted.
open Lean Elab Command in
run_cmd do
  for (source,names) in [(Linea.Library.preludeFile,["foldNat"]),
      (Linea.Library.check Choice.source,["direct","late","same"]),
      (Linea.Library.check Mirror.source,["involution","checkedMirror"])] do
    let .ok s := source | throwError "failed to load client"
    for name in names do
      let some (term,type) := entry s name | throwError "missing {name}"
      for (label,t) in [(name,term),(name ++ "Type",type)] do
        let decl := (← getCurrNamespace) ++ Name.mkSimple label
        liftCoreM <| addAndCompile <| Tests.Reify.defineTerm decl t

-- Compare syntax before reduction, including annotations and types.
def matchesSource : Bool := Id.run do
  let .ok f := Linea.Library.preludeFile | return false
  let .ok c := Linea.Library.check Choice.source | return false
  let .ok m := Linea.Library.check Mirror.source | return false
  return entry f "foldNat" == some (foldNat,foldNatType) &&
    entry c "direct" == some (direct,directType) &&
    entry c "late" == some (late,lateType) &&
    entry c "same" == some (same,sameType) &&
    entry m "involution" == some (involution,involutionType) &&
    entry m "checkedMirror" == some (checkedMirror,checkedMirrorType)

#guard matchesSource

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

private theorem replay {n} {l : Locals width n} {t a : T n} {u : Budget n}
    (ok : verdict (tryCheck table 128 l t a u) = .accepted) : Joint table l t a u :=
  Mixed.Joint.checked (accepted ok)

namespace Seed
def stepType : T 2 :=
  .pi .zero (globalAt 13) (.pi .one (.var 2) (.var 3))

def locals : Locals width 4 :=
  .push (.push (.push (.push .empty (.univ 0)) (.var 0)) stepType) (globalAt 13)

def budget (seed : Grade) : Budget 4 :=
  Budget.extend .one (Budget.extend .many (Budget.extend seed (Budget.empty (n := 1))))

def body : T 4 :=
  match foldNat with
  | .lam .zero _ (.lam .one _ (.lam .many _ (.lam .one _ x))) => x
  | _ => .univ 0

def directBase : T 4 :=
  .app .one (.app .many (.app .many
    (.app .zero (globalAt 16) (.lam .zero (globalAt 13) (.var 4))) (.var 2)) (.var 1)) (.var 0)

/-- The derived fold supplies the seed after recursion. The direct
base instead puts the seed in a reusable method. -/
theorem linear :
    Joint table .empty foldNat foldNatType Budget.empty ∧
    Joint table locals body (.var 3) (budget .one) ∧
    Joint table locals directBase (.var 3) (budget .many) ∧
    ¬ Judgment table locals directBase (.var 3) (budget .one) :=
  ⟨replay (by decide +kernel),replay (by decide +kernel),replay (by decide +kernel),
    rejected (r := tryCheck table 128 locals directBase (.var 3) (budget .one))
      (by decide +kernel)⟩

end Seed

namespace OpenChoice

def close (body : T 4) : Term width :=
  .lam .one (Choice.bit (n := 0)) (.lam .one (Choice.endo (n := 1))
    (.lam .one (Choice.endo (n := 2)) (.lam .one (Choice.bit (n := 3)) body)))

def witness : T 4 :=
  match same with
  | .lam .zero _ (.lam .zero _ (.lam .zero _ (.lam .one _ x))) => x
  | _ => .univ 0

def claim : T 4 :=
  .app .zero (.app .zero (.app .zero (globalAt 22) Choice.bit) Choice.direct) Choice.late

/-- The endpoints are the two open source bodies. Only the bit is live
in the case split proving their equality beyond conversion. -/
theorem joint :
    direct = close Choice.direct ∧ late = close Choice.late ∧
    ¬ Mixed.Conv (Mixed.program table) Choice.direct Choice.late ∧
    Joint table Choice.locals Choice.direct Choice.bit (fun _ => .one) ∧
    Joint table Choice.locals Choice.late Choice.bit (fun _ => .one) ∧
    Joint table Choice.locals witness claim (Budget.single 0) :=
  ⟨by decide +kernel,by decide +kernel,Choice.beyondConversion (Mixed.loaded admitted),
    replay (by decide +kernel),replay (by decide +kernel),replay (by decide +kernel)⟩

end OpenChoice

/-- Both abstract over the type, index and tree. The second consumes
the tree once and returns the result with its internal evidence. -/
theorem mirror :
    Joint table .empty involution involutionType Budget.empty ∧
    Joint table .empty checkedMirror checkedMirrorType Budget.empty :=
  ⟨replay (by decide +kernel),replay (by decide +kernel)⟩

namespace OpenMirror
def tree : T 2 := .app .zero (.app .zero (globalAt 46) (.var 1)) (.var 0)

def locals : Locals width 3 :=
  .push (.push (.push .empty (.univ 0)) (globalAt 13)) tree

def body (t : Term width) : T 3 :=
  match t with
  | .lam .zero _ (.lam .zero _ (.lam _ _ b)) => b
  | _ => .univ 0

def result (a : Term width) : T 3 :=
  match a with
  | .pi .zero _ (.pi .zero _ (.pi _ _ b)) => b
  | _ => .univ 0

-- Expose the paid body of a completed source abstraction. The expected
-- product can come from conversion, so recover its codomain first.
private theorem openLam {d n} {ds : Library d} {l : Locals d n}
    {a : Term (d+n)} {b t : Term (d+(n+1))} {u : Budget n} {q}
    (h : Joint ds l (.lam q a t) (.pi q a b) u) :
    Joint ds (.push l a) t b (Budget.extend q u) := by
  obtain ⟨ok,v,ty,pay⟩ := h.original
  have load := Mixed.loaded ok
  obtain ⟨_,_,ha,ht,eq⟩ := Mixed.Typed.lam_inv ty
  obtain ⟨_,valid⟩ := Mixed.Typed.regular ty (Mixed.Ready.ofValid v load).valid
  obtain ⟨_,_,_,hb⟩ := Mixed.Typed.pi_inv valid
  rw [Usage.Demand,Usage.scan] at pay
  exact Mixed.Joint.checked ⟨ok,⟨v,_,ha⟩,.conv ht hb (eq.pi_inj (Mixed.disjoint load)).2.2,
    Usage.Paid.unbind pay⟩

private theorem openTree {q} {t a : T 3}
    (h : Joint table .empty
      (.lam .zero (.univ 0) (.lam .zero (globalAt (n := 1) 13) (.lam q tree t)))
      (.pi .zero (.univ 0) (.pi .zero (globalAt (n := 1) 13) (.pi q tree a))) Budget.empty) :
    Joint table locals t a (Budget.extend q (Budget.extend .zero (Budget.extend .zero Budget.empty))) :=
  openLam (openLam (openLam h))

/-- With unknown element type, depth and tree the proof is erased.
The result with evidence uses just the tree. -/
theorem joint :
    Joint table locals (body involution) (result involutionType) Budget.empty ∧
    Joint table locals (body checkedMirror) (result checkedMirrorType) (Budget.single 0) := by
  have first := openTree (q := .zero) (t := body involution) (a := result involutionType) mirror.1
  have second := openTree (q := .one) (t := body checkedMirror) (a := result checkedMirrorType) mirror.2
  have empty : Budget.extend .zero (Budget.extend .zero (Budget.extend .zero Budget.empty)) =
      (Budget.empty : Budget 3) := by funext i; revert i; decide
  have single : Budget.extend .one (Budget.extend .zero (Budget.extend .zero Budget.empty)) =
      (Budget.single 0 : Budget 3) := by funext i; revert i; decide
  exact ⟨empty ▸ first,single ▸ second⟩

end OpenMirror

end Tests.Clients

namespace Linea.Core.Mixed.RuntimeTests
open Mixed.Checker Mixed.Runtime
open PairTests (U)

-- The chosen method returns a callback capturing the one live slot.
-- Keep the exact open function across the step, then close the slot.
example :
    Joint ds one (callback U (.var 0)) (pending U) live ∧
    Joint ds .empty (callback U star) (pending U) Budget.empty := by
  have callOk : Judgment ds one (call 12 U (.var 0)) (pending U) live := by
    apply accepted (r := tryCheck ds 4 one (call 12 U (.var 0)) (pending U) live)
    decide +kernel
  have step : Step (program ds) (n := 1) (call 12 U (.var 0)) (callback U (.var 0)) :=
    .root (by decide +kernel)
  have selected := (Mixed.Joint.checked callOk).preserve (.snoc .nil step)
  have closeOk : Closing ds one live store := by
    apply Closing.ofLocals
    · intro i
      cases i using Fin.cases with
      | zero => exact .var
      | succ j => exact Fin.elim0 j
    · exact fun _ _ => rfl
  exact ⟨selected, selected.subst (r := .empty) (M := closingMatrix 1) trivial
    (Subst.preserves_ofLocals _ _) closeOk.typed closeOk.paid⟩

end Linea.Core.Mixed.RuntimeTests
