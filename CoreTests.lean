import CoreTests.PreludeLevels
import CoreTests.DefaultLevels
import CoreTests.ModuleLevels
import CoreTests.Mixed.Pulls
import CoreTests.ExplicitSurface
import CoreTests.CodataDiagnostics
import CoreTests.Codata
import CoreTests.CodataLevels
import CoreTests.ExplicitLibrary
import CoreTests.Deploy
import CoreTests.Mixed.Indexed
import CoreTests.Mixed.Layers
import CoreTests.Mixed.Pair
import CoreTests.Mixed.PairAction
import CoreTests.Mixed.IndexedAction
import CoreTests.Mixed.LayerAction
import Linea.Core.Mixed.Reach
import CoreTests.Mixed.PairSteps
import CoreTests.Mixed.LayerSteps
import CoreTests.Mixed.IndexedSteps
import CoreTests.Mixed.Normalization
import CoreTests.Mixed.Decisions
import CoreTests.Mixed.Schemes
import CoreTests.Mixed.SchemeMap
import Linea.Core.Mixed.ErasedJoin
import CoreTests.Mixed.Erased
import CoreTests.Mixed.RuntimeScripts
import Linea.Core.Mixed.RuntimeSpine
import Linea.Core.Mixed.RuntimeJoin
import Linea.Core.Mixed.Resumption
import CoreTests.Mixed.MarkedDirect
import CoreTests.Mixed.MarkedLayers
import CoreTests.Mixed.MarkedAction
import CoreTests.Mixed.Real
import CoreTests.Mixed.Resources
import CoreTests.Mixed.Preservation
import Linea.Core.Mixed.Graph
import CoreTests.Mixed.MapGraph
import CoreTests.Mixed.Demand
import CoreTests.RowReference
import CoreTests.RowScopes
import CoreTests.RowDispatch
import CoreTests.RowTable
import CoreTests.RowMutations
import CoreTests.RowDecision
import CoreTests.RowLibrary
import CoreTests.RowTraversal
import CoreTests.Levels
import CoreTests.Schemes
import CoreTests.Universes
import CoreTests.Modules
import Linea.Console
import Linea.Console.Examples
import CoreTests.Implicit
import CoreTests.Cases
import CoreTests.Run
import CoreTests.RuntimeExecution
import CoreTests.Reads
import CoreTests.Transport
import CoreTests.Execution
import CoreTests.Agreement
import CoreTests.Numerals
import CoreTests.Total
import CoreTests.Normalization
import CoreTests.Reducibility
import CoreTests.PartialEliminator
import CoreTests.Diagnostics
import CoreTests.FoldNat
import CoreTests.Choice
import CoreTests.Mirror
import CoreTests.SortingIntegration
import CoreTests.Sorting.Stability
import CoreTests.Joint
import CoreTests.DistinctIota
import CoreTests.LiteralSoundness
import CoreTests.PreludeEquations
import CoreTests.PreludeConversion
import CoreTests.Data
import CoreTests.Generate
import CoreTests.BoundedCodes
import CoreTests.Unrestricted
import CoreTests.MotiveLevels
import CoreTests.Shared
import CoreTests.Surface
import CoreTests.Checker
import CoreTests.Certificate
import Linea.Core
import CoreTests.Conversion
import CoreTests.LiteralStrengthening
import CoreTests.Semantics

/-! # Finding the application proofs

* Choice.lean separates two open Core terms in `Tests.Choice.beyondConversion`.
  The later `checks` guard compares them with the Linea definitions.
* Sorting/Computation.lean proves `Tests.Sorting.Code.computes` from open
  equations. SortingIntegration.lean specializes the full specification
  to the quoted program in `Tests.Sorting.Source.complete`.
* SortingSource.lean checks the link to the file. SortingTraces.lean
  proves finite premises. Sorting.lean exercises concrete inputs.

The checks below cover branch demands, substitution and small hand-built terms. -/
namespace Tests
open Linea.Core

private def expected : Grade → Grade → Grade → Bool
  | .zero, .zero, .zero => true
  | .one, .one, .one => true
  | _, _, .many => true
  | _, _, _ => false

theorem branch_table (a b limit : Grade) :
    decide (Grade.join a b ≤ limit) = expected a b limit := by
  cases a <;> cases b <;> cases limit <;> rfl

#guard decide (Grade.join .one .one ≤ .one)
#guard !(decide (Grade.join .one .zero ≤ .one))
#guard !(decide (Grade.join .zero .one ≤ .one))
#guard decide (Grade.join .zero .one ≤ .many)
#guard !(decide (Grade.join .zero .zero ≤ .one))

/- A free variable under a lambda stays free. The annotation uses the outer scope. -/
def underBinder : Term 2 :=
  .lam .one (.var 0) (.app .many (.var 1) (.var 0))

theorem avoids_capture :
    underBinder.instantiate (.var 0) =
      .lam .one (.var 0) (.app .many (.var 1) (.var 0)) := by decide

#guard underBinder.instantiate (.var 0) !=
  .lam .one (.var 0) (.app .many (.var 0) (.var 0))

-- A simultaneous replacement must not substitute again inside its own images.
#guard (Term.app .zero (.var 0) (.var 1) : Term 2).subst
    (Fin.cases (.var 1 : Term 2) (fun _ => .univ 3)) ==
  .app .zero (.var 1) (.univ 3)

#guard (Term.pi .many (.univ 2) (.var 1) : Term 1).weaken ==
  .pi .many (.univ 2) (.var 2)

-- Growing one declaration to two leaves local zero alone and moves the old
-- declaration past the new slot. Under the binder its index is now three.
def withDecl : Term (1+1) := .pi .zero (.var 0) (.app .one (.var 2) (.var 0))

#guard withDecl.grow (by decide : 1 ≤ 2) ==
  .pi .zero (.var 0) (.app .one (.var 3) (.var 0))

-- A local can be replaced by a new declaration while the old level stays fixed.
def replaceLocal : Subst (1+1) (2+1) :=
  Subst.ofLocals (n := 1) (m := 1) (by decide : 1 ≤ 2)
    (fun _ => .var (Slot.decl (n := 1) 1))

#guard (Term.app .one (.var 1) (.var 0)).subst replaceLocal ==
  .app .one (.var 2) (.var 1)

theorem swap_rejected :
    ¬ Subst.Preserves (n := 0) (m := 0) (Nat.le_refl 2) (fun i => .var i.rev) := by
  intro h
  exact (by decide : (Term.var (Slot.decl (n := 0) (0 : Fin 2)).rev) ≠
    Term.var (Slot.decl (n := 0) (0 : Fin 2))) (h 0)

end Tests

namespace ChoiceTests
open Linea.Core

-- One local x. Declaration levels 0, 1, 2 provide a selector, a constant
-- and a function consuming two simultaneous fields. All three are trusted.
def X : Term k := .univ 0
def unary : Term k := .pi .one X X
def binary : Term k := .pi .one X unary
def table : Signature 3 where
  types := fun i => match i.val with
    | 0 => binary
    | 1 => X
    | _ => .pi .zero (.univ 1) (.pi .one X binary)
  choice := fun c => if c = 0 then some ⟨1, 0⟩ else none

def locals : Locals 3 1 := .push .empty X
def linear : Budget 1 := fun _ => .one
def x : Term 4 := .var 0
def constant : Term 4 := .var 2
def head : Term 4 := .app .zero (.var 3) X
def first (a : Term 4) := Term.app .one head a
def methods (a b : Term 4) := Term.app .one (first a) b
def choose (a b : Term 4) := Term.app .one (methods a b) constant
def fields : Term 4 := .app .one (.app .one (.var 1) x) x
def caller : Term 4 :=
  .lam .one binary (.app .one (.app .one (.var 0) (.var 1)) (.var 3))
def escaped : Term 4 := .app .one caller (first constant)
def pass : Term 4 := .app .one (.lam .one unary (.var 0)) (methods x x)

abbrev Typed := @HasType 3 (betaConversion 3) 1 (locals.context table)

theorem unary_type {k} {Γ : Context (3+k)} :
    HasType 3 (betaConversion 3) Γ unary (.univ 1) :=
  .pi .univ .univ

theorem binary_type {k} {Γ : Context (3+k)} :
    HasType 3 (betaConversion 3) Γ binary (.univ 1) :=
  .pi .univ unary_type

theorem first_type {a} (h : Typed a X) : Typed (first a) binary :=
  .app (b := binary) .univ binary_type
    (.app (b := .pi .one X binary) .univ (.pi .univ binary_type) (.var (i := 3)) .univ) h

theorem choose_type {a b} (ha : Typed a X) (hb : Typed b X) : Typed (choose a b) X :=
  .app (b := X) .univ .univ (.app (b := unary) .univ unary_type (first_type ha) hb)
    (.var (i := 2))

theorem shared : Checks table (betaConversion 3) locals (choose x x) X linear := by
  apply (checks_iff ..).mpr
  exact ⟨⟨trivial, 1, .univ⟩, choose_type (.var (i := 0)) (.var (i := 0)), by decide +kernel⟩

-- Each negative case has a static derivation. The caller supplies x as the
-- second method and can discard it by choosing the constant first method.
theorem rejected :
    Typed (choose x constant) X ∧ Typed fields X ∧ Typed escaped X ∧
    Usage.check table (choose x constant) linear = false ∧
    Usage.check table fields linear = false ∧ Usage.check table escaped linear = false := by
  refine ⟨choose_type (.var (i := 0)) (.var (i := 2)), ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact .app (b := X) .univ .univ
      (.app (b := unary) .univ unary_type (.var (i := 1)) (.var (i := 0))) (.var (i := 0))
  · exact .app (b := X) binary_type .univ
      (.lam binary_type .univ (.app (b := X) .univ .univ
        (.app (b := unary) .univ unary_type (.var (i := 0)) (.var (i := 1))) (.var (i := 3))))
      (first_type (.var (i := 2)))

theorem pass_complete : Checks table (betaConversion 3) locals pass unary linear := by
  apply (checks_iff ..).mpr
  exact ⟨⟨trivial, 1, .univ⟩, .app (b := unary) unary_type unary_type
    (.lam unary_type unary_type (.var (i := 0)))
    (.app (b := unary) .univ unary_type (first_type (.var (i := 0))) (.var (i := 0))), by decide +kernel⟩

-- Converting x from X to the unreduced type (λ A. A) X requires both
-- a universe derivation for the target and a grade-matched β step.
def redex : Term 4 := .app .one (.lam .one (.univ 1) (.var 0)) X
theorem converted : Typed x redex :=
  .conv (.var (i := 0))
    (.app (b := .univ 1) .univ .univ (.lam .univ .univ (.var (i := 0))) .univ)
    (Beta.symm (Beta.step (t := .var 0)))

#guard Usage.check table caller linear
#guard !Usage.check table (first constant) (fun _ : Fin 1 => .many)
#guard !Usage.check table (choose constant x) linear
#guard !Usage.check table (.app .one (methods x x) x) linear
#guard Usage.check table (.app .zero x (first constant)) linear
#guard !Usage.check table (.app .many constant x) linear
#guard Usage.check table (.app .many constant x) (fun _ : Fin 1 => .many)
#guard !Usage.check table (.lam .one X (.var 1)) linear
#guard !Usage.check table (.app .one (.app .zero head x) x) linear
#guard !Usage.check table (.app .one (.app .one (.app .one (.var 3) X) x) x) linear

def triple := { table with choice := fun c => if c = 0 then some ⟨1, 1⟩ else none }
#guard !Usage.check triple (methods x x) linear
#guard Usage.check triple (.app .one (methods x x) x) linear
#guard !Usage.check triple (.app .one (methods x x) X) linear

end ChoiceTests
