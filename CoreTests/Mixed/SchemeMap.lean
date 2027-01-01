import Linea.Core.Mixed.SpecDispatch
import CoreTests.Mixed.LayerAction

/-! The source and target of the generated Console map vary
independently. The linear eliminator on the source returns at the
target universe even when the seed is smaller. -/
namespace Linea.Core.Mixed.ConsoleTests
open Linea.Core.Runtime (erase)

private def u : Level 2 := .var 0
private def v : Level 2 := .var 1

private def labels : Scheme.Labels 2
  | 1 => v
  | 2 => u
  | 3 => u.succ
  | _ => .zero

private def stepAt (s : Slots) (level answer : Nat) : Block 21 :=
  .data ⟨⟨1,[level]⟩, { response s level with primary := ⟨.one,some answer⟩ }⟩

private def layout (answer := 2) (shared := false) : Spec.Layout 2 :=
  let src := if shared then 3 else 1
  let elim : Fin 21 := if shared then 15 else 9
  let intro : Fin 21 := if shared then 20 else 19
  let target : Layer 21 0 := { layer with target := ⟨1,[2]⟩ }
  let B := { console (.layer target) with
    id := ⟨2,[2]⟩
    level := 2
    intros := [⟨key 19,src⟩, ⟨key 20,2⟩] }
  ⟨21,labels,ds.take 1 ++ [stepAt high src answer, stepAt low 2 2, .codata B],[],
   [⟨⟨1,[v]⟩,.elim .one u,elim⟩, ⟨⟨1,[u]⟩,.elim .one u,15⟩, ⟨⟨1,[u]⟩,.ctor 2,13⟩,
    ⟨⟨2,[u]⟩,.intro v,intro⟩, ⟨⟨2,[u]⟩,.intro u,20⟩]⟩

private def branch := layout 2

-- The two Step instances must stay separate on this branch.
private theorem acceptedMap : branch.check [(v,u)] 0 = true := by decide +kernel

example : (layout 1).check [(v,u)] 0 = false ∧ branch.check [] 0 = false := by decide +kernel

-- Open input and transition. Put a visible universe label in the raw
-- state argument to distinguish level substitution from slot selection.
private def input : T 2 := observe (.app .one (introAt 19 (.univ 1) (.var 1)) (.var 0))

private def expected : T 2 :=
  let cb : T 2 := introAt 19 (.univ 1) (.var 1)
  eliminate high (.univ 1) cb (writeMethod (.univ 1) cb) (.app .one (.var 1) (.var 0))

private theorem templateStep : @step 21 2 (program branch.ds) input = some expected :=
  by decide +kernel

example (ρ : Scheme.Val 2) (ne : v.eval ρ ≠ u.eval ρ) :
    let f := Scheme.assign labels ρ
    let out := Spec.table f branch.ds
    step (program out) (n := 2) (input.levels f) = some (expected.levels f) ∧
    Runtime.root out (n := 2) (erase input) = some (erase expected) := by
  have apart : Scheme.Valid [(v,u)] ρ := by
    intro pair hit
    obtain rfl := List.mem_singleton.mp hit
    exact ne
  have cert := Spec.Layout.soundUnder (es := []) (by intro _ m; cases m) apart acceptedMap
  exact cert.roots templateStep

-- When the levels agree, both requests use intro 20 and eliminator 15.
-- Keep a second valid mapper at u+1 so stale slot selection is observable.
private def shared := layout 2 true
private def plan : Spec.Plan 2 := .branch v u (.pure shared) (.pure branch)

example : plan.check 0 [] = true := by decide +kernel

private def sharedInput : T 2 := observe (.app .one (introAt 20 (.univ 2) (.var 1)) (.var 0))

private def sharedResult : T 2 :=
  let cb : T 2 := introAt 20 (.univ 2) (.var 1)
  eliminate low (.univ 2) cb (writeMethod (.univ 2) cb) (.app .one (.var 1) (.var 0))

private theorem sharedStep : @step 21 2 (program shared.ds) sharedInput = some sharedResult :=
  by decide +kernel

example (ρ : Scheme.Val 2) (eq : v.eval ρ = u.eval ρ) :
    let f := Scheme.assign labels ρ
    let out := Spec.table f shared.ds
    step (program out) (n := 2) (sharedInput.levels f) = some (sharedResult.levels f) ∧
    Runtime.root out (n := 2) (erase sharedInput) = some (erase sharedResult) := by
  have facts : Scheme.Equalities.Hold [(v,u)] ρ := by
    intro pair hit
    obtain rfl := List.mem_singleton.mp hit
    exact eq
  have accepted : shared.check [] 0 [(v,u)] = true := by decide +kernel
  exact (Spec.Layout.soundUnder facts (by intro _ h; cases h) accepted).roots sharedStep

end Linea.Core.Mixed.ConsoleTests
