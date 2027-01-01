import CoreTests.Runtime

/-! Compare the total execution entry point with the measured controls. -/
namespace Tests.Reads
open Linea.Core Runtime Checker
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem bitClosing (p v : Bool) (u : Budget 2) : Closing ds ctx u (store p v) := by
  apply Mixed.Runtime.Closing.ofLocals
  · intro i
    have h := (accepted (images p v i)).2.2.1
    rw [close,Subst.ofLocals_loc] at h
    cases i using Fin.cases with
    | zero => exact h
    | succ i =>
      cases i using Fin.cases with
      | zero => exact h
      | succ i => exact Fin.elim0 i
  · intro i _
    have h : ∀ j, ds.signature.choice (store p v j) = none := by
      cases p <;> cases v <;> decide +kernel
    exact h i

def execute (s : Strategy) (p v : Bool) :=
  observeTotal s ((choice p v).2.2.1.sound).1 (bitClosing p v both)

#guard [Mixed.Runtime.Strategy.strict,.name].all fun s =>
  [false,true].all fun p => [false,true].all fun v => execute s p v == (g (pos v),[0,1])

theorem slotChoice (p v : Bool) (s : Strategy) (safe : s ≠ .eagerArms) :
    Value bits (execute s p v).1 ∧ honors both (execute s p v).2 = true := by
  have out := observeTotal_sound ((choice p v).2.2.1.sound).1 (bitClosing p v both) safe
  have mem : Mixed.Marked.Declared ds bits := ⟨_,.head _,rfl⟩
  have flat : ∀ k ∈ bits.ctors, Dispatch.ctorGrades bits k = [] := by
    intro k hk
    rcases List.mem_cons.mp hk with rfl|h
    · rfl
    · cases List.mem_singleton.mp h
      rfl
  obtain ⟨⟨k,hk,eq,_⟩,fits⟩ := out.nullary (xs := []) mem rfl flat
  exact ⟨⟨k,hk,[],eq,(flat k hk).symm⟩,fits⟩

end Tests.Reads

namespace Tests.RuntimeChecks
open Linea.Core Runtime Checker Reads

theorem mixedClosing (v : Bool) (u : Budget 2) : Closing ds mixed u (inputs v) :=
  ⟨(successorStop v).2.1,fun i _ => (Usage.check_iff _ _ _).mp ((successorStop v).2.2.1 i)⟩

def N : NatShape 12 := ⟨key 4,key 5,key 6,(key 7,.one),[],0⟩

-- The predecessor of this successor discards an unrestricted argument.
def lazyOne : T 2 := .app .one (g 6) (.app .many (.lam .many (g 4) (g (n := 3) 5)) (.var 0))

set_option maxRecDepth 16384 in
theorem lazyChecked : Judgment ds mixed lazyOne (g 4) (fun i => if i.val = 0 then .many else .zero) :=
  accepted (r := tryCheck ds 64 mixed lazyOne (g 4) (fun i => if i.val = 0 then .many else .zero))
    (by decide +kernel)

#guard [false,true].all fun v =>
  observeSpine N lazyChecked (mixedClosing v _) == (.app .one (g 6) (g 5),[]) &&
  observeTotal .strict lazyChecked (mixedClosing v _) == (.app .one (g 6) (g 5),[0]) &&
  observeSpine N (successorStop v).1 (mixedClosing v _) == (.app .one (g 6) (g 5),[0]) &&
  observeTotal .name (successorStop v).1 (mixedClosing v _) == (successor,[]) &&
  observeTotal .strict (successorStop v).1 (mixedClosing v _) == (.app .one (g 6) (g 5),[0]) &&
  [Mixed.Runtime.Strategy.strict,.name].all fun s =>
    observeTotal s (forcedSeed v).1 (mixedClosing v _) == (g (pos (!v)),[0,1])

end Tests.RuntimeChecks

namespace Tests.Transport
open Linea.Core Runtime Checker
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def N : NatShape 9 := ⟨key 0,key 1,key 2,(key 3,.one),[(key 4,.many)],0⟩

/-- Contract transport below the binder first. This step has no
source counterpart on neutral, but the path can still finish. -/
theorem earlyTransport :
    N.run ds applied = some 0 ∧
    Moves ds (n := 0) (erase (Term.app .zero answer reflTerm)) (g 1) := by
  have ok := accepted (r := tryCheck ds 64 .empty applied (g 0) Budget.empty) (by decide +kernel)
  have step : Move ds (n := 0) (erase applied) (erase (Term.app .zero answer reflTerm)) :=
    .left contrast.2.2.1
  have runOk : N.run ds applied = some 0 :=
    (N.target_iff (ds := ds) ⟨_,.head _,rfl⟩ ok).mpr (.snoc (.snoc .nil step) .beta)
  exact ⟨runOk, (((N.run_runtime_iff).mp runOk).2.2 _ (.snoc .nil step)).1⟩

end Tests.Transport
