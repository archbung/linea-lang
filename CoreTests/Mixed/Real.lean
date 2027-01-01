import CoreTests.Mixed.LayerAction
import Linea.Core.LiteralSoundness
import Linea.Core.Mixed.Real

/-! A Console with two producer levels. A stored Read also tests exact
projection on an inhabitant with a non-arrow token. -/
namespace Linea.Core.Mixed.ConsoleTests
open Semantics Operations GraphBase
open Domain (D Val H atom app push L)

private theorem admitted : admit ds = true := by decide +kernel

private abbrev env := Real.vals ds

private theorem inferred {n} {l : Locals 21 n} {t a : T n}
    (v : l.Valid (signature ds) (Conv (program ds)))
    (h : Literal.infer (l.context (signature ds)) t = some a) :
    Typed ds (l.context (signature ds)) t a :=
  (Literal.infer_sound (S := signature ds) (C := Conv (program ds))
    (fun e p => e.subst p) (formedTypes (loaded admitted)) v h).1

private theorem closedH {t a : T 0} (h : Literal.infer (types ds) t = some a) :
    H (den t env) (den a env) :=
  Real.closed admitted (inferred (l := .empty) trivial h)

-- The large state is Type 0 itself. Both returns the supplied type
-- as its state, paired with an ordinary bit.
private def large : T 0 :=
  let f : T 0 := .lam .one (.univ 0)
    (.app .one (.app .one (.app .zero (high.both.term (n := 1)) (.univ 0)) off) (.var 0))
  .app .one (introAt 19 (.univ 0) f) bit

example : H (den (@R 0) env) (atom (.u 0)) ∧
    H (den large env) (den (@R 0) env) ∧
    H (den (observe large) env) (den (.app .zero low.family.term (@R 0)) env) ∧
    H (den (.app .one (@g 0) seed) env) (den (@R 0) env) :=
  ⟨closedH (a := .univ 0) (by decide +kernel), closedH (by decide +kernel),
    closedH (by decide +kernel), closedH (by decide +kernel)⟩

private def reply : T 0 := .pi .one bit (@R 1)
private def marked (k : D) : D := fun t => k t ∨ atom .refl t

private theorem markedH {k : D} (h : H k (den reply env)) :
    H (marked k) (den reply env) := by
  unfold reply at *
  apply (piRead (sortedOf h)).mpr
  intro x hx
  have eq : app (marked k) x = app k x := by
    funext t
    simp [app,marked,atom,Domain.node]
  rw [eq]
  exact piApply h hx

private def readArgs : Dispatch.Args (21+1) := [(.zero,R),(.one,.var 0)]
private def stored : T 1 := roll (Dispatch.applyArgs low.read.term readArgs)
private def readField (w : D) : D := L (Domain.R (Domain.R (Domain.R (Domain.R w))))

private theorem exactRead {codes : Val 21} {e : Val (21+1)} (pin : Graph.Pinned ds codes e) :
    readField (den (observe stored) e) = e 0 := by
  have step : Step (program ds) (n := 1) (observe stored)
      (Dispatch.applyArgs low.read.term readArgs) := .root (by decide +kernel)
  let a : Instance 21 := ⟨layer.target, response low 0⟩
  let c : a.family.Ctor := ⟨low.read, .field .one (.pi .one bit (.var 1)) (.result .none)⟩
  have ha : a ∈ catalog ds := .tail _ (.tail _ (.head _))
  have hc : c ∈ a.family.ctors := .tail _ (.head _)
  have ctorEq := (pin.data (loaded admitted) a ha).1 c hc
  rw [Graph.step (loaded admitted) pin step,feedArgs]
  change readField (feed (e (Slot.decl c.key.level)) _) = _
  rw [ctorEq,feedCtor (F := a.family) (c := c) (ys := readArgs) (by rfl)]
  rfl

/-- The extra mark is invisible to application, so the continuation
still realizes its type. Reading the rolled value must preserve it. -/
example :
    let k := marked (den (continuation seed) env)
    let e := push env k
    H (den stored e) (den (@R 1) e) ∧
      H (den (observe stored) e) (den (.app .zero low.family.term (@R 1)) e) ∧
      readField (den (observe stored) e) = k ∧
      readField (den (observe stored) e) (.mark .refl) := by
  intro k e
  have hk : H k (den reply env) := markedH (closedH (by decide +kernel))
  have valid : (Locals.push .empty reply).Valid (signature ds) (Conv (program ds)) :=
    ⟨trivial,0,inferred (l := .empty) trivial (by decide +kernel)⟩
  have typed := inferred (t := stored) (a := @R 1) valid (by decide +kernel)
  have obs := inferred (t := observe stored) (a := .app .zero low.family.term (@R 1)) valid
    (by decide +kernel)
  have pin : Graph.Pinned ds (Real.codes ds) e := Real.pinned.push k
  have eq := exactRead pin
  refine ⟨Real.sound admitted typed (.push .empty hk),
    Real.sound admitted obs (.push .empty hk),eq,?_⟩
  rw [eq]
  exact Or.inr rfl

end Linea.Core.Mixed.ConsoleTests
