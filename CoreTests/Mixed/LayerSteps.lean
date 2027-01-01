import CoreTests.Mixed.LayerAction
import Linea.Core.Mixed.Integration

/-! Observe the generated Console program on free inputs. Replying Off
to the first Write distinguishes mapping the returned state from keeping
the old continuation when the seed is Console itself. -/
namespace Linea.Core.Mixed.ConsoleTests

private def code := program ds
#guard ready ds

example : Step code (n := 1) (observe (roll (.var 0))) (.var 0) :=
  .root (by decide +kernel)

-- Open state type, transition and seed at the large specialization.
private def callback1 : T 3 := introAt 19 (.var 2) (.var 1)
example : Step code (n := 3) (observe (.app .one callback1 (.var 0)))
    (eliminate high (.var 2) callback1 (writeMethod (.var 2) callback1)
      (.app .one (.var 1) (.var 0))) :=
  .root (by decide +kernel)

-- State type, callback, payload and continuation, in that order.
private def visible : T 4 :=
  .app .one (.app .one (.app .zero high.write.term (.var 3)) (.var 1)) (.var 0)

example : Steps code (n := 4)
    (eliminate high (.var 3) (.var 2) (writeMethod (.var 3) (.var 2)) visible)
    (write (.var 1) (post (.var 2) (.var 0))) := by
  have iota : Step code (n := 4)
      (eliminate high (.var 3) (.var 2) (writeMethod (.var 3) (.var 2)) visible)
      (.app .one (.app .one (writeMethod (.var 3) (.var 2)) (.var 1)) (.var 0)) :=
    .root (by decide +kernel)
  exact .snoc (.snoc (.snoc .nil iota) (.appL .beta)) .beta

-- With equal carriers a live state still has to pass through g.
private theorem first : Steps code (n := 1) (observe (.app .one g (.var 0)))
    (write onBit (post g (continuation (.var 0)))) := by
  have introStep : Step code (n := 1) (observe (.app .one g (.var 0)))
      (eliminate low R g (writeMethod R g) (.app .one transition (.var 0))) :=
    .root (by decide +kernel)
  have iota : Step code (n := 1)
      (eliminate low R g (writeMethod R g) (write onBit (continuation (.var 0))))
      (.app .one (.app .one (writeMethod R g) onBit) (continuation (.var 0))) :=
    .root (by decide +kernel)
  exact .snoc (.snoc (.snoc (.snoc (.snoc .nil introStep) (.appR .beta)) iota)
    (.appL .beta)) .beta

private theorem startsOn (x : T 0) : Steps code (n := 0) (observe (.app .one g x))
    (write onBit (post g (continuation x))) := by
  have h := Steps.subst first (m := 0) (s := Dispatch.parameters 1 [(.one,x)])
    (Subst.preserves_ofLocals _ _)
  simp only [write, post, Term.subst, Term.subst_weaken] at h
  exact h

example : Steps code (n := 0) (observe (.app .one g seed))
    (write onBit (post g (continuation seed))) := startsOn seed

-- Replay the same map after changing only the Write method to stale.
example : Steps code (n := 0) (eliminate low R g stale (.app .one transition seed))
    (write onBit (continuation seed)) := by
  have iota : Step code (n := 0)
      (eliminate low R g stale (write onBit (continuation seed)))
      (.app .one (.app .one stale onBit) (continuation seed)) :=
    .root (by decide +kernel)
  exact .snoc (.snoc (.snoc (.snoc .nil (.appR .beta)) iota) (.appL .beta)) .beta

private def resumed : T 0 := .app .one (continuation seed) off

example : Steps code (n := 0) (observe (.app .one (post g (continuation seed)) off))
    (write onBit (post g (continuation resumed))) :=
  Path.trans (.snoc .nil (.appR .beta)) (startsOn resumed)

private def residual : T 0 := .lam .one bit (@roll 1 (both (.var 0) seed.weaken))

example : Steps code (n := 0) (observe resumed) (write off residual) := by
  have select : Step code (n := 0) (observe (after seed off)) (write off residual) :=
    .root (by decide +kernel)
  exact .snoc (.snoc .nil (.appR .beta)) select

example : write onBit (post g (continuation resumed)) ≠ write off residual := by decide +kernel

end Linea.Core.Mixed.ConsoleTests
