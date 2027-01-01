import CoreTests.Mixed.LayerAction
import CoreTests.Mixed.IndexedSteps
import CoreTests.Mixed.Pair
import Linea.Core.Mixed.ErasedPathsCounted

/-! Raw, open dispatch after erasure. Only the introduction head
distinguishes the two Console mappers. The indexed request keeps
its live reply after the successor index disappears. -/
namespace Linea.Core.Mixed
open Linea.Core.Runtime (erase dummy)
open Linea.Core.Mixed.Runtime (root)

namespace ConsoleTests

private def callbackAt (i : Fin 21) : T 2 := introAt i R (.var 1)
private def fireAt (i : Fin 21) :=
  root ds (n := 2) (erase (observe (.app .one (callbackAt i) (.var 0))))
private def expectedAt (s : Slots) (i : Fin 21) : T 2 :=
  let c := callbackAt i
  erase (eliminate s R c (writeMethod R c) (.app .one (.var 1) (.var 0)))

-- Give both introductions the same raw arguments, even S = R. The
-- method must rebuild the callback and use the right source eliminator.
#guard fireAt 19 == some (expectedAt high 19)
#guard fireAt 20 == some (expectedAt low 20)
#guard fireAt 19 != fireAt 20

end ConsoleTests

namespace PairTests

-- Three answers share a roll. The observer and producer disagree on
-- the erased parameter. Only the last observer
-- accepts an unrestricted receiver.
private def selectAt (j : Fin 16) (q : Grade) :=
  let answers : Term (16+4) := Dispatch.applyArgs (key 13).term
    [(.zero,(key 0).term),(.one,.var 3),(.one,.var 2),(.one,.var 1)]
  root ds (n := 4) (erase (.app q (.app .zero (key j).term (.var 0)) answers))

#guard selectAt 10 .one == some (.var 3)
#guard selectAt 11 .one == some (.var 2)
#guard selectAt 12 .many == some (.var 1)
#guard (selectAt 12 .one).isNone

end PairTests

namespace IndexedTests

-- The observer supplies different erased parameters and index. In
-- particular a roll returns the stored function without eta expansion.
#guard root table (n := 10) (erase (observe producer)) == some (erase expectedAction)
#guard root table (n := 10) (erase (observe stored)) == some (erase offered)
#guard (root table (n := 10) (erase (.app .one (observe producer) request))).isNone

-- A raw transition offers a Read with a free continuation. Follow
-- the generated action all the way to the call with a live reply.
private def readCallback : T :=
  let read := Term.app .one (headAt 17 seedFamily) continuation
  let next := Term.lam .zero dummy (.lam .one dummy (.lam .one dummy read.weaken.weaken.weaken))
  Dispatch.applyArgs (key 22).term [(.zero,nextIndex),(.zero,seedFamily),(.many,next)]

private def erasedReply : Option T := do
  let source := observe (.app .one (.app .zero readCallback current) seed)
  let .lam .one _ call ← root table (n := 10) (erase source) | none
  let .app .one inspect (.app .one (.app .one (.app .zero (.lam .zero _ f) i) x) m) :=
    call.instantiate request | none
  let .lam .one _ g := f.instantiate i | none
  let .lam .one _ h := g.instantiate x | none
  let .app .one (.lam .one _ branch) k ←
    root table (n := 10) (.app .one inspect (h.instantiate m)) | none
  let .app .one ctor (.lam .one _ body) := branch.instantiate k | none
  guard (ctor == erase (headAt 17 target))
  return body.instantiate reply

#guard erasedReply == some (.app .one (.app .zero (erase readCallback) dummy)
  (.app .one continuation reply))

end IndexedTests

namespace ErasedTests

private def key (i : Fin 11) : Key 11 := ⟨i.val,i⟩
private def unit : Family 11 :=
  ⟨key 0, 0, .nil, none, 0, [⟨key 1,.result .none⟩], key 2, .zero, []⟩

private def receiver (r m w i : Fin 11) : Receiver 11 :=
  ⟨⟨r.val,[]⟩, key r, 0, .nil, none, 0,
    [⟨key m,.one,.fixed (key 0).term⟩], key w, [⟨key i,0⟩]⟩

private def ds : Library 11 :=
  [.data ⟨⟨0,[]⟩,unit⟩, .codata (receiver 3 4 5 6), .codata (receiver 7 8 9 10)]

#guard admit ds

private abbrev Open := Term (11+2)
private def observe (x : Open) (q : Grade := .one) :=
  root ds (n := 2) (erase (.app q (key 4).term x))
private def roll (j : Fin 11) : Open := .app .one (key j).term (.var 0)
private def introAt (j : Fin 11) (q : Grade := .many) : Open :=
  .app q (.app .zero (key j).term (key 0).term) (.var 1)

-- Identical method types and producer grades do not make the second
-- receiver's roll or introduction available to the first observer.
#guard observe (roll 5) == some (.var 0)
#guard (observe (roll 9)).isNone
#guard observe (.app .one (introAt 6) (.var 0)) == some (.app .one (.var 1) (.var 0))
#guard (observe (.app .one (introAt 10) (.var 0))).isNone
#guard (observe (key 5).term).isNone
#guard (observe (introAt 6)).isNone
#guard (observe (roll 5) .zero).isNone
#guard (observe (.app .one (introAt 6 .one) (.var 0))).isNone

-- The earlier erased singleton fires even with a neutral argument.
private def inspect (x : Open) : Open :=
  .app .zero (.app .one (.app .zero (key 2).term dummy) (.var 0)) x

#guard (step (program ds) (n := 2) (inspect (.var 1))).isNone
#guard root ds (n := 2) (erase (inspect (.var 1))) == some (.var 0)

-- The source must first reduce the proof. Both sources erase to
-- the same redex, so one runtime contraction also suffices above.
private def delayed : Open :=
  .app .one (.lam .one (key 0).term (.var 0)) (key 1).term

example : Counted (Step (program ds) (n := 2)) 2 (inspect delayed) (.var 0) ∧
    Counted (Runtime.Move ds (n := 2)) 1 (erase (inspect delayed)) (.var 0) :=
  ⟨.snoc (.snoc .nil (.appR .beta)) (.root (by decide +kernel)),
   .snoc .nil (.rule (by decide +kernel))⟩

example {t : Open} (p : Runtime.Moves ds (n := 2) (erase (inspect (.var 1))) t) :
    Usage.Demand (signature ds) t (Budget.single 0 : Budget 2) :=
  Runtime.residual (by decide +kernel) ((Usage.check_iff ..).mp (by decide +kernel)) p

end ErasedTests
end Linea.Core.Mixed
