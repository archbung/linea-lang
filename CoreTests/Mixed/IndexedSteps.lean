import CoreTests.Mixed.IndexedAction
import Linea.Core.Mixed.Integration

/-! Exercise the compiled observer and response eliminator on open
terms. `followRead` takes the Read branch and supplies a free reply. -/
namespace Linea.Core.Mixed.IndexedTests
open Dispatch (applyArgs)

def observe (x : T) : T :=
  applyArgs (key 20).term [(.zero, .var 9), (.zero, .var 8), (.one, x)]

def producer : T := .app .one (.app .zero recur current) seed
def stored : T :=
  applyArgs (key 21).term [(.zero, nextIndex), (.zero, current), (.one, offered)]

#guard ready table
-- The producer supplies both erased inputs, even for mismatched raw
-- observer arguments. A stored request function passes through intact.
#guard step (program table) (observe producer) == some expectedAction
#guard step (program table) (observe stored) == some offered
#guard (step (program table) (.app .one (observe producer) request)).isNone

private def readStep : Option T :=
  let read := Term.app .one (headAt 17 seedFamily) continuation
  step (program table) (.app .one (.app .zero eliminate (key 6).term) read)

#guard readStep == some (.app .one onRead continuation)

private def followRead : Option T := do
  let .app .one (.lam .one _ branch) k ← readStep | none
  let .app .one ctor (.lam .one domain body) := branch.instantiate k | none
  guard (ctor == headAt 17 target && domain == answerKey.term)
  return body.instantiate reply

#guard followRead == some (.app .one (.app .zero recur (nextAt reply))
  (.app .one continuation reply))

end Linea.Core.Mixed.IndexedTests
