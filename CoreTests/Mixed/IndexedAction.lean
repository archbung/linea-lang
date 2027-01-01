import CoreTests.Mixed.Indexed
import Linea.Core.Mixed.Action

/-! Compare the generated request action with an explicit elimination.
`eliminate` binds the motive's index independently of the selector. -/
namespace Linea.Core.Mixed.IndexedTests
open Dispatch

-- Keep both observer arguments (9, 8) distinct from the producer's
-- nextIndex, S, transition, i, seed. Also leave m, k and a free.
abbrev T := Term (23+10)
def nextIndex : T := .var 7
def seedFamily : T := .var 6
def transition : T := .var 5
def current : T := .var 4
def seed : T := .var 3
def request : T := .var 2
def continuation : T := .var 1
def reply : T := .var 0

def target : T := .app .zero (key 19).term nextIndex
def recur : T := applyArgs (key 22).term
  [(.zero, nextIndex), (.zero, seedFamily), (.many, transition)]
def offered : T := .app .one (.app .zero transition current) seed

def headAt (j : Fin 23) (X : T) : T :=
  applyArgs (key j).term [(.zero, nextIndex), (.zero, current), (.zero, X)]

def nextAt (a : T) : T := .app .zero (.app .zero nextIndex current) a

private def motive : T :=
  .lam .zero askKey.term
    (.lam .zero (.app .zero (headAt 15 seedFamily).weaken (.var 0))
      (Term.app .zero (headAt 15 target).weaken (.var 0)).weaken)

private def onClosed : T :=
  .lam .one doneKey.term (.app .one (headAt 16 target).weaken (.var 0))

-- The callback gets nextIndex i a, while k consumes that same a.
def onRead : T :=
  let next := Term.app .zero nextIndex current
  let kType : T := .pi .one answerKey.term
    (.app .zero seedFamily.weaken (.app .zero next.weaken (.var 0)))
  .lam .one kType (.app .one (headAt 17 target).weaken
    (.lam .one (answerKey.term (n := 11))
      (.app .one (.app .zero recur.weaken.weaken (.app .zero next.weaken.weaken (.var 0)))
        (.app .one (.var 1) (.var 0)))))

def eliminate : T :=
  applyArgs (headAt 18 seedFamily) [(.zero, motive), (.one, onClosed), (.one, onRead)]

def expectedAction : T :=
  .lam .one askKey.term (.app .one (.app .zero eliminate.weaken (.var 0))
    (.app .one offered.weaken (.var 0)))

def mapped : Option T :=
  action (n := 10) (catalog table) 0 (ask (.var 0)).result
    (parameters 2 [(.zero, nextIndex), (.zero, current)]) seedFamily target recur offered

#guard mapped == some expectedAction

-- Apply the generated lambda to an unknown m. Reusing m inside the
-- motive in place of the abstract index would change this term.
private def atRequest : Option T := do
  let .lam .one _ body ← mapped | none
  return body.instantiate request

#guard atRequest == some (.app .one (.app .zero eliminate request) (.app .one offered request))

end Linea.Core.Mixed.IndexedTests
