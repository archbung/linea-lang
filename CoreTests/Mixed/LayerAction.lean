import CoreTests.Mixed.Layers
import Linea.Core.Mixed.Action

/-! Expand the Console action independently of the generator. The source
supplies the eliminator. The target supplies all four constructors. -/
namespace Linea.Core.Mixed.ConsoleTests
variable {n : Nat}

def R : T n := (key 16).term
def off : T n := (key 1).term
def onBit : T n := (key 2).term
def roll (x : T n) : T n := .app .one (key 18).term x
def observe (x : T n) : T n := .app .one (key 17).term x
def introAt (i : Fin 21) (S f : T n) : T n := .app .many (.app .zero (key i).term S) f
def done (b : T n) : T n := .app .one (.app .zero low.done.term R) b
def write (b k : T n) : T n := .app .one (.app .one (.app .zero low.write.term R) b) k
def both (b x : T n) : T n := .app .one (.app .one (.app .zero low.both.term R) b) x
def post (g k : T n) : T n := .lam .one bit (.app .one g.weaken (.app .one k.weaken (.var 0)))

def writeMethod (S g : T n) : T n :=
  .lam .one bit (.lam .one (.pi .one (@bit (n+1)) S.weaken.weaken)
    (@write (n+2) (.var 1) (post g.weaken.weaken (.var 0))))

def eliminate (s : Slots) (S g w x : T n) : T n :=
  let motive : T n := .lam .zero (.app .zero s.family.term S)
    (.app .zero (low.family.term (n := n+1)) (@R (n+1)))
  let d : T n := .lam .one bit (@done (n+1) (.var 0))
  let r : T n := .lam .one (.pi .one bit S.weaken)
    (.app .one (.app .zero (low.read.term (n := n+1)) (@R (n+1))) (@post (n+1) g.weaken (.var 0)))
  let p : T n := .lam .one bit (.lam .one S.weaken
    (@both (n+2) (.var 1) (.app .one g.weaken.weaken (.var 0))))
  Dispatch.applyArgs s.elim.term
    [(.zero,S), (.zero,motive), (.one,d), (.one,r), (.one,w), (.one,p), (.one,x)]

-- The three free variables are the state type, callback and neutral offer.
example : action (n := 3) (catalog ds) 1 (.layer layer : Result 21 false 0)
    (fun i => .var i.succ.succ.succ) (.var 2) R (.var 1) (.var 0) =
    some (eliminate high (.var 2) (.var 1) (writeMethod (.var 2) (.var 1)) (.var 0)) :=
  by decide +kernel

-- The state is now Console itself. On reply a the old continuation
-- offers Write a. Wrapping that state starts the transition at Write On.
def after (x a : T n) : T n :=
  roll (write a (.lam .one bit (@roll (n+1) (both (.var 0) x.weaken))))
def continuation (x : T n) : T n := .lam .one bit (@after (n+1) x.weaken (.var 0))
def transition : T n := .lam .one R (@write (n+1) onBit (continuation (.var 0)))
def seed : T 0 := roll (done off)
def g : T n := introAt 20 R transition

-- Mutate the Write method alone. Literal inference cannot distinguish
-- these branch types even though their replies behave differently.
def stale : T 0 := .lam .one bit (.lam .one (.pi .one (@bit 1) (@R 2)) (@write 2 (.var 1) (.var 0)))
private def branchType : T 0 :=
  .pi .one bit (.pi .one (.pi .one (@bit 1) (@R 2)) (.app .zero (low.family.term (n := 2)) (@R 2)))

example : Literal.infer (types ds) (@writeMethod 0 R g) = some branchType ∧
    Literal.infer (types ds) stale = some branchType := by decide +kernel

example : action (n := 0) (catalog ds) 0 (.layer layer : Result 21 false 0)
    Term.var R R g (.app .one transition seed) =
    some (eliminate low R g (writeMethod R g) (.app .one transition seed)) := by decide +kernel

end Linea.Core.Mixed.ConsoleTests
