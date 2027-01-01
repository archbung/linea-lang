import Linea.Core.Mixed.RuntimeAnswers
import CoreTests.Mixed.LayerAction
import CoreTests.Mixed.PairAction
import Linea.Core.Mixed.RuntimeExecution
import Linea.Core.Mixed.Decision

/-! Three methods share one linear local. Two return it, one via an identity application.
The third waits for a reply and returns both fields together. -/
namespace Linea.Core.Mixed.RuntimeTests
open Linea.Core.Mixed.Runtime
open Linea.Core.Runtime (erase)
open PairTests (key U)
open Dispatch (applyArgs)
open Linea.Core.Mixed.Checker

abbrev T (n : Nat) := Term (16+n)

def star {n} : T n := (key 1).term
def pair {n} (A : T n) : T n := .app .zero (.app .zero (key 3).term U) A
def mk {n} (A x y : T n) : T n :=
  applyArgs (key 4).term [(.zero,U),(.zero,A),(.one,x),(.one,y)]

def pending {n} (A : T n) : T n := .pi .one A (@pair (n+1) A.weaken)
def ds := PairTests.table { PairTests.source (.fixed U) with
  methods := [⟨key 10,.one,.fixed U⟩, ⟨key 11,.one,.fixed U⟩,
    ⟨key 12,.one,.fixed (pending (.var 0))⟩] }

def callback {n} (A x : T n) : T n :=
  .lam .one A (@mk (n+1) A.weaken x.weaken (.var 0))

def call {n} (i : Fin 16) (A x : T n) : T n :=
  let idX := Term.app .one (.lam .one U (.var 0)) x
  let r := applyArgs (key 13).term [(.zero,A),(.one,x),(.one,idX),(.one,callback A x)]
  .app .one (.app .zero (key i).term A) r

def one : Locals 16 1 := .push .empty U
def store {n} : Store 16 n := fun _ => 1
def live {n} : Budget n := fun _ => .one

private def select (i : Fin 16) := @call 1 i U (.var 0)
private def measured (s : Strategy) (i : Fin 16) := observe ds s store (select i) 8

private theorem closing : Closing ds one live store := by
  apply Closing.ofLocals
  · intro i
    cases i using Fin.cases with
    | zero => exact .var
    | succ j => exact Fin.elim0 j
  · exact fun _ _ => rfl

private theorem selected (b : Bool) :
    Judgment ds one (select (if b then 11 else 10)) U live := by
  apply accepted (r := tryCheck ds 4 one (select (if b then 11 else 10)) U live)
  cases b <;> decide +kernel

#guard [Strategy.name,.strict].all fun s =>
  [false,true].all fun b => observeTotal s (selected b) closing == (star,[0])

-- A swapped target still returns Star but changes the event sequence.
private def events (i : Fin 16) :=
  (run ds .name store (erase (select i)) 8).map (·.events)
#guard events 10 == some [.rule,.read 0]
#guard events 11 == some [.rule,.beta,.read 0]

-- Hide the roll behind a beta redex. Even by name the observer
-- must enter its receiver before it can select a branch.
private def hidden : T 1 :=
  let R : T 1 := .app .zero (key 9).term U
  match select 10 with
  | .app q f r => .app q f (.app .one (.lam .one R (.var 0)) r)
  | t => t

#guard @decide _ (check ds one hidden U live)
#guard [Strategy.name,.strict].all fun s =>
  measured s 10 == some (star,[0]) && measured s 11 == some (star,[0]) &&
  observe ds s store hidden 8 == some (star,[0])
#guard measured .eagerArms 10 == some (star,[0,0])

-- The pending lambda still needs the linear slot. Supplying the reply
-- exposes both fields. By name a pair can retain its first field.
private def saved : T 1 := callback U (.var 0)
#guard @decide _ (check ds one (select 12) (pending U) live)
#guard [Strategy.name,.strict].all fun s => measured s 12 == some (erase saved,[])
#guard Usage.check (signature ds) (erase saved) live
#guard !Usage.check (signature ds) (erase saved) (fun _ => .zero)
#guard observe ds .strict store (.app .one (erase saved) star) 8 ==
  some (erase (mk U star star),[0])
#guard observe ds .name store (.app .one (erase saved) star) 8 ==
  some (erase (mk U (.var 0) star),[])

private def fork (i : Fin 2) : T 2 := mk U (.var 1) (.var (Slot.loc i))
#guard @decide _ (check ds (one.push U) (fork 0) (pair U) live)
#guard !@decide _ (check ds (one.push U) (fork 1) (pair U) live)
#guard observe ds .strict store (fork 0) 8 == some (erase (mk U star star),[1,0])
#guard observe ds .name store (fork 0) 8 == some (erase (fork 0),[])

end Linea.Core.Mixed.RuntimeTests

namespace Linea.Core.Mixed.ConsoleTests
open Linea.Core.Mixed.Checker
open Linea.Core.Runtime (erase)

-- Extract the actual weak continuation and reply Off. Retaining the
-- old one would produce Write Off instead of Write On.
private def initial : T 0 := observe (.app .one g seed)
private def extract (s : Runtime.Strategy) (t : T 0) : Option (T 0 × T 0) := do
  let some (.app .one (.app .one h b) k,[]) :=
    Runtime.observe ds s Fin.elim0 t 24 | none
  guard (h == erase (.app .zero (low.write.term (n := 0)) R))
  return (b,k)

private def resume (s : Runtime.Strategy) (k : T 0) :=
  (extract s (observe (.app .one k off))).map Prod.fst

#guard @decide _ (check ds .empty initial (.app .zero low.family.term R) Budget.empty)
#guard [Runtime.Strategy.name,.strict].all fun s =>
  extract s initial == some (onBit,erase (post g (continuation seed))) &&
  (extract s initial).any (fun p => resume s p.2 == some onBit) &&
  resume s (continuation seed) == some off

end Linea.Core.Mixed.ConsoleTests

namespace Linea.Core.Mixed.ConsoleTests
open Mixed.Checker Mixed.Runtime

private theorem seedPaid : Judgment ds .empty seed R Budget.empty := by
  apply accepted (r := tryCheck ds 4 .empty seed R Budget.empty)
  decide +kernel

private theorem closed : Closing ds .empty Budget.empty Fin.elim0 :=
  .ofLocals (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

example (s : Strategy) (safe : s ≠ .eagerArms) :
    Producer (console (.layer layer)) (n := 0) (observeTotal s seedPaid closed).1 := by
  have hb : Block.codata (console (.layer layer)) ∈ ds := .tail _ (.tail _ (.tail _ (.head _)))
  exact ((observeTotal_sound seedPaid closed safe).receiver (xs := []) hb rfl).1
end Linea.Core.Mixed.ConsoleTests
