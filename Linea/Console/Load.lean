import Linea.Console.Machine
import Linea.Surface
import Linea.Core.Extension

namespace Linea.Console

local instance : BEq String := ⟨fun a b => decide (a = b)⟩
open Core Core.Checker Core.Dispatch
variable {d : Nat} {ds : Library d}

def declarations : String := include_str "../../Console.linea"

/-- All protocol identities are levels in the trusted prefix. Appending blocks
moves de Bruijn indices. It preserves the levels and full field grade lists. -/
theorem extend_layout {i : Fin d} {rows : Layout d} {e : Nat} (h : d ≤ e)
    (more : Library e) (m : matchesTable ds i rows = true) :
    matchesTable (ds.grow h ++ more) (i.castLE h)
      (rows.map fun r => (r.1.castLE h,r.2)) = true := by
  obtain ⟨D,mem,t⟩ := List.any_eq_true.mp m
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true t
  apply List.any_eq_true.mpr
  refine ⟨D.grow h, List.mem_append_left _ (List.mem_map.mpr ⟨D,mem,rfl⟩),
    decide_eq_true ?_⟩
  cases D with
  | mk key k p i u cs elim l more =>
    cases i <;> simp [Family.grow,Key.grow,Constructor.grow,ctorGrades,
      grow_grades,Function.comp_def]

private def level (env : Surface.Environment d) (name : String) (expected : Nat) :
    Option (Fin d) := do
  let id ← env.names.lookup name
  let i ← env.library.resolve id
  guard (i.val == expected)
  return i

/-- Resolve qualified names, then independently check the constructor
types, grades and family layouts in the actual admitted table. -/
def protocol (env : Surface.Environment d) (ok : env.library.admit = true) :
    Option (Protocol env.library) := do
  let get := level env
  let off ← get "Bit.Off" 1
  let on ← get "Bit.On" 2
  let bit ← mkEnum ok (← get "Bit" 0) [false,true]
    (by intro a; cases a <;> simp) (fun b => if b then on else off)
  let duo ← mkPair ok bit (← get "Duo" 5) (← get "Duo.D" 6)
  let nibble ← mkPair ok duo (← get "Nibble" 9) (← get "Nibble.N" 10)
  let raw ← mkPair ok nibble (← get "Byte" 13) (← get "Byte.B" 14)
  let byte := raw.map pack bits bits_pack pack_bits
  let answer ← mkAnswer ok byte (← get "Answer" 17) (← get "Answer.End" 18)
    (← get "Answer.Failed" 19) (← get "Answer.Got" 20)
  let yes ← get "Ack.Ok" 24
  let no ← get "Ack.Refused" 25
  let unknown ← get "Ack.Unknown" 26
  let ack ← mkEnum (α := Ack) ok (← get "Ack" 23) [.ok,.refused,.unknown]
    (by intro a; cases a <;> simp) (fun | .ok => yes | .refused => no | .unknown => unknown)
  let success ← get "Outcome.Success" 30
  let ended ← get "Outcome.Ended" 31
  let rf ← get "Outcome.ReadFailed" 32
  let wf ← get "Outcome.WriteFailed" 33
  let un ← get "Outcome.Uncertain" 34
  let out ← mkEnum (α := Outcome) ok (← get "Outcome" 29)
    [.success,.ended,.readFailed,.writeFailed,.uncertain] (by intro a; cases a <;> simp)
    (fun | .success => success | .ended => ended | .readFailed => rf
         | .writeFailed => wf | .uncertain => un)
  let i ← get "Step" 37
  let done ← get "Step.Done" 38
  let read ← get "Step.Read" 39
  let write ← get "Step.Write" 40
  if shape : matchesTable env.library i (stepRows done read write) = true then
    if ne : done ≠ read then
      if a : tag env.library done (.pi .zero (.univ 0) (doneBody i out.ty)) = true then
        if b : tag env.library read (.pi .zero (.univ 0) (readBody i answer.ty)) = true then
          if c : tag env.library write (.pi .zero (.univ 0) (writeBody i byte.ty ack.ty)) = true then
            return ⟨ok,byte,answer,ack,out,i,done,read,write,shape,ne,a,b,c⟩
  none

structure Loaded where
  size : Nat
  library : Library size
  program : Program library

def entry (s : Surface.Source) : Except String Loaded := do
  unless s.runs.isEmpty do throw "console files cannot contain #run"
  let some p := protocol s.env s.admitted | throw "invalid console declaration table"
  let some start := s.definitions.lookup "start" | throw "missing start : S"
  let some advance := s.definitions.lookup "advance" | throw "missing advance : %1 S -> Step S"
  let ds := s.env.library
  let .isTrue small := Checker.equal ds .empty start.type start.type (.univ 0)
    | throw "the type S of start must inhabit Type"
  let .isTrue step := Checker.check ds .empty advance.term
      (arrow start.type (applied p.family start.type)) Budget.empty
    | throw "expected advance : %1 S -> Step S for the type S of start"
  return ⟨s.size,ds,⟨p,start.type,start.term,advance.term,small.2.2.1,start.valid,step⟩⟩

end Linea.Console
