import Linea.Console.Machine
import Linea.Surface.Elaboration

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
  obtain ⟨a,mem,rfl,rfl⟩ := matchesTable_iff.mp m
  apply matchesTable_iff.mpr
  refine ⟨a.grow h, List.mem_append_left _ (List.mem_map.mpr ⟨_,mem,rfl⟩), ?_⟩
  simp only [Mixed.Instance.grow]
  generalize a.family = D
  cases D with
  | mk key k p i u cs elim l more =>
    cases i <;> simp [layout,Family.grow,Key.grow,Constructor.grow,ctorGrades,
      grow_grades,Function.comp_def]

-- Additional motives and level instances can move slots and blocks. Match
-- the prefix declaration and exact level tuple before consulting its row.
private def level (env : Surface.Environment d) (levels : List Nat) (name : String)
    (origin row : Nat) :
    Option (Fin d) := do
  let some owner := env.library.findSome? (fun
    | .data o => if o.id = ⟨origin,levels⟩ then some o else none
    | _ => none) | none
  let expected ← (owner.family.key :: owner.family.ctors.map (·.key))[row]?
  let id ← env.names.lookup name
  let i ← env.library.resolve id
  guard (decide (i = expected.level))
  return i

/-- Resolve qualified names, then independently check the constructor
types, grades and family layouts in the actual admitted table. -/
def protocol (env : Surface.Environment d) (ok : env.library.admit = true)
    (ids : Option (Nat × Nat) := none) (origins : List Nat := []) :
    Option (Protocol env.library) := do
  -- A standalone prefix has fixed origins. A module graph supplies
  -- declaration positions independently of these protocol field numbers.
  let resolve := fun levels name (i : Nat) row => do
    let origin ← if origins.isEmpty then some i else origins[i]?
    level env levels name origin row
  let get := resolve []
  let off ← get "Bit.Off" 0 1
  let on ← get "Bit.On" 0 2
  let bit ← mkEnum ok (← get "Bit" 0 0) [false,true]
    (by intro a; cases a <;> simp) (fun b => if b then on else off)
  let duo ← mkPair ok bit (← get "Duo" 1 0) (← get "Duo.D" 1 1)
  let nibble ← mkPair ok duo (← get "Nibble" 2 0) (← get "Nibble.N" 2 1)
  let raw ← mkPair ok nibble (← get "Byte" 3 0) (← get "Byte.B" 3 1)
  let byte := raw.map pack bits bits_pack pack_bits
  let answer ← mkAnswer ok byte (← get "Answer" 4 0) (← get "Answer.End" 4 1)
    (← get "Answer.Failed" 4 2) (← get "Answer.Got" 4 3)
  let yes ← get "Ack.Ok" 5 1
  let no ← get "Ack.Refused" 5 2
  let unknown ← get "Ack.Unknown" 5 3
  let ack ← mkEnum (α := Ack) ok (← get "Ack" 5 0) [.ok,.refused,.unknown]
    (by intro a; cases a <;> simp) (fun | .ok => yes | .refused => no | .unknown => unknown)
  let success ← get "Outcome.Success" 6 1
  let ended ← get "Outcome.Ended" 6 2
  let rf ← get "Outcome.ReadFailed" 6 3
  let wf ← get "Outcome.WriteFailed" 6 4
  let un ← get "Outcome.Uncertain" 6 5
  let out ← mkEnum (α := Outcome) ok (← get "Outcome" 6 0)
    [.success,.ended,.readFailed,.writeFailed,.uncertain] (by intro a; cases a <;> simp)
    (fun | .success => success | .ended => ended | .readFailed => rf
         | .writeFailed => wf | .uncertain => un)
  let ack : Encoder env.library Ack := ⟨ack.ty,ack.put,ack.checked,none⟩
  let (origin,answer,ack) ← match ids with
    | none => pure (7,answer,ack)
    | some (stepId,decisionId) => do
      let owner ← get "Decision" decisionId 0
      let yes ← get "Decision.Resume" decisionId 1
      let no ← get "Decision.Cancel" decisionId 2
      pure (stepId,← decision answer owner yes no,← decision ack owner yes no)
  let step := resolve [0]
  let i ← step "Step" origin 0
  let done ← step "Step.Done" origin 1
  let read ← step "Step.Read" origin 2
  let write ← step "Step.Write" origin 3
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

def entry (s : Surface.Source) (ids : Option (Nat × Nat) := none) (origins : List Nat := []) : Except String Loaded := do
  unless s.runs.isEmpty do throw "console files cannot contain #run"
  let some p := protocol s.env s.admitted ids origins | throw "invalid console declaration table"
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
