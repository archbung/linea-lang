import Linea.Deploy.Build
import CoreTests.Mixed.Indexed

namespace Tests.Deploy
open Linea Core Deploy

private def stuck : Image 3 := ⟨[], .bits 0 1, .var 2⟩

#guard (execute stuck [] 10).toOption.isNone
#guard match execute stuck ["Off","On"] 0 with | .error .exhausted => true | _ => false
#guard match execute stuck ["Off","On"] 10 with | .error .malformed => true | _ => false
#guard (Entry.nat (0 : Fin 3) 1).decode (.app .many (.var 1) (.var 0)) == none

-- Alter the constant after elaboration. Even a change outside the used
-- part of the table must fail before the first call.
#guard Id.run do
  let .ok lib := Linea.Library.preludeFile | return false
  let .ok s := Build.fromFile lib ["surface","input","answer"] "answer : Nat\nanswer = Zero\n".toUTF8
    | return false
  let v := s.image
  let .nat z succ := v.entry | return false
  let .ok [([],"0")] := Build.validate s v | return false
  return [{v with table := v.table.reverse}, {v with entry := .nat succ z},
          {v with code := .univ 0}].all fun bad => !Build.matchesImage s bad

private def tags : Lookup 8 := ⟨0,1,2,3,4,5,6,7⟩

private def uses (ident site : Term 8) : Term 8 :=
  .app .one (.app .one (.var tags.uses) ident) site

private def num := Checker.numeral tags.zero tags.succ

#guard tags.decode (uses (num 4) (num 7)) == some "Uses 4 7"
#guard tags.decode (.app .one (.var tags.missing) (num 7)) == some "Missing 7"
#guard tags.decode (uses (num 8) (num 7)) == none
#guard tags.decode (uses (num 0) (.var tags.off)) == none
#guard tags.decode (uses (.app .many (.var tags.succ) (num 0)) (num 7)) == none
#guard tags.decode (.app .one (.var tags.uses) (num 1)) == none
#guard tags.decode (.app .many (.var tags.missing) (num 0)) == none
#guard tags.decode (.app .one (.app .one (.var tags.missing) (num 1)) (num 2)) == none
#guard tags.decode (.app .one (uses (num 4) (num 7)) (num 0)) == none
#guard match execute (⟨[], .lookup tags, .var 0⟩ : Image 8) ["0","0"] 0 with
  | .error .exhausted => true
  | _ => false

-- A checked two-bit entry ignores the indexed receiver in the same
-- library. Changing only the receiver's request selector must still
-- change the printed payload and fail the independent image check.
open Linea.Core.Mixed.IndexedTests

example : table ≠ declarations successor (.var 1) := by decide +kernel

private def bit : Term 23 := indexKey.term (n := 0)
private def bits : Term 23 := .pi .one bit (.pi .one bit.weaken bit.weaken.weaken)
private def code : Term 23 :=
  let motive : Term 23 := .lam .zero bit bit.weaken
  .lam .one bit (.lam .one bit.weaken (Dispatch.applyArgs ((key 3).term (n := 2))
    [(.zero,motive.weaken.weaken),(.one,.var 0),(.one,.var 0),(.one,.var 1)]))

#guard Id.run do
  let .isTrue ok := Checker.check table .empty code bits Budget.empty | return false
  let s : Build.Selection 23 := ⟨{library := table},
    .bits (Slot.decl (d := 23) (n := 0) 1) (Slot.decl (d := 23) (n := 0) 2), ⟨code,bits,ok,[]⟩⟩
  let v := s.image
  let bad := { v with table := declarations successor (.var 1) }
  return Build.matchesImage s v && !Build.matchesImage s bad &&
    Emit.image v != Emit.image bad && (execute v ["Off","On"] 20).toOption == some "On"

end Tests.Deploy
