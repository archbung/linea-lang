import Linea.Deploy.Build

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

private def events : Events 8 := ⟨tags,0,1,2,3,4,5,6⟩

private def answer (result rest : Term 8) : Term 8 :=
  .app .one (.app .one (.var events.answer) result) rest

#guard events.decode (answer (uses (num 1) (num 2)) (.var events.complete)) == some "Uses 1 2 Complete"
#guard events.decode (answer (uses (num 1) (num 2)) (.var events.leave)) == none
#guard events.decode (answer (uses (num 1) (num 8)) (.var events.complete)) == none
#guard events.decode (.app .one (.var events.answer) (num 2)) == none
#guard events.decode (.app .many (.app .one (.var events.answer) (uses (num 1) (num 2)))
  (.var events.complete)) == none

end Tests.Deploy
