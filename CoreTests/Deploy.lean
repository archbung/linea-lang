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
  let .ok ["0"] := Build.validate s v | return false
  return [{v with table := v.table.reverse}, {v with entry := .nat succ z},
          {v with code := .univ 0}].all fun bad => !Build.matchesImage s bad

end Tests.Deploy
