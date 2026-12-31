import Linea.Core.Levels

/-! Distinguish uniform equality from agreement at particular instances. -/
namespace Linea.Core.LevelTests

def u : Level 2 := .var 0
def v : Level 2 := .var 1

#guard (Level.zero (n := 0)).equal .zero
#guard !u.equal .zero
#guard !u.equal v
#guard u.le (.max v u)
#guard !(Level.max u v).le u
#guard (Level.max u u).equal u
#guard (Level.max u (.succ u)).equal (.succ u)
#guard (Level.max u v).equal (.max v u)
#guard (Level.succ (.max u v)).equal (.max (.succ v) (.succ u))

def four : Level 2 := .succ (.succ (.succ (.succ .zero)))
#guard !(Level.max u four).equal four
#guard (Level.max u four).eval (fun _ => 4) == four.eval (fun _ => 4)
#guard (Level.max u four).eval (fun _ => 5) != four.eval (fun _ => 5)

def identify : Fin 2 → Level 1 := fun _ => .var 0
#guard (u.subst identify).equal (v.subst identify)
#guard ((Level.succ (.max u v)).subst identify).eval (fun _ => 6) == 7
#guard Level.param? 2 1 == some v
#guard Level.param? 2 2 == none
#guard Level.param? 0 0 == none
end Linea.Core.LevelTests
