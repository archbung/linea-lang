import Linea.Core.Syntax

/-! Build and read unary numerals in standalone programs without
importing the type checker or normalization machinery. -/
namespace Linea.Core.Mixed.Checker
variable {d : Nat}

/-- Decode exactly the grade-one successor spine ending at zero.
The caller identifies the two constructor slots. -/
def readNat (z s : Fin d) : Term d → Option Nat
  | .var i => if i = z then some 0 else none
  | .app .one (.var i) x => if i = s then Nat.succ <$> readNat z s x else none
  | _ => none

def numeral (z s : Fin d) : Nat → Term d
  | 0 => .var z
  | k+1 => .app .one (.var s) (numeral z s k)

end Linea.Core.Mixed.Checker
