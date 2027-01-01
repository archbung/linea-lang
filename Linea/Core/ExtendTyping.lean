import Linea.Core.GrowTypes

namespace Linea.Core
variable {d e : Nat} (h : d ≤ e)

def Locals.grow {n} : Locals d n → Locals e n
  | .empty => .empty
  | .push l a => .push (grow l) (a.grow h)

end Linea.Core
