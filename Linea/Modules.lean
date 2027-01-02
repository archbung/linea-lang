import Linea.Library
import Linea.Modules.Discovery

namespace Linea.Modules

/-- Link user modules against the checked standard library. -/
def link (inputs : List Input) : Except Issue (Surface.Source × List String) := do
  linkWith (← Library.validated) inputs

end Linea.Modules
