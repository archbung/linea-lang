import Linea.Library

namespace Linea.Modules

/-- Link user modules against the checked standard library. -/
def link (inputs : List Input) : Except Issue (Surface.Source × List String) := do
  let (bundle,_) ← Library.checked
  linkWith bundle inputs

end Linea.Modules
