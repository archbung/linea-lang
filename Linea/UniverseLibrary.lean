import Linea.Surface.Universes

/-! The quantified prelude and its client share one specialization table. -/
namespace Linea.UniverseLibrary
open Surface

def source : String := include_str "../UniversePrelude.linea"

def checkBytes (input : ByteArray) : Except Error Universes.CheckedFile := do
  let prior ← Universes.declarations source.toUTF8
  Universes.load input (prior := prior)

end Linea.UniverseLibrary
