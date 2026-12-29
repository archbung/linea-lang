import Linea.Surface

/-! The standard library is an ordinary source file. It uses the same
loader as the command line. No declaration keys are part of this API. -/
namespace Linea.Library
open Surface

def source : String := include_str "../Prelude.linea"

def preludeFile : Except Error Source := load source

/-- Check signed definitions in the prelude and retain their shared
admitted table. The result lists just the client's named definitions. -/
def checkBytes (input : ByteArray) : Except Error Source := do
  let s ← preludeFile
  let defs ← s.checkBytes input
  return {s with definitions := defs}

def check (input : String) := checkBytes input.toUTF8

end Linea.Library
