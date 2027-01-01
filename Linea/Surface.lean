import Linea.Surface.Universes

/-! Public file checking. Explicit and omitted levels can occur in the same file. -/
namespace Linea.Surface

def loadFile (input : ByteArray) (fuel := 128) : Except Error Universes.CheckedFile :=
  Universes.load input fuel

def loadBytes (input : ByteArray) (fuel := 128) : Except Error Source :=
  (loadFile input fuel).map (·.source)

def load (source : String) (fuel := 128) := loadBytes source.toUTF8 fuel

end Linea.Surface
