import Linea.Modules.Assembly

namespace Linea.Library
open Surface

/-- This manifest fixes the public order of declarations. -/
def sources : List Modules.Input := [
  ⟨"Prelude/Foundation.linea", (include_str "../Prelude/Foundation.linea").toUTF8⟩,
  ⟨"Prelude/Nat.linea", (include_str "../Prelude/Nat.linea").toUTF8⟩,
  ⟨"Prelude/Pair.linea", (include_str "../Prelude/Pair.linea").toUTF8⟩,
  ⟨"Prelude/Equality.linea", (include_str "../Prelude/Equality.linea").toUTF8⟩,
  ⟨"Prelude/Reusable.linea", (include_str "../Prelude/Reusable.linea").toUTF8⟩,
  ⟨"Prelude/List.linea", (include_str "../Prelude/List.linea").toUTF8⟩,
  ⟨"Prelude/Vector.linea", (include_str "../Prelude/Vector.linea").toUTF8⟩,
  ⟨"Prelude/Fin.linea", (include_str "../Prelude/Fin.linea").toUTF8⟩,
  ⟨"Prelude/Tree.linea", (include_str "../Prelude/Tree.linea").toUTF8⟩,
  ⟨"Prelude/Fold.linea", (include_str "../Prelude/Fold.linea").toUTF8⟩
]

def checked := Modules.bootstrap sources

def preludeFile : Except Error Source := do
  let (_,s) ← checked.mapError Modules.Issue.error
  return s

/-- Recheck the public view at a different reduction budget. -/
def preludeAt (fuel : Nat) : Except Error Source := do
  let (base,_) ← checked.mapError Modules.Issue.error
  loadProgram base.data base.defs [] fuel

/-- Check signed definitions in the prelude and retain their shared
admitted table. The result lists just the client's named definitions. -/
def checkBytes (input : ByteArray) : Except Error Source := do
  let s ← preludeFile
  s.client input

def check (input : String) := checkBytes input.toUTF8

end Linea.Library
