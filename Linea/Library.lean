import Linea.Prelude
import Linea.Surface.Effects

/-! Compare the modular prelude with its zero specialization, then reuse
its validated schemes when compiling clients. -/
namespace Linea.Library
open Surface

def declarations := Prelude.declarations.mapError Modules.Issue.error

-- Ordinary standalone files do not use the prelude. Delay certification
-- until the first request and share the result across clients.
private def standard : Thunk (Except Modules.Issue (Modules.Bundle × Universes.Prefix)) :=
  Thunk.mk fun _ => do
    let (bundle,zero) ← Modules.linked Prelude.sources
    let ds ← Prelude.declarations
    let issue := fun e => Modules.Issue.mk ⟨"Prelude",ByteArray.empty⟩ e
    let prior ← (Universes.checkedPrefix ds).mapError issue
    unless Modules.sameProgram zero prior.file.source do
      throw (issue (failure .typing ⟨1,1,1⟩ "specializing the prelude changed a Core term"))
    return (bundle,prior)

def validated (_ : Unit := ()) := standard.get.map Prod.snd

def checked (_ : Unit := ()) := standard.get.map fun (bundle,prior) => (bundle,prior.file.source)

def preludeFile (_ : Unit := ()) : Except Error Source :=
  ((checked ()).map Prod.snd).mapError Modules.Issue.error

def preludeAt (fuel : Nat) : Except Error Source := do
  let prior ← (validated ()).mapError Modules.Issue.error
  return (← Universes.checkDecls prior.decls fuel).source

def checkFile (input : ByteArray) : Except Error Universes.CheckedFile := do
  let prior ← (validated ()).mapError Modules.Issue.error
  let blocks ← (UniverseSyntax.blocks input).mapError Error.invalid
  let blocks ← match blocks with
    | [[⟨"using",_⟩,⟨"Effects",_⟩]] :: client => Effects.expand client
    | [[⟨"using",_⟩,⟨"ScopedEffects",_⟩]] :: client => Effects.expand client true
    | _ => pure blocks
  prior.clientBlocks blocks

def checkBytes (input : ByteArray) : Except Error Source := (checkFile input).map (·.source)

def check (input : String) := checkBytes input.toUTF8

end Linea.Library
