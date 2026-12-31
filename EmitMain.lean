import Linea.Deploy.Build

open Linea.Deploy

def main (args : List String) : IO UInt32 := do
  match ← Build.load args with
  | .error msg => Build.report msg
  | .ok ⟨_,s⟩ => IO.println (Emit.image s.image); return 0
