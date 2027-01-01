import Linea.Modules

/-! Specialization follows import resolution. Omitted tuples request zero
even on transparent exports. A seal still hides the provider's evidence. -/
namespace Linea.Modules.LevelTests

private def inputs (units : List String) : List Input :=
  units.map fun src => ⟨"test",src.toUTF8⟩

private def result (units : List String) : Option (List String) := do
  return (← (link (inputs units)).toOption).1.results

private def rejects (units : List String) (category : Surface.Category) (line : Nat) : Bool :=
  match link (inputs units) with
  | .error ⟨_,.invalid d⟩ => decide (d.category = category ∧ d.site.line = line)
  | _ => false

private def boxes := r"module Boxes where
  data Box {u : Level} (%0 A : Type u) : Type u where
    Wrap : %1 A -> Box {u} A

  unpack {u : Level} : (%0 A : Type u) -> %1 Box {u} A -> A
  unpack A b = Box.elim {u} A (\_ -> A) (\x -> x) b"

#guard decide (result [r"module Main where
  import Boxes as B
  high : Type
  high = B.unpack {1} Type (B.Wrap {1} Bit)
  #run B.unpack Bit (B.Box.Wrap On)
  #run identity Bit Off",boxes] = some ["On","Off"])

-- An omitted level on the constructor cannot follow the expected type.
#guard rejects [boxes,"module Main where
  import Boxes as B
  high : B.Box {1} Type
  high = B.Wrap Bit"] .typing 4

-- Even an unused export must check beyond the all-zero assignment.
#guard rejects ["module Bad where
  stuck {u : Level} : (%0 A : Type u) -> %1 A -> A
  stuck A x = identity A x"] .typing 2

#guard rejects ["signature Bad where
  any {u : Level} : (%0 A : Type u) -> %1 A -> A"] .scope 2

-- Grouping the result sort or the entire indexed type must preserve
-- the declared universe in both symbolic and concrete instances.
#guard (result ["module Main where
  data Small {u : Level} : (Type u) where
  data Big : (%0 Bit -> ((Type 1))) where
  check {v : Level} : Type v
  check = Small {v}
  fixed : Type 1
  fixed = Big On"]).isSome

#guard rejects ["module Main where
  data Small {u : Level} : (Type u) where
  check {v : Level} : Type
  check = Small {v}"] .typing 3

#guard rejects ["module Main where
  data Big : (%0 Bit -> ((Type 1))) where
  fixed : Type
  fixed = Big On"] .typing 4

private def spec := "signature Value where
  A : Type 1
  value : A
  view : %1 A -> Bit"

private def impl := r"module Bits : Value where
  A : Type 1
  A = Ur {1} Type
  value : A
  value = Ur.MkUr {1} Bit
  view : %1 A -> Bit
  view x = Ur.elim {1} {0} Type (\_ -> Bit) (\_ -> On) x"

private def useValue := "module Reader (V : Value) where
  keep {u : Level} : (%0 A : Type u) -> %1 A -> A
  keep A x = identity {u} A x
  read : Bit
  read = V.view (keep {1} V.A V.value)"

#guard decide (result [spec,impl,useValue,"module Main where
  import Bits as B
  import Reader B as R
  #run R.read"] = some ["On"])

#guard rejects [spec,impl,"module Main where
  import Bits as B
  forge : B.A
  forge = Ur.MkUr {1} Bit"] .typing 4

#guard rejects [spec,impl,"module Main where
  import Bits as B
  #run B.view {0} B.value"] .scope 3

end Linea.Modules.LevelTests
