import Lean
import CoreTests

/-! Verify Core and its tests without importing the standard library. -/
open Lean

run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for mod in env.header.moduleNames do
    if (`Linea.Library).isPrefixOf mod then
      throwError "Unexpected dependency on {mod}"
    unless (`Linea.Core).isPrefixOf mod || (`CoreTests).isPrefixOf mod do continue
    let some i := env.getModuleIdx? mod | throwError "Missing module {mod}"
    count := count + 1
    for decl in env.header.moduleData[i.toNat]!.constNames do
      for ax in ← collectAxioms decl do
        unless ax == `propext || ax == `Quot.sound do
          throwError "{mod}: {decl} depends on {ax}"
  unless (env.getModuleIdx? `Linea.Core).isSome do throwError "Missing Core"
  logInfo m!"Checked {count} Core and test modules"
