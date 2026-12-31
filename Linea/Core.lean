import Linea.Core.Levels
import Linea.Core.Resolve
import Linea.Core.SpecializeReduction
import Linea.Core.Normalization
import Linea.Core.Reducibility
import Linea.Core.Generate
import Linea.Core.Checker
import Linea.Core.Decision
import Linea.Core.Agreement
import Linea.Core.Evaluate
import Linea.Core.TotalEvaluation
import Linea.Core.Numerals
import Linea.Core.Observe
import Linea.Core.RuntimeExecution
import Linea.Core.RuntimeSpine
import Linea.Core.RuntimeJoin
import Linea.Core.Joint
import Linea.Core.LiteralSoundness
import Linea.Core.RuntimeNumerals
import Linea.Core.Certificate
import Linea.Core.Preservation
import Linea.Core.Canonical
import Linea.Core.ExtendTyping
import Linea.Core.Positivity
import Linea.Core.LiteralStrengthening
import Linea.Core.Semantics

/-! # Reading Core

Start with `Joint.checked` in Joint.lean. Pick a field of `Joint` and follow
its proof below the statement. File names here are relative to Linea/Core/.

* Syntax. `Term` in Syntax.lean counts variables in scope. `Grade` in Grade.lean
  records how often an input can be used. See [Core syntax](../docs/explicit-core.md).
* Declarations. Follow `Family` in Family.lean to `Library.admit` in
  Admission.lean. See [declarations](../docs/declarations.md).
* Checking. For `accepted`, follow `Checker.check_accepted` to `Checker.check`
  in Decision.lean, then `decideCheck` in Checker.lean.
  See [checking](../docs/checking.md).
* Evaluation. For `evaluates`, follow `Checker.runTotal` to `evaluateTotal`
  in TotalEvaluation.lean. The bounded evaluator is in Evaluate.lean.
* Metatheory. For `residual` and `terminates`, see `Checks.preserve` in
  Preservation.lean and `Library.typedSN` in Normalization.lean. For `sem`,
  see `GraphReal.typing` in Semantics/Soundness.lean.
  See [metatheory](../docs/metatheory.md).
* Runtime. For `simulate`, follow `Runtime.simulateCounted` to `forward`
  in ErasedPaths.lean. For `observe`, see `observeTotal_sound` in
  RuntimeExecution.lean and the [runtime guide](../docs/runtime.md).
-/
