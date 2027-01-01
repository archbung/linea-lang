import Linea.Core.Mixed.RealPrefix
import Linea.Core.Public
import Linea.Core.Mixed.ExtendTyping
import Linea.Core.Mixed.PrefixNormal
import Linea.Core.Mixed.LibraryFacts
import Linea.Core.Levels
import Linea.Core.Resolve
import Linea.Core.SpecializeReduction
import Linea.Core.Reducibility
import Linea.Core.Generate
import Linea.Core.Checker
import Linea.Core.Decision
import Linea.Core.Joint
import Linea.Core.LiteralSoundness
import Linea.Core.Certificate
import Linea.Core.Preservation
import Linea.Core.ExtendTyping
import Linea.Core.Positivity
import Linea.Core.LiteralStrengthening
import Linea.Core.Semantics

/-! # Reading Core

Start with `Joint.checked` in Mixed/Joint.lean. Public.lean exports
the operations for a single library of data and codata blocks.

* Syntax and usage. Follow `Term` in Syntax.lean and `Grade` in Grade.lean.
* Admission. Mixed/Declaration.lean defines the blocks.
  Mixed/Validation.lean checks allocation, formation and admissibility.
* Checking. Mixed/Decision.lean decides the judgment including usage.
  Mixed/Certificate.lean checks replay evidence for the same judgment.
* Evaluation. Mixed/TotalEvaluation.lean uses strong normalization from
  Mixed/Normalization.lean. Mixed/Resources.lean proves preservation.
* Semantics. Mixed/Real.lean interprets open terms in realizing environments.
* Execution. Mixed/RuntimeExecution.lean and Mixed/Resumption.lean
  connect the selective evaluator to finite observations.
-/
