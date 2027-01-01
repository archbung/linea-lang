import Linea.Core.Mixed.Joint
import Linea.Core.Mixed.TotalEvaluation
import Linea.Core.Mixed.RuntimeSpine
import Linea.Core.Mixed.RuntimeJoin
import Linea.Core.Mixed.Resumption
import Linea.Core.Mixed.SpecPlan
import Linea.Core.Mixed.Prefix
import Linea.Core.Mixed.ErasedPathsCounted

/-! One declaration library and its compiled program. These exports keep
the caller at the level of declarations. No projection to families takes
place during checking, normalization or execution. -/
namespace Linea.Core
export Mixed (Joint)
namespace Joint
export Mixed.Joint (checked preserve subst)
end Joint

namespace Library
export Mixed (admit load loaded entries types signature program resolveName
  allocated choice catalog ordered typedSN)
export Families (sorted earlier_slot)
variable {d e : Nat}

abbrev resolve := @Mixed.resolveName d
abbrev grow (h : d ≤ e) (ds : Library d) := Mixed.relocate h ds

/-- Data clients can inspect the family attached to each data block. -/
def families (ds : Library d) := (Mixed.catalog ds).map Mixed.Instance.family

/-- Monomorphic declarations are identified by their first slot. -/
def ofFamilies (xs : List (Family d)) : Library d :=
  xs.map fun f => .data ⟨⟨f.key.level.val, []⟩, f⟩

end Library

namespace Checker
export Mixed.Checker (Valid Typing Method Answer SortResult sorted infer inferTotal Judgment
  EqualAt decideCheck decideEqual tryCheck tryCheckWithAdmission tryCheckWithAdmission_eq
  tryEqual certificate_iff check equal
  check_accepted check_rejected equal_accepted equal_rejected
  check_iff_certificate check_iff_no_certificate equal_iff_certificate equal_iff_no_certificate
  Result search normalize unique compare Evaluation evaluate evaluateTotal runTotal runTotal_eq_some
  runTotal_none_iff runTotal_some_iff evaluate_eventually readNat numeral readNumeral readNat_sound
  NatShape)
end Checker

namespace Runtime
export Mixed.Runtime (Strategy Event Store close project projectErase Transition force Tick
  contract tick Trace run reads honors observe observe_path drive observeTotal observeTotal_eq
  observeTotal_eventually observeTotal_sound readBudget honors_iff run_budget observe_budget
  observe_honors erase_numeral numeral_stops numeral_stops_data stoppedNumeral stoppedNat
  Next accessible run_of_accessible run_eventually stoppedAgreement stoppedValue stoppedProducer
  spineTick spineStopped spineRun SpineResult spineRun_sound observeSpine observeSpine_sound closeNat
  Closing closingMatrix observe_stable observe_unique observe_erased observe_source observe_agrees
  observe_eventually Outcome observe_result observe_sound observe_subst Move Moves result residual
  simulate forward confluence continuation observation stop_eq simulateCounted)
end Runtime

namespace Replay
export Mixed.Replay (walk walk_sound walk_complete follow follow_sound follow_complete compare sound complete)
end Replay

namespace Certificate
export Mixed.Certificate (synth complete sound context context_iff verify verify_iff verifyEqual verifyEqual_iff)
end Certificate

end Linea.Core
