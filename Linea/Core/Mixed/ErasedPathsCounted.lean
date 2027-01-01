import Linea.Core.Mixed.ErasedPaths
import Linea.Core.Joint

namespace Linea.Core.Mixed.Runtime
open Linea.Core.Runtime (erase funded)

variable {d n k : Nat} {ds : Library d} {x y : Term (d+n)} {u : Budget n}

/-- A paid source path of length k can be simulated in at most k
contractions. Steps in discarded arguments may cost nothing. -/
theorem simulateCounted (ok : admit ds = true) (pay : Usage.Demand (signature ds) x u)
    (p : Counted (Step (program ds)) k x y) :
    ∃ j ≤ k, Counted (Move ds) j (erase x) (erase y) := by
  induction p with
  | nil => exact ⟨0,Nat.le_refl _,.nil⟩
  | snoc p r ih =>
    obtain ⟨j,le,h⟩ := ih pay
    rcases forward ok r (funded (demand_steps (loaded ok) pay p.path)) with e|step
    · exact ⟨j,Nat.le.step le,e ▸ h⟩
    · exact ⟨j+1,Nat.succ_le_succ le,.snoc h step⟩

end Linea.Core.Mixed.Runtime
