import Linea.Core.Mixed.RealOpsIntro
import Linea.Core.Mixed.OfferCodeLaws

/-! Realize the actual slots of an admitted receiver once all earlier
entries are interpreted. The method laws apply to every fitted parameter
valuation and every valid index. -/
namespace Linea.Core.Mixed.Real
open Semantics GraphBase Domain Operations
variable {d : Nat} {ds : Library d} {codes : Val d} {B : Receiver d}

theorem codataReal (ok : admit ds = true) (hb : Block.codata B ∈ ds)
    (dc : DataCodes ds (world ds codes))
    (rc : codes B.key.level = receiverInterp (catalog ds) B (world ds codes))
    {k : Key d} {T : Term d} (row : (k,T) ∈ (Block.codata B).entries (catalog ds))
    (p : Prior (types ds) (world ds codes) B.key.level)
    (s : Sorted (den T (world ds codes))) :
    H (world ds codes (Slot.decl (n := 0) k.level)) (den T (world ds codes)) := by
  refine receiverEntries (loaded ok) hb rc ?_ row s
  exact fun _ fit _ hm _ hj => method_laws ok hb dc p fit hm hj

end Linea.Core.Mixed.Real
