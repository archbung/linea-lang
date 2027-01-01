import Linea.Core.Mixed.NormOpsBodies
import Linea.Core.Mixed.NormOpsSpine
import Linea.Core.Mixed.NormResult

/-! All slots of an admitted receiver, given only the interpretation of
earlier entries and the receiver node at computable indices. -/
namespace Linea.Core.Mixed.Marked
variable {d : Nat} {ds : Library d} {M : Atoms ds} {B : Receiver d}

theorem codataSlot (ok : admit ds = true) (hb : Block.codata B ∈ ds)
    (prior : Prior M B.key.level) (read : ReceiverRead M B)
    (reads : ∀ D, Declared ds D → D.key.level.val < B.key.level.val → Reads M D)
    {k : Key d} {T : Term d} (row : (k,T) ∈ (Block.codata B).entries (catalog ds))
    (g : ∃ P, Top M (n := 0) T P) : Comp M (n := 0) k.term T := by
  refine receiverEntry M hb read.graph (Ops.bodies hb ?_ read) row g
  constructor
  · intro n s hs hp i hi a ha
    exact resultForm ok hb prior reads hs hp hi ha (v := none) (by simp)
      (receiverComp hb prior read hs hp)
  · intro n s hs hp i hi a ha I hI S hS
    exact resultForm ok hb prior reads hs hp hi ha (v := some I.level)
      (fun _ eq => ⟨I,hI,Option.some.inj eq⟩) hS

end Linea.Core.Mixed.Marked
