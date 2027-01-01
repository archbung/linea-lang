import Linea.Core.Mixed.NormDeclarationsData
import Linea.Core.Mixed.NormDeclarationsOrder
import Linea.Core.Mixed.NormDeclarationsReceiver
import Linea.Core.Mixed.NormOps
import Linea.Core.Mixed.NormResult

/-! Build the interpretation for an admitted mixed table. The receiver
node uses the ordinary domains of its methods. Its recursive positions
refer to the indexed fixed point at the same parameters. -/
namespace Linea.Core.Mixed.Marked
variable {d : Nat} {ds : Library d} {B : Receiver d}

theorem receiverRead (ok : admit ds = true) (hb : Block.codata B ∈ ds)
    (prior : Prior (model (loaded ok)) B.key.level) : ReceiverRead (model (loaded ok)) B := by
  intro n s hs hp i hi
  let M := model (loaded ok)
  let R : Rel d := fun {_} => G M (· < B.level)
  have node : Node ds R (atIndex (B.head.subst s) i) (receiver (actual M) B s id i) :=
    .recv hb hs (allMethods ok hb prior hs hp) hi (.refl _)
  exact G.baseOf (R := R) node (fun v => v)

/-- Every generated entry is computable at its declared type. Each
layer refers to a data block before the receiver. Restrict the induction
hypothesis again to interpret that block at the actual layer arguments. -/
theorem allSlots (ok : admit ds = true) : Declarations (model (loaded ok)) := by
  apply declarationsByBlock
  intro b hb k A row prior g
  cases b with
  | data a => exact dataEntry ok (D := a.family) ⟨_,hb,rfl⟩ row prior g
  | codata B =>
    refine codataSlot ok hb prior (receiverRead ok hb prior) ?_ row g
    intro D hd lt
    exact reads ok hd (fun j hj => prior j (Nat.lt_trans hj lt))

end Linea.Core.Mixed.Marked
