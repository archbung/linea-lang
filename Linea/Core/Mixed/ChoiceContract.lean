import Linea.Core.Mixed.ChoiceSpines
import Linea.Core.Mixed.MapDemand

/-! Apply the generated map at the actual callback and transition offer. -/
namespace Linea.Core.Mixed
open Dispatch Usage
variable {d n : Nat} {ds : Library d} {B : Receiver d} {I : Intro d}
  {p : Method d B.index.isSome (depth B.arity B.index.isSome) × Nat}
  {t : Term (d+(depth B.arity B.index.isSome+3))} {ys : Args (d+n)} {u : Budget n}

/-- The payment of the introduction itself covers the generated
contractum for each method, including after aliasing its arguments.
The observer and any surrounding context are separate obligations. -/
theorem introContract_demand (ok : load ds = true) (hb : Block.codata B ∈ ds)
    (hp : p ∈ B.methods.zipIdx) (hi : I ∈ B.intros)
    (ht : template (catalog ds) B p.1.result I = some t)
    (hy : ys.map Prod.fst = introGrades B)
    (pay : Usage.Demand (signature ds) (applyArgs I.key.term ys) u) :
    Usage.Demand (signature ds) (introContract B p.2 I t ys) u := by
  obtain ⟨a,b,hg,hx,fit⟩ := intro_budget (ordered ok) hb hi hy (List.snd_lt_of_mem_zipIdx hp) pay
  unfold introContract
  apply Paid.widen _ fit
  apply applyTemplate_demand ok hb (List.fst_mem_of_mem_zipIdx hp) hi ht _ _ hg hx
  exact Subst.preserves_ofLocals _ _

end Linea.Core.Mixed
