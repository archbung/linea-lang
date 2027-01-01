import Linea.Core.Mixed.NormFormationBase
import Linea.Core.Mixed.ActionTypedBase

/-! A layer parameter can be the receiver being formed. Require its
sort but use only ordinary parameters in later domain computations. -/
namespace Linea.Core.Mixed.Marked
variable {d k n : Nat} {ds : Library d}

structure Scoped (M : Atoms ds) (x : Nat) (ok : Fin (d+k) → Bool) (p : Fin (d+k) → Prop)
    (Γ : Context (d+k)) (e : Subst (d+k) (d+n)) (b : Bool) (J : Term (d+n)) : Prop where
  visible : CoveredEnv M Γ e (fun i => p i ∧ ok i = true)
  slot : ∀ i : Fin (d+k), i.val = x → ∃ l, (Γ i).subst e = seedTy b J l

end Linea.Core.Mixed.Marked
