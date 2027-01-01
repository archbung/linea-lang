import Linea.Core.Mixed.Graph
import Linea.Core.Mixed.Static
import Linea.Core.Semantics.Environments

/-! Open soundness uses arbitrary local graphs realizing their
declarations. Every conversion is interpreted by the raw graph
equations at the same pinned global valuation. -/
namespace Linea.Core.Mixed.Real
open Semantics Operations GraphBase
open Domain (D Val H atom lam app push enter piG readG dom fam)
variable {d n m : Nat} {ds : Library d} {codes : Val d} {Γ : Context (d+n)}
  {a t : Term (d+n)} {e : Val (d+n)} {j : Nat}

private def Valid (ds : Library d) (codes : Val d) (Γ : Context (d+n))
    (t a : Term (d+n)) :=
  ∀ {e : Val (d+n)}, Graph.Pinned ds codes e → Operations.Real Γ e → H (den t e) (den a e)

private theorem atU (h : Valid ds codes Γ a (.univ j))
    (p : Graph.Pinned ds codes e) (r : Operations.Real Γ e) :
    H (den a e) (atom (.u j)) := h p r

private theorem into {u : Term (d+(n+1))}
    (h : Valid (n := n+1) ds codes (Context.push Γ a) u (.univ j))
    (p : Graph.Pinned ds codes e) (r : Operations.Real Γ e) :
    ∀ x, H x (den a e) → H (app (lam fun y => den u (push e y)) x) (atom (.u j)) := by
  intro x hx
  rw [lamBeta]
  exact h (p.push x) (r.push hx)

theorem fundamental (ok : load ds = true) (h : Mixed.Typed ds Γ t a) :
    ∀ {e : Val (d+n)}, Graph.Pinned ds codes e → Operations.Real Γ e → H (den t e) (den a e) := by
  change Valid ds codes Γ t a
  induction h with
  | var => exact fun _ r => r _
  | univ => exact fun _ _ => enter (.uni rfl (by exact Nat.lt_succ_self _))
  | conv _ _ c ih _ =>
    intro e p r
    rw [← Graph.conversion ok p c]
    exact ih p r
  | pi _ _ ih jh =>
    intro e p r
    exact enter (piG (atU ih p r) (into jh p r))
  | lam _ _ _ ih jh kh =>
    intro e p r
    rw [den,den]
    refine (readG (piG (atU ih p r) (into jh p r))).mpr ?_
    intro x hx
    simp only [dom,fam,lamBeta]
    exact kh (p.push x) (r.push hx)
  | app _ _ _ _ _ _ kh lh =>
    intro e p r
    rw [den,discharge]
    exact piApply (kh p r) (lh p r)

theorem realImages (ok : load ds = true) {Γ : Context (d+n)} {Δ : Context (d+m)}
    {s : Subst (d+n) (d+m)} {e : Val (d+m)}
    (p : Graph.Pinned ds codes e) (r : Operations.Real Δ e)
    (fix : Fixed s) (im : Mixed.Images ds Γ Δ s) :
    Graph.Pinned ds codes (fun j => den (s j) e) ∧ Operations.Real Γ (fun j => den (s j) e) := by
  constructor
  · intro j
    change den (s (Slot.decl j)) e = _
    rw [fix j]
    exact p j
  · intro j
    rw [← Operations.subst]
    exact fundamental ok (im j) p r

end Linea.Core.Mixed.Real
