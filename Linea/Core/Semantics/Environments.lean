import Linea.Core.Semantics.Operations
import Linea.Core.Shape
import Linea.Core.GrowTypes

/-! Realizing parameter telescopes and dependent functions in the graph model. -/
namespace Linea.Core.Semantics

namespace GraphBase
open Operations
open Domain (D Top dom Val H app push node lam readG domG)

def Sorted (a : D) := Top a (dom a)

variable {d n : Nat}

def Prior (Γ : Context d) (e : Val d) (l : Fin d) :=
  ∀ i : Fin d, i.rev.val < l.val → H (e i) (den (Γ i) e)

inductive Fits (g : Val d) : {k : Nat} → Parameters d k → Val (d+k) → Prop where
  | nil : Fits g .nil g
  | snoc {k : Nat} {p : Parameters d k} {e : Val (d+k)} {a : Term (d+k)} {x : D} :
      Fits g p e → H x (den a e) → Fits g (.snoc p a) (push e x)

theorem sortedOf {t a : D} (h : H t a) : Sorted a := by
  obtain ⟨_,g,_⟩ := h
  exact domG g

theorem invert {a b : D} (s : Sorted (node .pi a b)) :
    Sorted a ∧ ∀ x, H x a → Sorted (app b x) := by
  unfold Sorted at s
  generalize dom _ = P at s
  cases s <;> simp only [Domain.atom,Domain.node_eq,reduceCtorEq,true_and,false_and] at * <;>
    try contradiction
  rename_i d f e
  rcases e with ⟨rfl,rfl⟩
  exact ⟨domG d, fun x h => domG (f x ((readG d).mp h))⟩

variable {f x : D} {e : Val n} {a : Term n} {b : Term (n+1)} {q : Grade}

theorem piBody (s : Sorted (den (.pi q a b) e)) (hx : H x (den a e)) :
    Sorted (den b (push e x)) := by
  rw [den] at s
  have h := (invert s).2 x hx
  rw [lamBeta] at h
  exact h

theorem piRead (s : Sorted (den (.pi q a b) e)) :
    H f (den (.pi q a b) e) ↔ ∀ x, H x (den a e) → H (app f x) (den b (push e x)) := by
  rw [den] at s ⊢
  obtain ⟨g,k⟩ := invert s
  simpa only [Domain.F,dom,lamBeta] using
    (readG (t := f) (.pi rfl g k : Top _ _))

theorem piApply (h : H f (den (.pi q a b) e)) (hx : H x (den a e)) :
    H (app f x) (den b (push e x)) :=
  (piRead (sortedOf h)).mp h x hx

theorem piIntro (s : Sorted (den (.pi q a b) e))
    (h : ∀ x, H x (den a e) → Sorted (den b (push e x)) → H (app f x) (den b (push e x))) :
    H f (den (.pi q a b) e) :=
  (piRead s).mpr (fun x hx => h x hx (piBody s hx))

end GraphBase

end Linea.Core.Semantics
