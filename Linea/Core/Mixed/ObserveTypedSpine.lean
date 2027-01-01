import Linea.Core.Mixed.ObserveTypedArgs
import Linea.Core.Mixed.Static

/-! Invert an operation's erased prefix, then each of its stored methods
or transitions. Later domains skip the binder for each earlier method. -/
namespace Linea.Core.Mixed.Observation
open Dispatch
variable {d k n : Nat} {ds : Library d} {Γ : Context (d+n)} {xs : Args (d+n)}
  {s : Subst (d+k) (d+n)}

theorem fixed (xs : Args (d+n)) : Fixed (parameters (d := d) k xs) := by
  unfold parameters
  exact Subst.preserves_ofLocals _ _

theorem prefixTyped (w : Ready ds Γ) (p : Parameters d k)
    {key : Key d} {A : Term (d+k)} (mem : (key,p.bind A) ∈ entries ds)
    (hx : xs.map Prod.fst = List.replicate k .zero) (h : Has ds Γ (applyArgs key.term xs)) :
    Principal ds Γ (applyArgs key.term xs) (A.subst (parameters k xs)) := by
  have e := env_of_grades p hx
  apply Eq.mp (congrArg (fun ys => Principal ds Γ (applyArgs key.term ys)
    (A.subst (parameters k xs))) e)
  apply Parameters.principal w p (fixed xs) mem
  unfold many
  rw [e]
  exact h

theorem methodSpine {α : Type} (w : Ready ds Γ) {ms : List α} (q : Grade)
    (D : α → Term (d+k)) (A : Term (d+k)) {f : Term (d+n)}
    (h : Principal ds Γ f
      ((ms.foldr (fun m a => Term.pi q (D m) a.weaken) A).subst s))
    (hx : xs.map Prod.fst = List.replicate ms.length q)
    (hx' : Has ds Γ (applyArgs f xs)) :
    Principal ds Γ (applyArgs f xs) (A.subst s) ∧
    ∀ {j m}, ms[j]? = some m → Typed ds Γ (arg xs j) ((D m).subst s) := by
  induction ms generalizing xs f with
  | nil =>
    simp only [List.length_nil,List.replicate_zero,List.map_eq_nil_iff] at hx
    subst xs
    exact ⟨h,by simp⟩
  | cons m ms ih =>
    rw [List.length_cons,List.replicate_succ] at hx
    cases xs with
    | nil => contradiction
    | cons pair xs =>
      obtain ⟨g,z⟩ := pair
      obtain ⟨rfl,tail⟩ := List.cons.inj hx
      rw [List.foldr_cons,Term.subst,Term.subst_weaken] at h
      change Has ds Γ (applyArgs (.app _ f z) xs) at hx'
      obtain ⟨hz,rest⟩ := h.advance w hx'.head
      rw [Term.instantiate_weaken] at rest
      obtain ⟨p,typed⟩ := ih rest tail hx'
      refine ⟨p,?_⟩
      intro j m' hj
      cases j with
      | zero => cases hj; exact hz
      | succ j => exact typed hj

end Linea.Core.Mixed.Observation
