import Linea.Core.Mixed.LayerTypedAlign
import Linea.Core.Mixed.LayerTypedMotive
import Linea.Core.Mixed.DataTypedRecovery

/-! Finish the elimination at the actual selector. Its typing follows from
the type of the source layer, which may have an open index. -/
namespace Linea.Core.Mixed.Layer
open Dispatch
variable {d n k : Nat} {ds : Library d} {Γ : Context (d+n)} {L : Layer d k}
  {s : Subst (d+k) (d+n)} {S R f x : Term (d+n)} {D T : Family d}

theorem finish {u : Nat} (w : Ready ds Γ) (len : L.args.length + 1 = D.arity)
    (sel : L.selector.isSome = D.index.isSome) (hq : D.scrut = .one)
    (hA : Typed ds Γ (applyArgs D.key.term (L.actuals s S))
      (sortAt D.universeLevel (D.index.map (Term.subst (parameters D.arity (L.actuals s S))))))
    (hf : Typed ds Γ f (D.result (parameters D.arity (L.actuals s S))
      (motive (D.index.map (Term.subst (parameters D.arity (L.actuals s S))))
        (applyArgs D.key.term (L.actuals s S)) (applyArgs T.key.term (L.actuals s R)))))
    (hx : Typed ds Γ x (L.apply D s S)) (hB : Typed ds Γ (L.apply T s R) (.univ u)) :
    Typed ds Γ (.app .one (match L.selector with
      | none => f
      | some i => .app .zero f (i.subst s)) x) (L.apply T s R) := by
  rw [D.result_eq, head_actual D D.key len s S, hq] at hf
  let a := parameters D.arity (L.actuals s S)
  let A := applyArgs D.key.term (L.actuals s S)
  let B := applyArgs T.key.term (L.actuals s R)
  have p : Principal ds Γ A (familyAt D.universeLevel a D.index) := by
    have ty : Typed ds Γ A (familyAt D.universeLevel a D.index) := by
      cases e : D.index <;> rw [e] at hA <;> exact hA
    exact ⟨ty, Typed.unique w ty⟩
  have same : Related ds a a := fun _ => .refl _
  unfold Layer.apply at hx hB ⊢
  cases e : D.index <;> cases j : L.selector <;> rw [e, j] at sel <;> try contradiction
  · rw [e] at hf p
    rw [j] at hx hB
    have ty := w.recurse (o := none) .none same (.refl A) (fun _ => p) hf hx
    exact .conv ty hB (motive_beta_none A B x).symm
  · rename_i J i
    rw [e] at hf p
    rw [j] at hx hB
    have ty := w.recurse (o := some J) (.atTerm (i.subst s)) same (.refl A)
      (fun _ => p) hf hx
    exact .conv ty hB (motive_beta_some (J.subst a) A B (i.subst s) x).symm

end Linea.Core.Mixed.Layer
