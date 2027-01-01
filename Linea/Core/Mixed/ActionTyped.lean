import Linea.Core.Mixed.ActionTypedDirect
import Linea.Core.Mixed.ActionTypedTemplate
import Linea.Core.Mixed.LayerTyped

/-! Typing the generated action at the producer arguments. An outer request
binds a fresh variable even when the final answer is a fixed function. -/
namespace Linea.Core.Mixed
open Dispatch
variable {d k n : Nat} {ds : Library d} {Γ : Context (d+n)}

/-- A well-formed destination result supplies the sorts under all requests.
The introduction level is independent of the receiver level. -/
theorem action_typed {b : Bool} {res : Result d b k} {s : Subst (d+k) (d+n)}
    {S R g x y J : Term (d+n)} {I : Intro d} {u w : Nat}
    {is : List (Intro d)} {boundary : Fin d}
    (W : Ready ds Γ) (ok : resultOK (catalog ds) boundary u is res = true)
    (hi : I ∈ is) (ha : action (catalog ds) I.level res s S R g x = some y)
    (TS : Typed ds Γ S (seedTy b J I.level)) (TG : Typed ds Γ g (callbackTy b J S R))
    (TX : Typed ds Γ x (resultType (catalog ds) (some I.level) S s res))
    (TR : Typed ds Γ (resultType (catalog ds) none R s res) (.univ w)) :
    Typed ds Γ y (resultType (catalog ds) none R s res) := by
  induction res generalizing n w with
  | fixed a =>
    rw [action] at ha
    cases ha
    exact TX
  | direct i =>
    rw [action] at ha
    cases ha
    exact direct_typed (i := i) (s := s) W TS TG TX
  | layer L =>
    exact layerAction_typed (L := L) (s := s) W ok hi ha TS TG TX TR
  | request q a rest ih =>
    rw [action] at ha
    obtain ⟨body, mapped, hbody⟩ := Option.bind_eq_some_iff.mp ha
    cases hbody
    rw [resultType] at TR TX ⊢
    obtain ⟨_,_,ha,hr⟩ := TR.pi_inv
    have hs := TS.weaken (a.subst s)
    have hg := TG.weaken (a.subst s)
    rw [seedTy_weaken] at hs
    rw [callbackTy_weaken] at hg
    exact .lam ha hr (ih (n := n+1) (W.push ha) (Bool.and_eq_true_iff.mp ok).2
      mapped hs hg (W.fresh TX) hr)

/-- The actual contractum has the selected observer type at the producer's
parameters and index. No typing premise is needed for the generated body. -/
theorem introContract_typed {B : Receiver d} {I : Intro d}
    {m : Method d B.index.isSome (depth B.arity B.index.isSome)}
    {j : Nat} {ys : Args (d+n)} {t : Term (d+(depth B.arity B.index.isSome+3))}
    {r : Subst (d+depth B.arity B.index.isSome) (d+n)} {R J : Term (d+n)} {w : Nat}
    (W : Ready ds Γ) (hb : Block.codata B ∈ ds) (hi : I ∈ B.intros) (hm : m ∈ B.methods)
    (ht : template (catalog ds) B m.result I = some t) (hr : Fixed r)
    (eq : parameters (d := d) (depth B.arity B.index.isSome)
      (ys.take B.arity ++ currentIndex B ys) = r)
    (eqR : (underMethodIndex (d := d) B.index.isSome
      (B.params.applyTo B.key.term (fun i => .var (Slot.loc i)))).subst r = R)
    (TS : Typed ds Γ (arg ys B.arity) (seedTy B.index.isSome J I.level))
    (TG : Typed ds Γ (callback B I ys) (callbackTy B.index.isSome J (arg ys B.arity) R))
    (TX : Typed ds Γ (offer B j ys)
      (resultType (catalog ds) (some I.level) (arg ys B.arity) r m.result))
    (TR : Typed ds Γ (resultType (catalog ds) none R r m.result) (.univ w)) :
    Typed ds Γ (introContract B j I t ys) (resultType (catalog ds) none R r m.result) := by
  have ok := (receiver_formed W.load hb).1
  have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 m hm
  exact action_typed W (Bool.and_eq_true_iff.mp valid).2 hi
    (template_action ht hr eq eqR j) TS TG TX TR

end Linea.Core.Mixed
