import Linea.Core.Mixed.ObserveTypedRoll
import Linea.Core.Mixed.ObserveTypedIntro
import Linea.Core.Mixed.ActionTyped

/-! Preservation of both observation equations, including requests whose
reply appears in the successor index. See also `Ready.rollTyped`. -/
namespace Linea.Core.Mixed
open Dispatch Observation
variable {d n : Nat} {ds : Library d} {Γ : Context (d+n)} {B : Receiver d} {I : Intro d}
  {p : Method d B.index.isSome (depth B.arity B.index.isSome) × Nat}
  {A : Term (d+n)} {xs ys : Args (d+n)} {t : Term (d+(depth B.arity B.index.isSome+3))}

/-- The transition and the callback consume the producer's actual index
and seed. Receiver injectivity transports the result to the observer type. -/
theorem Ready.introTyped (w : Ready ds Γ) (hb : Block.codata B ∈ ds)
    (hp : p ∈ B.methods.zipIdx) (hi : I ∈ B.intros)
    (hx : xs.map Prod.fst = observerGrades B) (hy : ys.map Prod.fst = introGrades B)
    (ht : template (catalog ds) B p.1.result I = some t)
    (h : Typed ds Γ (.app p.1.grade (applyArgs p.1.key.term xs) (applyArgs I.key.term ys)) A) :
    Typed ds Γ (introContract B p.2 I t ys) A := by
  obtain ⟨_,_,_,ty,_⟩ := h.app_inv
  obtain ⟨r,J,R,hr,eq,eqR,pr,seed,cb,offerTy⟩ := introProducer w hb hp hi hy ⟨_,ty⟩
  have hm := List.fst_mem_of_mem_zipIdx hp
  obtain ⟨u,sort⟩ := Observation.sorted w hb hm hr pr.ty
  apply reconcile w hb hm hx h hr pr
  rw [answer,resultType_subst hr,eqR] at sort ⊢
  exact introContract_typed w hb hi hm ht hr eq eqR seed cb offerTy sort

end Linea.Core.Mixed
