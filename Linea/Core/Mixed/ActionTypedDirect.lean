import Linea.Core.Mixed.ActionTypedBase
import Linea.Core.Mixed.Static
import Linea.Core.Telescope

/-! A fresh argument opens the actual dependent codomain. At an indexed
successor, regularity of the offered state supplies the index argument. -/
namespace Linea.Core.Mixed
variable {d n k : Nat} {ds : Library d} {Γ : Context (d+n)}

theorem Ready.fresh {a x : Term (d+n)} {q : Grade} {B : Term (d+(n+1))}
    (w : Ready ds Γ) (hx : Typed ds Γ x (.pi q a B)) :
    Typed ds (n := n+1) (Context.push Γ a) (.app q x.weaken (.var 0)) B := by
  obtain ⟨_,ht⟩ := hx.regular w.valid
  obtain ⟨_,_,ha,_⟩ := ht.pi_inv
  have hv : Typed ds (n := n+1) (Context.push Γ a) (.var 0) a.weaken := .var
  have hf : Typed ds (n := n+1) (Context.push Γ a) x.weaken
      (.pi q a.weaken (B.rename (Ren.lift Fin.succ))) := hx.weaken a
  have app := (w.push ha).apply hf hv (.refl _)
  have cancel : (B.rename (Ren.lift Fin.succ)).instantiate (.var 0) = B := by
    rw [Term.instantiate, Term.subst_rename]
    refine Eq.trans ?_ B.subst_var
    apply congrArg (fun r => B.subst r)
    funext i
    cases i using Fin.cases <;> rfl
  rwa [cancel] at app

theorem direct_typed {v : Nat} {b : Bool} {J S R g x : Term (d+n)}
    {s : Subst (d+k) (d+n)} {i : Index d b k} (w : Ready ds Γ)
    (hs : Typed ds Γ S (seedTy b J v)) (hg : Typed ds Γ g (callbackTy b J S R))
    (hx : Typed ds Γ x (i.applyTo S s)) :
    Typed ds Γ (.app .one (i.applyTo g s) x) (i.applyTo R s) := by
  have h : Typed ds Γ (i.applyTo g s)
      (.pi .one (i.applyTo S s) (i.applyTo R s).weaken) := by
    cases i with
    | none => exact hg
    | atTerm j =>
      change Typed ds Γ S (.pi .zero J (.univ v)) at hs
      change Typed ds Γ g (.pi .zero J (.pi .one (.app .zero S.weaken (.var 0))
        (Term.app .zero R.weaken (.var 0)).weaken)) at hg
      obtain ⟨_,ht⟩ := hx.regular w.valid
      obtain ⟨_,_,hf,hj,_⟩ := Typed.app_inv ht
      have eq := (Typed.unique w hf hs).pi_inj (disjoint w.load)
      simpa only [Index.applyTo, Term.open_pi, Term.open_app, Term.open_var,
        Term.instantiate_weaken, Term.subst_weaken, Term.subst, Term.open_weak,
        Fin.cases_zero] using w.apply hg hj eq.2.1
  simpa only [Term.instantiate_weaken] using w.apply h hx (.refl _)

end Linea.Core.Mixed
