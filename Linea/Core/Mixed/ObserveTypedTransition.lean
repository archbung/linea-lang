import Linea.Core.Mixed.ActionTypedBase
import Linea.Core.Mixed.ObserveTypedIntroArgs

/-! Before the methods are applied, every transition has its own index
binder. At the last two producer arguments the same actual index and seed
open both the callback type and the selected transition type. -/
namespace Linea.Core.Mixed.Observation
open Dispatch
variable {d n k : Nat} {ds : Library d} {Γ : Context (d+n)} {B : Receiver d}
  {s : Subst (d+k) (d+n)} {I : Intro d} {S g f x : Term (d+n)}

def finish (R : Term (d+k)) (a : Option (Term (d+k))) : Term (d+k+1) :=
  match a with
  | none => .pi .one (.var 0) (R.weaken.subst Term.var).weaken
  | some J => .pi .zero (J.subst (fun i => .var i.succ))
      (.pi .one (.app .zero (.var 1) (.var 0))
        (Term.app .zero (R.weaken.subst (fun i => .var i.succ)) (.var 0)).weaken)

def transition (cat : Catalog d) (v : Nat) :
    (a : Option (Term (d+k))) → Method d a.isSome (depth k a.isSome) → Term (d+k+1)
  | none, m => .pi .one (.var 0)
      (resultType (k := k) (n := k+1) cat (some v) (.var 0) (fun i => .var i.succ) m.result).weaken
  | some J, m => .pi .zero (J.subst (fun i => .var i.succ))
      (.pi .one (.app .zero (.var 1) (.var 0))
        (resultType (k := k+1) (n := k+2) cat (some v) (.var 1)
          (Subst.lift (fun i => .var i.succ)) m.result).weaken)

theorem introEq (cat : Catalog d) (B : Receiver d) (I : Intro d) :
    introType cat B I = B.params.bind
      (.pi .zero (seedTy B.index.isSome (B.index.getD (.univ 0)) I.level)
        (B.methods.foldr (fun m t =>
          Term.pi .many (transition (k := B.arity) cat I.level B.index m) t.weaken)
          (finish (d := d) B.head B.index))) := by
  cases B with
  | mk id key k params index level methods roll intros => cases index <;> rfl

theorem seedSubst (a : Option (Term (d+k))) (v : Nat) :
    (seedTy a.isSome (a.getD (.univ 0)) v).subst s =
      seedTy a.isSome ((a.getD (.univ 0)).subst s) v := by
  cases a <;> rfl

theorem finishSubst (R : Term (d+k)) (a : Option (Term (d+k))) :
    (finish (d := d) R a).subst (Slot.cons S s) =
      callbackTy a.isSome ((a.getD (.univ 0)).subst s) S (R.subst s) := by
  have cancel : R.weaken.subst (Slot.cons S s) = R.subst s := by
    rw [Term.weaken,Term.subst_rename]
    rfl
  cases a with
  | none =>
    rw [finish,Term.subst,Term.subst_var,Term.subst_weaken,cancel]
    rfl
  | some J =>
    rw [finish,← Term.rename_eq_subst R.weaken]
    change (Term.pi .zero _ (Term.pi .one _
      (Term.app .zero R.weaken.weaken (.var 0)).weaken)).subst (Slot.cons S s) = _
    simp only [Term.subst,Term.subst_subst,Term.subst_weaken,cancel]
    rfl

private theorem feed (w : Ready ds Γ) {U V D : Term (d+n)}
    (hg : Principal ds Γ g (.pi .one U V.weaken)) (hf : Typed ds Γ f (.pi .one U D.weaken))
    (hx : Has ds Γ (.app .one g x)) :
    Principal ds Γ (.app .one g x) V ∧ Typed ds Γ (.app .one f x) D := by
  obtain ⟨tx,pr⟩ := hg.advance w hx
  have offer := w.apply hf tx (.refl _)
  rw [Term.instantiate_weaken] at offer pr
  exact ⟨pr,offer⟩

theorem transitionTyped (w : Ready ds Γ) (hs : Fixed s)
    (R : Term (d+k)) (v : Nat) (a : Option (Term (d+k)))
    (m : Method d a.isSome (depth k a.isSome)) (i : Index d a.isSome n)
    (hg : Principal ds Γ g
      (callbackTy a.isSome ((a.getD (.univ 0)).subst s) S (R.subst s)))
    (hf : Typed ds Γ f ((transition (k := k) (catalog ds) v a m).subst (Slot.cons S s)))
    (hx : Has ds Γ (.app .one (applyArgs g (suffix i)) x)) :
    Principal ds Γ (.app .one (applyArgs g (suffix i)) x)
      ((Receiver.atIndex (d := d) a.isSome R).subst (extend s i)) ∧
    Typed ds Γ (.app .one (applyArgs f (suffix i)) x)
      (resultType (catalog ds) (some v) S (extend s i) m.result) := by
  have hS : Fixed (d := d) (n := k+1) (Slot.cons S s) := extended_fixed hs (.atTerm S)
  cases a with
  | none =>
    cases i
    erw [transition,Term.subst,Term.subst_weaken,resultType_subst hS] at hf
    exact feed w hg hf hx
  | some J =>
    cases i with
    | atTerm z =>
      change Principal ds Γ g (.pi .zero (J.subst s)
        (.pi .one (.app .zero S.weaken (.var 0))
          (Term.app .zero (R.subst s).weaken (.var 0)).weaken)) at hg
      change Has ds Γ (.app .one (.app .zero g z) x) at hx
      obtain ⟨tz,gz⟩ := hg.advance w hx.fn
      rw [Term.open_pi,Term.open_app,Term.instantiate_weaken,Term.open_var,
        Term.subst_weaken,Term.subst,Term.open_weak] at gz
      change Principal ds Γ (.app .zero g z) (.pi .one (.app .zero S z)
        (Term.app .zero (R.subst s) z).weaken) at gz
      rw [transition,Term.subst,Term.subst_subst] at hf
      have fz := w.apply hf tz (.refl _)
      erw [Term.open_sub,Term.subst,Term.subst_weaken,
        resultType_subst (extended_fixed hS (.atTerm z))] at fz
      have comp : (fun j : Fin (d+k+1) =>
          (Subst.lift (fun i : Fin (d+k) => Term.var i.succ) j).subst
            (Slot.cons z (Slot.cons S s))) = Slot.cons z s := by
        funext j
        cases j using Fin.cases <;> rfl
      erw [comp] at fz
      have result := feed w gz fz hx
      have eq : (Receiver.atIndex (d := d) true R).subst (extend s (.atTerm z)) =
          Term.app .zero (R.subst s) z := by
        change (Term.app .zero R.weaken (.var 0)).subst (Slot.cons z s) = _
        rw [Term.subst,Term.weaken,Term.subst_rename]
        rfl
      exact ⟨eq.symm ▸ result.1,result.2⟩

end Linea.Core.Mixed.Observation
