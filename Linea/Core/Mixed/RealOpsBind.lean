import Linea.Core.Mixed.RealOpsSpine
import Linea.Core.Mixed.OfferCode
import Linea.Core.Mixed.ObserveTypedTransition
import Linea.Core.Mixed.ObserveTypedObserver

/-! The signature equations separate the optional method index from
the seed family. In particular each transition accepts a fresh index. -/
namespace Linea.Core.Mixed.Real
open Semantics Domain Operations GraphBase GraphBuild
open Observation (formals transition finish)

variable {d k : Nat} {g : Val d} {e : Val (d+k)} {p : Parameters d k}
  {a : Option (Term (d+k))} {cat : Catalog d} {v : Nat} {S i f x : D}

theorem openedIndex {t : Term (d+depth k a.isSome)}
    (s : Sorted (den ((formals p a).bind t) g))
    (h : ∀ e, Fits g p e → ∀ i, valid a e i → Sorted (den t (ext a e i)) →
      H (atArg a.isSome (params p f (here e)) i) (den t (ext a e i))) :
    H f (den ((formals p a).bind t) g) := by
  cases a with
  | none =>
    apply opened s
    intro e fit
    exact h e fit (atom .refl) rfl
  | some A =>
    apply opened (p := p) (t := .pi .zero A t) s
    intro e fit st
    exact piIntro st (fun i hi => h e fit i hi)

theorem domainDen (a : Option (Term (d+k))) (R : Term (d+k)) (e : Val (d+k)) (i : D) :
    den (Receiver.atIndex (d := d) a.isSome R) (ext a e i) =
      atArg a.isSome (den R e) i := by
  cases a with
  | none => rfl
  | some A =>
    change den (.app .zero R.weaken (.var 0)) (push e i) = _
    rw [den,Term.weaken,Operations.rename]
    rfl

theorem underDen (a : Option (Term (d+k))) (R : Term (d+k)) (e : Val (d+k)) (i : D) :
    den (underMethodIndex (d := d) a.isSome R) (ext a e i) = den R e := by
  cases a with
  | none => rfl
  | some A => exact Operations.rename R Fin.succ (push e i)

theorem answerDen (cat : Catalog d) (B : Receiver d) (e : Val (d+B.arity)) (i : D)
    (m : Method d B.index.isSome (depth B.arity B.index.isSome)) :
    den (Observation.answer cat B m) (ext B.index e i) =
      offer cat none m.result (ext B.index e i) (den B.head e) := by
  rw [Observation.answer,den_resultType (fun _ => rfl),underDen]
  rfl

theorem seedAt (hs : H S (den (seedTy a.isSome (a.getD (.univ 0)) v) e))
    (hi : valid a e i) : H (atArg a.isSome S i) (atom (.u v)) := by
  cases a with
  | none => exact hs
  | some A => exact piApply (q := .zero) (a := A) (b := .univ v) hs hi

private theorem shifted (d k : Nat) :
    Fixed (d := d) (n := k) (m := k+1) (fun j => .var j.succ) := by
  intro j
  rw [Slot.decl_succ]
  rfl

theorem transitionApply {m : Method d a.isSome (depth k a.isSome)}
    (hf : H f (den (transition (k := k) cat v a m) (push e S)))
    (hi : valid a e i) (hx : H x (atArg a.isSome S i)) :
    H (app (feed f (indices a.isSome i)) x)
      (offer cat (some v) m.result (ext a e i) S) := by
  cases a with
  | none =>
    rw [transition] at hf
    have h := piApply hf hx
    rw [Term.weaken,Operations.rename] at h
    change H _ (den _ (push e S)) at h
    erw [den_resultType (shifted d k)] at h
    exact h
  | some A =>
    rw [transition] at hf
    have hi' : H i (den (A.subst (fun j => .var j.succ)) (push e S)) := by
      rw [Operations.subst]
      exact hi
    have h := piApply (piApply hf hi') hx
    rw [Term.weaken,Operations.rename] at h
    change H _ (den _ (push (push e S) i)) at h
    erw [den_resultType (shifted d k).lift] at h
    have he : (fun j => den (Subst.lift (fun j : Fin (d+k) => Term.var j.succ) j)
        (push (push e S) i)) = push e i := by
      funext j
      cases j using Fin.cases <;> rfl
    erw [he] at h
    exact h

theorem finishIntro {R : Term (d+k)}
    (s : Sorted (den (finish (d := d) R a) (push e S)))
    (h : ∀ i, valid a e i → ∀ x, H x (atArg a.isSome S i) →
      H (app (atArg a.isSome f i) x) (atArg a.isSome (den R e) i)) :
    H f (den (finish (d := d) R a) (push e S)) := by
  cases a with
  | none =>
    rw [finish] at s ⊢
    apply piIntro s
    intro x hx _
    rw [Term.weaken,Operations.rename,Term.subst_var,Term.weaken,Operations.rename]
    exact h (atom .refl) rfl x hx
  | some A =>
    rw [finish] at s ⊢
    apply piIntro s
    intro i hi st
    apply piIntro st
    intro x hx _
    rw [Operations.subst] at hi
    rw [Term.weaken,Operations.rename,den,Operations.subst,Term.weaken,Operations.rename]
    exact h i hi x hx

end Linea.Core.Mixed.Real
