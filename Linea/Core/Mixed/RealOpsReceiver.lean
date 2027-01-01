import Linea.Core.Mixed.Cuts
import Linea.Core.Mixed.RealOpsBind
import Linea.Core.Mixed.OfferCodeVector
import Linea.Core.Mixed.OfferCodeStable
import Linea.Core.Mixed.RealData

/-! The receiver code closes over the declared parameters. Its member
graphs expose the same method pack at every depth. -/
namespace Linea.Core.Mixed.Real
open Semantics Domain Operations GraphBase GraphBuild

variable {d : Nat} {cat : Catalog d} {B : Receiver d} {g : Val d} {e : Val (d+B.arity)}

def receiverInterp (cat : Catalog d) (B : Receiver d) (g : Val d) :=
  GraphBuild.bind B.params (fun v =>
    carrier B.index.isSome (Cuts.carrier (offers cat B v))) g

theorem receiverInterp_eq {ds : Library d} (ok : admit ds = true) (hb : Block.codata B ∈ ds)
    {u : Val d} (h : GraphStable.Agree (allowed (n := 0) (fun j => j.val < B.key.level.val)) g u) :
    receiverInterp (catalog ds) B g = receiverInterp (catalog ds) B u := by
  apply GraphStable.bindEq _ _ h
  intro e f ha
  rw [offers_eq ok hb ha]

theorem receiverEval (fit : Fits g B.params e) :
    params B.params (receiverInterp cat B g) (here e) =
      carrier B.index.isSome (Cuts.carrier (offers cat B e)) := by
  apply cancel fit
  intro u hu
  apply carrier_cont
  intro i hi
  exact Cuts.carrier_cont (B := fun t => offers cat B (u t)) (fun hx hj =>
    offers_cont B cat hu hx hj) hi

theorem headDen (fit : Fits g B.params e)
    (shared : g (Slot.decl (n := 0) B.key.level) = receiverInterp cat B g) :
    den B.head e = carrier B.index.isSome (Cuts.carrier (offers cat B e)) := by
  rw [Receiver.head,paramsDen,Key.term,den,globalsEq fit,shared]
  exact receiverEval fit

theorem at_feed (b : Bool) (i f : D) :
    atArg b f i = feed f (indices b i) := by cases b <;> rfl

private theorem skipped (fit : Fits g B.params e) (i f : D) :
    atArg B.index.isSome (params B.params (discard (observerGrades B).length f) (here e)) i = f := by
  rw [at_feed,params_feed fit,← feedAppend]
  have len : (spine B.params e ++ indices B.index.isSome i).length =
      (observerGrades B).length := by
    simp only [observerGrades,List.length_replicate,depth,indices,List.length_append,spine_len]
    split <;> rfl
  rw [← len,discarded]

variable (laws : ∀ e, Fits g B.params e → Cuts.Laws B.level (valid B.index e) (offers cat B e))
include laws

theorem receiverReal (s : Sorted (den (receiverType B) g)) :
    H (receiverInterp cat B g) (den (receiverType B) g) := by
  rw [Observation.receiverEq] at s ⊢
  apply openedIndex s
  intro e fit i hi _
  rw [receiverEval fit,at_carrier (laws e fit).carrierC hi]
  exact (laws e fit).carrierU i hi

variable (shared : g (Slot.decl (n := 0) B.key.level) = receiverInterp cat B g)
include shared

theorem observerReal {m : Method d B.index.isSome (depth B.arity B.index.isSome)} {j : Nat}
    (hm : B.methods[j]? = some m) (s : Sorted (den (observerType cat B m) g)) :
    H (Graph.observer B j) (den (observerType cat B m) g) := by
  rw [Observation.observerEq] at s ⊢
  apply openedIndex s
  intro e fit i hi st
  have h := laws e fit
  apply piIntro st
  intro x hx _
  rw [Observation.domain,domainDen,headDen fit shared,at_carrier h.carrierC hi] at hx
  rw [Graph.observer,skipped fit,beta (Graph.project_cont j Cont.id.l),
    Term.weaken,Operations.rename]
  change H _ (den _ (ext B.index e i))
  rw [answerDen,headDen fit shared]
  exact offers_project (h.small _ h.carrierC h.carrierU i hi) (h.observeH hi hx) hm

/-- Roll stores each supplied graph directly, including any tokens
that are invisible under function application. -/
theorem rollReal (s : Sorted (den (rollType cat B) g)) :
    H (Graph.roll B) (den (rollType cat B) g) := by
  rw [Observation.rollEq] at s ⊢
  apply openedIndex s
  intro e fit i hi st
  have h := laws e fit
  apply methodsIntro st
  intro ys len hs _
  rw [Graph.roll,skipped fit,← len,bundled _ (Graph.store_cont Cont.id),
    Observation.domain,domainDen,headDen fit shared,at_carrier h.carrierC hi]
  apply h.storeH hi
  apply offers_pack (h.small _ h.carrierC h.carrierU i hi) len
  intro m j hj
  obtain ⟨x,hx,hy⟩ := hs m j hj
  rw [answerDen,headDen fit shared] at hy
  exact ⟨x,hx,hy⟩

end Linea.Core.Mixed.Real
