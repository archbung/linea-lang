import Linea.Core.Mixed.NormOpsDepth
import Linea.Core.Mixed.NormOpsObserve
import Linea.Core.Mixed.NormOpsFold

/-! The optional current index of an introduction follows all transitions.
Under the final seed binder every preceding argument is transported by
the same local renaming, even when two arguments become identical. -/
namespace Linea.Core.Mixed.Marked
open Dispatch Observation
variable {d k n m : Nat} {ds : Library d} {B : Receiver d} {M : Atoms ds}

private theorem finishAction {f S R : Term (d+n)} {s : Subst (d+k) (d+n)}
    {a : Option (Term (d+k))}
    (hf : HeadSN (program ds) f)
    (g : ∃ P, Top M (callbackTy a.isSome ((a.getD (.univ 0)).subst s) S R) P)
    (body : ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → ∀ i : Index d a.isSome m,
      GoodAt M (fun j => (s j).rename r) a i → ∀ x,
      Comp M x (applyArgs (S.rename r) (suffix i)) →
      Comp M (.app .one (applyArgs (f.rename r) (suffix i)) x)
        (applyArgs (R.rename r) (suffix i))) :
    Comp M f (callbackTy a.isSome ((a.getD (.univ 0)).subst s) S R) := by
  have sn := hf id .id [] (by simp)
  rw [Term.rename_id] at sn
  cases a with
  | none =>
    simp only [callbackTy,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at g ⊢
    refine introAction g sn ?_
    intro m r hr x hx _
    rw [Term.rename_weaken,Term.instantiate_weaken]
    exact body r hr .none trivial x hx
  | some J =>
    simp only [callbackTy,Option.isSome_some,Option.getD_some,↓reduceIte] at g ⊢
    refine introAction g sn ?_
    intro m r hr i hi gi
    have si := hf r hr [(.zero,i)] (by
      intro z hz
      cases List.mem_singleton.mp hz
      exact hi.sn)
    have eq (Y : Term (d+n)) :
        ((Term.app .zero Y.weaken (.var 0)).rename (Ren.lift r)).instantiate i =
          .app .zero (Y.rename r) i := by
      rw [Term.rename,Term.rename_weaken,Term.rename,Term.instantiate,Term.subst]
      exact congrArg (fun t => Term.app .zero t i) (Term.instantiate_weaken _ _)
    rw [Term.rename, Term.rename_weaken, Term.instantiate, Term.subst, Term.subst_weaken] at gi ⊢
    change ∃ P, Top M (.pi .one (((Term.app .zero S.weaken (.var 0)).rename (Ren.lift r)).instantiate i)
      (((Term.app .zero R.weaken (.var 0)).rename (Ren.lift r)).instantiate i).weaken) P at gi
    change Comp M _ (.pi .one (((Term.app .zero S.weaken (.var 0)).rename (Ren.lift r)).instantiate i)
      (((Term.app .zero R.weaken (.var 0)).rename (Ren.lift r)).instantiate i).weaken)
    rw [eq,eq] at gi ⊢
    refine introAction gi si ?_
    intro l v hv x hx _
    have h := hi.move hv
    rw [Term.rename_rename,Term.rename_subst] at h
    rw [Term.rename,Term.rename_rename] at hx
    rw [Term.rename,Term.rename_rename,Term.rename_weaken,Term.instantiate_weaken,
      Term.rename,Term.rename_rename]
    exact body (v ∘ r) (compose (r := r) (s := v) hr hv) (.atTerm (i.rename v)) h x hx

open Ops

private theorem afterMethods (hb : Block.codata B ∈ ds) (body : ReceiverBodies M B)
    {I : Intro d} (hi : I ∈ B.intros) {s : Subst (d+B.arity) (d+n)}
    {S : Term (d+n)} {fs : Args (d+n)} (ts : Transitions M B I s S fs)
    (g : ∃ P, Top M (callbackTy B.index.isSome ((B.index.getD (.univ 0)).subst s)
      S (B.head.subst s)) P) :
    Comp M (applyArgs I.key.term (pre B s S fs))
      (callbackTy B.index.isSome ((B.index.getD (.univ 0)).subst s) S (B.head.subst s)) := by
  have hf : HeadSN (program ds) (applyArgs I.key.term (pre B s S fs)) := by
    refine rigidArgs (introRigid M.load hb hi) ?_
    intro z hz
    simp only [pre,List.mem_append,List.mem_singleton] at hz
    rcases hz with (h|rfl)|h
    · exact paramsSN ts.params z h
    · exact ts.seed.sn
    · exact slotSN (ms := B.methods) ts.grades (fun a j hj => (ts.steps a j hj).sn) z h
  refine finishAction hf g ?_
  intro m r hr i hi' x hx
  have t := ts.move hr
  rw [renArgs _ _ hr,preMove,← Dispatch.append,Term.rename_subst]
  exact body.intro _ t.fixed t.params I hi _ t.seed _ t.grades t.steps i hi' x hx

private theorem introSlot (hb : Block.codata B ∈ ds) (body : ReceiverBodies M B)
    {I : Intro d} (hi : I ∈ B.intros)
    (g : ∃ P, Top M (n := 0) (introType (catalog ds) B I) P) :
    Comp M (n := 0) I.key.term (introType (catalog ds) B I) := by
  have miss := introRigid M.load hb hi
  rw [introEq] at g ⊢
  refine introParams M _ _ I.key g (by intro _ _ D e; rw [miss] at e; contradiction) ?_
  intro n s hs h gt
  have pf : HeadSN (program ds) (many .zero I.key.term (B.params.values s)) :=
    rigidArgs miss (paramsSN h)
  rw [Term.subst] at gt ⊢
  have sn := pf id .id [] (by simp)
  rw [Term.rename_id] at sn
  refine introAction gt sn ?_
  intro m r hr S hS top
  rw [Term.rename_subst,seedSubst] at hS
  rw [Term.rename_subst,← Subst.lift_rename,Term.open_sub] at top ⊢
  refine methodFold (M := M) (n := m) (k := B.arity+1) B.methods .many
    (transition (k := B.arity) (catalog ds) I.level B.index)
    (finish (d := d) B.head B.index) (HeadSN.app (HeadSN.move pf hr) .zero hS.sn) top ?_
  intro j v hv fs gs steps last
  let t := fun i => (s i).rename r
  have env : (fun l => (Slot.cons S t l).rename v) =
      Slot.cons (S.rename v) (fun l => (t l).rename v) := by
    funext l
    cases l using Fin.cases <;> rfl
  unfold t at env
  erw [env] at steps last ⊢
  rw [finishSubst] at last ⊢
  rw [Term.rename, manyMove, valuesMove, Key.term, Term.rename, hr.fixed,
    manyMove, valuesMove, Term.rename, hv.fixed]
  have seed := seedMove hS hv
  rw [Term.rename_subst] at seed
  have done := afterMethods hb body hi
    (s := fun i => (t i).rename v) (S := S.rename v) (fs := fs)
    ⟨fixedMove (fixedMove hs hr) hv,(h.move hr).move hv,seed,gs,steps⟩ last
  rw [pre,Dispatch.append,Dispatch.append] at done
  exact done

/-- Apply the appropriate introduction argument to the actual allocated
entry. The slot's type has already been interpreted from earlier slots. -/
theorem receiverEntry (M : Atoms ds) (hb : Block.codata B ∈ ds) (graph : ReceiverGraph M B)
    (body : ReceiverBodies M B) {key : Key d} {A : Term d}
    (mem : (key,A) ∈ (Block.codata B).entries (catalog ds))
    (g : ∃ P, Top M (n := 0) A P) : Comp M (n := 0) key.term A := by
  rw [Block.entries,List.mem_cons,List.mem_append,List.mem_cons] at mem
  rcases mem with e|mem|e|mem
  · cases e
    exact receiverSlot hb graph g
  · obtain ⟨m,hm,e⟩ := List.mem_map.mp mem
    cases e
    exact observerSlot hb body hm g
  · cases e
    exact rollSlot hb body g
  · obtain ⟨I,hi,e⟩ := List.mem_map.mp mem
    cases e
    exact introSlot hb body hi g

end Linea.Core.Mixed.Marked
