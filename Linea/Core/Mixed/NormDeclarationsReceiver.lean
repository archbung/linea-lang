import Linea.Core.Mixed.NormResultIndices
import Linea.Core.Mixed.NormOpsBase
import Linea.Core.Mixed.NormOpsArgs
import Linea.Core.Mixed.NormFormationBase
import Linea.Core.Mixed.OfferCodeBase

/-! At every computable index, read the receiver predicate from the
interpretation of the applied receiver type. -/
namespace Linea.Core.Mixed.Marked
open Dispatch
variable {d n : Nat} {ds : Library d} {M : Atoms ds} {B : Receiver d}
  {s : Subst (d+B.arity) (d+n)}

def ReceiverRead (M : Atoms ds) (B : Receiver d) :=
  ∀ {n} (s : Subst (d+B.arity) (d+n)), Fixed s → ParamComp M B.params s →
    ∀ i, actualIndices M B s id i →
    G M (· < B.level) (atIndex (B.head.subst s) i) (receiver (actual M) B s id i)

theorem ReceiverRead.graph (read : ReceiverRead M B) : ReceiverGraph M B := by
  intro n s hs hp i hi
  have g := read s hs hp (Ops.opt i) (Ops.goodDomain hi)
  rw [Ops.useIndex] at g
  exact ⟨_,g⟩

private theorem seedSorted (hb : Block.codata B ∈ ds) (prior : Prior M B.key.level)
    (fixed : Fixed s) (params : ParamComp M B.params s) :
    ∃ P, Top M (seedTy B.index.isSome ((B.index.getD (.univ 0)).subst s) B.level) P := by
  have eq : types ds (Slot.decl (n := 0) B.key.level) =
      B.params.bind (seedTy B.index.isSome (B.index.getD (.univ 0)) B.level) := by
    have e : types ds (Slot.decl (n := 0) B.key.level) = receiverType B :=
      entry (ordered M.load) (List.mem_flatMap.mpr ⟨_,hb,List.mem_cons_self⟩)
    rw [e]
    cases B with
    | mk _ _ _ _ idx _ _ _ _ => cases idx <;> rfl
  obtain ⟨scope,_,h⟩ := Mixed.Real.sorted_entry M.load (Slot.decl (n := 0) B.key.level)
  rw [eq,Slot.decl_rev] at scope
  rw [eq] at h
  obtain ⟨⟨_,der⟩,supp⟩ := openParams _ h (Mixed.Real.earlier_scope scope)
  have g := ((CoveredEnv.start B.params prior fixed params).read der supp).graph
  generalize B.index.isSome = b at g ⊢
  cases b <;> exact ⟨_,G.raise g (fun _ _ => trivial)⟩

/-- The receiver itself is a computable carrier for the generated map.
Its index type is sorted using earlier slots. Each application is then
interpreted by the graph at the corresponding computable index. -/
theorem receiverComp (hb : Block.codata B ∈ ds)
    (prior : Prior M B.key.level) (read : ReceiverRead M B)
    (fixed : Fixed s) (params : ParamComp M B.params s) :
    Comp M (B.head.subst s) (seedTy B.index.isSome ((B.index.getD (.univ 0)).subst s) B.level) := by
  have short (k : Nat) : Short (program ds) B.key.level k := by
    intro E he
    rw [receiver_rigid M.load hb] at he
    contradiction
  have pf {m} {t : Subst (d+B.arity) (d+m)} (ht : Fixed t) (hp : ParamComp M B.params t) :
      Prefix (program ds) B.key.level B.arity (B.head.subst t) := by
    rw [Receiver.head, Core.Parameters.applied, Key.term, Term.subst, ht B.key.level]
    exact hp.prefix B.key (short _)
  have top := seedSorted hb prior fixed params
  cases e : B.index.isSome with
  | false =>
    exact enter (pf fixed params).sn (read s fixed params none (by
      rw [actualIndices,e]; trivial))
  | true =>
    rw [e] at top
    refine introAction (a := (B.index.getD (.univ 0)).subst s) (b := .univ B.level)
      (q := .zero) top (pf fixed params).sn ?_
    intro m r hr x hx _
    have hs := fixedMove fixed hr
    have hp := params.move hr
    have hi : actualIndices M B (fun j => (s j).rename r) id (some x) := by
      simp only [actualIndices,e,indexDomain,Term.rename_id,← Term.rename_subst]
      exact hx
    rw [Term.rename_subst]
    exact enter ((pf hs hp).arg (short _) .zero hx.sn).sn (read _ hs hp (some x) hi)

end Linea.Core.Mixed.Marked
