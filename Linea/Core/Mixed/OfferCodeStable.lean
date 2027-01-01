import Linea.Core.Mixed.OfferCode

/-! Only earlier slots can influence a receiver's method codes.
The dependency for a layer family comes from a resolved demand,
including when there are several intervening request binders. -/
namespace Linea.Core.Mixed.Real
open Semantics Domain Operations GraphStable
variable {d k : Nat} {ds : Library d} {B : Receiver d} {cat : Catalog d}

def Needs (B : Receiver d) (r : Result d B.index.isSome k) : Prop :=
  ∀ i ∈ B.intros, ∀ a, r.demand i.level = some a → a ∈ demands B

theorem method_needs {m : Method d B.index.isSome (depth B.arity B.index.isSome)}
    (hm : m ∈ B.methods) : Needs B m.result :=
  fun i hi _ ha => List.mem_eraseDups.mpr (List.mem_flatMap.mpr
    ⟨i,hi,List.mem_filterMap.mpr ⟨m,hm,ha⟩⟩)

theorem has_intro (ok : receiverOK cat B = true) : ∃ i, i ∈ B.intros := by
  simp only [receiverOK,Bool.and_eq_true] at ok
  have h := ok.1.1.1.1.1.2
  cases he : B.intros with
  | nil => rw [he] at h; contradiction
  | cons i _ => exact ⟨i,.head _⟩

theorem layer_before {l : Layer d k} (ok : receiverOK cat B = true)
    (need : Needs B (.layer l)) (T : Family d) (ht : resolve cat l.target = some T) :
    T.key.level.val < B.key.level.val := by
  obtain ⟨i,hi⟩ := has_intro ok
  obtain ⟨s,t,hr,early⟩ := demand_resolved ok
    (need i hi ⟨l.target,l.source i.level,l.carrier⟩ rfl)
  unfold resolveDemand at hr
  obtain ⟨U,hu,rest⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,hmode,hst⟩ := Option.bind_eq_some_iff.mp rest
  have eq : U = T := Option.some.inj (hu.symm.trans ht)
  subst U
  cases hst
  have own := T.owns (List.mem_of_find?_eq_some hmode)
  exact early T (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl own.symm))) (T.key,T.familyType)
    (List.mem_append_left _ List.mem_cons_self)

private theorem layer_agree {l : Layer d k} {e f : Val (d+k)}
    (ok : receiverOK cat B = true) (need : Needs B (.layer l))
    (good : layerOK cat B.key.level B.index.isSome B.level B.intros l = true)
    (h : Agree (allowed (fun j => j.val < B.key.level.val)) e f) (X : D) :
    layerCode cat none l e X = layerCode cat none l f X := by
  simp only [layerCode,layerId]
  cases ht : resolve cat l.target with
  | none => rfl
  | some T =>
    rw [layerOK,ht] at good
    simp only [Bool.and_eq_true,List.all_eq_true] at good
    have key := h (Slot.decl T.key.level) (by
      rw [allowed,Slot.split_decl]
      exact layer_before ok need T ht)
    have args : l.args.map (fun a => den a e) = l.args.map (fun a => den a f) :=
      List.map_congr_left fun a ha => termEq (earlier_scope (good.1.1.2 a ha)) h
    have sel := good.1.2
    simp only [MapGraph.actuals,args,key]
    cases hs : l.selector with
    | none => rfl
    | some j =>
      rw [hs] at sel
      exact congrArg (app _) (termEq (t := j) (earlier_scope sel) h)

private theorem offer_agree {r : Result d B.index.isSome k} {e f : Val (d+k)}
    (ok : receiverOK cat B = true) (need : Needs B r)
    (good : resultOK cat B.key.level B.level B.intros r = true)
    (h : Agree (allowed (fun j => j.val < B.key.level.val)) e f) (X : D) :
    offer cat none r e X = offer cat none r f X := by
  induction r with
  | fixed a => exact termEq (earlier_scope good) h
  | @direct k i =>
    have eq : ∀ {b : Bool} (i : Index d b k), i.before B.key.level = true →
        GraphCode.index i e = GraphCode.index i f := by
      intro b i hi
      cases i with
      | none => rfl
      | atTerm j => exact termEq (earlier_scope hi) h
    exact congrArg (atArg _ _) (eq i good)
  | layer l => exact layer_agree ok need good h X
  | request q a r ih =>
    obtain ⟨ha,hr⟩ := Bool.and_eq_true_iff.mp good
    rw [offer,offer,termEq (earlier_scope ha) h]
    apply congrArg (node .pi _)
    apply congrArg lam
    funext x
    exact ih need hr (by rw [Uses.push]; exact h.more x)

theorem offers_eq {e f : Val (d+B.arity)} (ok : admit ds = true)
    (hb : Block.codata B ∈ ds)
    (h : Agree (allowed (fun j => j.val < B.key.level.val)) e f) :
    offers (catalog ds) B e = offers (catalog ds) B f := by
  have good := (receiver_formed (loaded ok) hb).1
  funext X i
  apply congrArg vector
  apply List.map_congr_left
  intro m hm
  apply offer_agree good (method_needs hm)
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).2 m hm)).2
  generalize B.index = a
  cases a with
  | none => exact h
  | some =>
    have a := h.more (v := True) i
    rw [← Uses.push] at a
    exact a

end Linea.Core.Mixed.Real
