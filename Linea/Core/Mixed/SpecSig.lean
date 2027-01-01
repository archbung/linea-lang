import Linea.Core.Mixed.SpecSigLayout
import Linea.Core.Mixed.SpecActionArgs

/-! `entries_map` specializes each generated type in place. A layer uses
the target family in an observation and the source family of the chosen
seed in a transition. Receiver validation supplies both lookups. -/
namespace Linea.Core.Mixed.Spec
variable {d k n : Nat} {b : Bool} {f : Nat → Nat} {cat : Catalog d}

private theorem apply_map (f : Nat → Nat) (L : Layer d k) (F : Family d)
    (s : RowSubst d k n) (X : Term (d+n)) :
    (L.apply F s X).levels f = (layer f L).apply (Specialize.family f F)
      (Specialize.images f s) (X.levels f) := by
  have sel : (layer f L).selector = L.selector.map (Term.levels f) := rfl
  rw [Layer.apply, Layer.apply, sel, family_key]
  cases L.selector <;>
    simp only [Option.map, Term.levels, applyArgs_map, actuals_map, Specialize.subst] <;> rfl

private theorem resultType_map (h : Stable f cat)
    {boundary : Fin d} {u : Nat} {is : List (Intro d)} {r : Result d b k}
    (ok : resultOK cat boundary u is r = true)
    {v : Option Nat} (seed : ∀ t, v = some t → ∃ i ∈ is, i.level = t)
    ⦃n : Nat⦄ (X : Term (d+n)) (s : RowSubst d k n) :
    (resultType cat v X s r).levels f =
      resultType (cat.map (inst f)) (v.map f) (X.levels f) (Specialize.images f s) (result f r) := by
  induction r generalizing n with
  | fixed => exact Specialize.subst _ _ _
  | direct => exact Specialize.applyIndex _ _ _ _
  | request q a r ih =>
    rw [resultType, Term.levels, Specialize.subst, ih (Bool.and_eq_true_iff.mp ok).2,
      Specialize.weaken, Specialize.lift]
    rfl
  | layer L =>
    rw [resultOK, layerOK] at ok
    cases ht : resolve cat L.target with
    | none => rw [ht] at ok; contradiction
    | some T =>
      cases v with
      | none =>
        have target : (layer f L).target = ident f L.target := rfl
        simp only [resultType, result, ht, Option.map, target, h.resolveAt ht, apply_map]
      | some t =>
        obtain ⟨i,hi,rfl⟩ := seed t rfl
        rw [ht] at ok
        have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i hi
        cases hs : resolve cat (L.source i.level) with
        | none => rw [hs] at good; contradiction
        | some S =>
          simp only [resultType, result, hs, Option.map, source, h.resolveAt hs, apply_map]

private theorem fold_map {ms : List (Method d b k)} {a c : Term n}
    {p q : Method d b k → Term n → Term n}
    (start : c = a.levels f)
    (step : ∀ m ∈ ms, ∀ x, q (method f m) (x.levels f) = (p m x).levels f) :
    (ms.map (method f)).foldr q c = (ms.foldr p a).levels f := by
  induction ms with
  | nil => exact start
  | cons m ms ih =>
    rw [List.map_cons, List.foldr_cons, List.foldr_cons,
      ih (fun t ht => step t (List.mem_cons_of_mem _ ht)), step m List.mem_cons_self]

private theorem entry_parts {α : Type} {x y x' y' : α} {a b a' b' : List α}
    (head : x = x') (observers : a = a') (roll : y = y') (intros : b = b') :
    x :: (a ++ y :: b) = x' :: (a' ++ y' :: b') := by
  rw [head, observers, roll, intros]

private theorem receiver_entries (h : Stable f cat) {B : Receiver d}
    (ok : receiverOK cat B = true) :
    (Block.codata (receiver f B)).entries (cat.map (inst f)) =
      ((Block.codata B).entries cat).map (fun a => (a.1, a.2.levels f)) := by
  have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨id,key,k,p,ix,u,ms,roll,is⟩ := B
  cases ix <;>
    simp only [receiver, Block.entries, List.map_cons, List.map_append, List.map_map,
      Function.comp_def] <;>
    apply entry_parts
  case none.head | some.head =>
    simp only [receiverType, carrierType, Specialize.bind, Term.levels]
  case none.observers | some.observers =>
    apply List.map_congr_left
    intro m hm
    have obs := resultType_map h (Bool.and_eq_true_iff.mp (good m hm)).2
      (v := none) (fun _ e => nomatch e)
    simp only [observerType, underIndex, receiverHead, method, Specialize.bind, Term.levels,
      Specialize.weaken, Specialize.subst, Specialize.applyParams, Specialize.applyIndex]
    rw (config := {transparency := .default}) [obs, Specialize.subst, Specialize.applyParams]
    try rw (config := {transparency := .default}) [Specialize.lift]
    rfl
  case none.roll | some.roll =>
    simp only [rollType, underIndex, receiverHead, Specialize.bind, Term.levels, Specialize.subst]
    congr 3
    apply fold_map
    · simp only [Specialize.applyIndex, Specialize.subst, Specialize.applyParams]
      rfl
    · intro m hm x
      have obs := resultType_map h (Bool.and_eq_true_iff.mp (good m hm)).2
        (v := none) (fun _ e => nomatch e)
      simp only [method, Term.levels, Specialize.weaken]
      rw (config := {transparency := .default}) [obs, Specialize.subst, Specialize.applyParams]
      try rw (config := {transparency := .default}) [Specialize.lift]
      rfl
  case none.intros | some.intros =>
    apply List.map_congr_left
    intro i hi
    simp only [introType, introSlot, carrierType, Specialize.bind, Term.levels]
    congr 3
    apply fold_map
    · simp only [underIndex, receiverHead, Term.levels, Specialize.weaken, Specialize.applyIndex,
        Specialize.subst, Specialize.applyParams]
      rfl
    · intro m hm x
      have step := resultType_map h (Bool.and_eq_true_iff.mp (good m hm)).2
        (v := some i.level) (fun _ e => ⟨i,hi,Option.some.inj e⟩)
      simp only [underIndex, method, Term.levels, Specialize.weaken, Specialize.subst,
        Specialize.applyIndex]
      rw (config := {transparency := .default}) [step]
      try rw (config := {transparency := .default}) [Specialize.lift]
      rfl

variable {ds : Library d}

theorem entries_map (h : Stable f (catalog ds))
    (ok : ds.all (fun b => match b with
      | .data _ => true
      | .codata B => receiverOK (catalog ds) B) = true) :
    entries (table f ds) = (entries ds).map (fun a => (a.1, a.2.levels f)) := by
  rw [entries, catalog_table, table, List.flatMap_map, entries, List.map_flatMap]
  unfold List.flatMap
  apply congrArg List.flatten
  apply List.map_congr_left
  intro b hb
  cases b with
  | data a => exact Specialize.entries f a.family
  | codata B => exact receiver_entries h (B := B) (List.all_eq_true.mp ok _ hb)

theorem types_map (h : Stable f (catalog ds))
    (ok : ds.all (fun b => match b with
      | .data _ => true
      | .codata B => receiverOK (catalog ds) B) = true) :
    types (table f ds) = fun i => (types ds i).levels f := by
  funext i
  simp only [types, entries_map h ok, List.getElem?_map]
  cases (entries ds)[i.rev.val]? with
  | none => exact congrArg Term.univ h.zero.symm
  | some => rfl

end Linea.Core.Mixed.Spec
