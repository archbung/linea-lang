import Linea.Core.Mixed.Prefix

/-! Transport generated types through extension. At a response use
the target family in a stored layer and the source family at the
selected seed level in a transition. Both must already resolve. -/
namespace Linea.Core.Mixed
variable {d e k n : Nat} {b : Bool} {cat : Catalog d} (h : d ≤ e) (extra : Catalog e)

private theorem apply_grow (L : Layer d k) (F : Family d) {s : RowSubst d k n}
    (p : Fixed s) (X : Term (d+n)) :
    (L.apply F s X).grow h =
      (L.grow h).apply (F.grow h) (Subst.grow h s) (X.grow h) := by
  have key : (F.grow h).key = F.key.grow h := by
    obtain ⟨_,_,_,ix,_,_,_,_,_⟩ := F
    cases ix <;> rfl
  have sel : (L.grow h).selector = L.selector.map (Term.grow h) := rfl
  rw [Layer.apply, Layer.apply, sel, key]
  cases L.selector <;>
    simp only [Option.map, Term.grow_app, Dispatch.grow_args, Layer.actuals_grow h L p,
      Term.grow_subst h p, Key.grow_term]

private theorem resultType_grow {boundary : Fin d} {u : Nat} {is : List (Intro d)}
    {r : Result d b k} (ok : resultOK cat boundary u is r = true)
    {v : Option Nat} (seed : ∀ t, v = some t → ∃ i ∈ is, i.level = t)
    ⦃n : Nat⦄ (X : Term (d+n)) {s : RowSubst d k n} (p : Fixed s) :
    (resultType cat v X s r).grow h =
      resultType (cat.map (Instance.grow h) ++ extra) v (X.grow h) (Subst.grow h s) (r.grow h) := by
  induction r generalizing n with
  | fixed => exact Term.grow_subst h p _
  | direct i => exact Dispatch.grow_index h i X p
  | request q a r ih =>
    rw [resultType, Term.grow_pi, Term.grow_subst h p, ih (Bool.and_eq_true_iff.mp ok).2 _ p.lift,
      Term.grow_weaken, Subst.grow_lift]
    rfl
  | layer L =>
    rw [resultOK, layerOK] at ok
    cases ht : resolve cat L.target with
    | none => rw [ht] at ok; contradiction
    | some T =>
      cases v with
      | none =>
        have target : (L.grow h).target = L.target := rfl
        simp only [resultType, Result.grow, ht, target, resolve_grow h cat extra _ ht, apply_grow h L T p]
      | some t =>
        obtain ⟨i,hi,rfl⟩ := seed t rfl
        rw [ht] at ok
        have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i hi
        cases hs : resolve cat (L.source i.level) with
        | none => rw [hs] at good; contradiction
        | some S =>
          have src : (L.grow h).source i.level = L.source i.level := rfl
          simp only [resultType, Result.grow, hs, src, resolve_grow h cat extra _ hs, apply_grow h L S p]

private theorem fold_grow {ms : List (Method d b k)} {a : Term (d+n)} {c : Term (e+n)}
    {p : Method d b k → Term (d+n) → Term (d+n)}
    {q : Method e b k → Term (e+n) → Term (e+n)}
    (start : c = a.grow h)
    (step : ∀ m ∈ ms, ∀ x, q (m.grow h) (x.grow h) = (p m x).grow h) :
    (ms.map (Method.grow h)).foldr q c = (ms.foldr p a).grow h := by
  induction ms with
  | nil => exact start
  | cons m ms ih =>
    rw [List.map_cons, List.foldr_cons, List.foldr_cons,
      ih (fun t ht => step t (List.mem_cons_of_mem _ ht)), step m List.mem_cons_self]

private theorem entry_parts {α : Type} {x y x' y' : α} {a b a' b' : List α}
    (head : x = x') (observers : a = a') (roll : y = y') (intros : b = b') :
    x :: (a ++ y :: b) = x' :: (a' ++ y' :: b') := by
  rw [head, observers, roll, intros]

private theorem growSucc :
    Subst.grow (n := k) (m := k+1) h (fun i => .var i.succ) = fun i => .var i.succ := by
  funext j
  cases j using Slot.cases (d := e) (n := k) with
  | l i =>
    rw [Subst.grow,Subst.ofLocals_loc]
    exact Term.grow_loc h i.succ
  | g i =>
    rw [Subst.grow,Subst.ofLocals,Slot.split_decl,Slot.decl_succ]
    rfl

private theorem head_grow (p : Parameters d k) (key : Key d) :
    (p.applyTo key.term (fun j => .var (Slot.loc j))).grow h =
      (p.grow h).applyTo (key.grow h).term (fun j => .var (Slot.loc j)) := by
  simp only [Parameters.grow_apply, Key.grow_term, Term.grow_loc]

theorem receiver_entries_grow {B : Receiver d} (ok : receiverOK cat B = true) :
    (Block.codata (B.grow h)).entries (cat.map (Instance.grow h) ++ extra) =
      ((Block.codata B).entries cat).map (fun a => (a.1.grow h, a.2.grow (n := 0) h)) := by
  have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨id,key,k,p,ix,u,ms,roll,is⟩ := B
  cases ix <;>
    simp only [Receiver.grow, Block.entries, List.map_cons, List.map_append, List.map_map,
      Function.comp_def] <;>
    apply entry_parts
  case none.head | some.head =>
    simp only [receiverType, carrierType, Parameters.grow_bind, Term.grow_pi] <;> rfl
  case none.observers | some.observers =>
    apply List.map_congr_left
    intro m hm
    have obs := resultType_grow h extra (Bool.and_eq_true_iff.mp (good m hm)).2
      (v := none) (fun _ e => nomatch e)
    simp only [observerType, underIndex, receiverHead, Method.grow, Parameters.grow_bind,
      Term.grow_pi, Term.grow_weaken, Index.applyTo, Term.grow_app, Term.grow_subst h Subst.preserves_id,
      Term.grow_subst h Ren.fixed_succ.images, Parameters.grow_apply, Key.grow_term,
      Term.grow_loc, Subst.grow_id, growSucc]
    first
      | rw (config := {transparency := .default}) [obs _ Subst.preserves_id,
          Term.grow_subst h Subst.preserves_id, head_grow, Subst.grow_id]
      | rw (config := {transparency := .default}) [obs _ Subst.preserves_id.lift,
          Term.grow_subst h Ren.fixed_succ.images, head_grow, growSucc, Subst.grow_lift, Subst.grow_id]
    all_goals rfl
  case none.roll | some.roll =>
    simp only [rollType, underIndex, receiverHead, Parameters.grow_bind, Term.grow_pi,
      Term.grow_subst h Subst.preserves_id, Subst.grow_id]
    congr 3
    apply fold_grow
    · simp only [Index.applyTo, Term.grow_app, Term.grow_subst h Subst.preserves_id,
        Term.grow_subst h Ren.fixed_succ.images, Parameters.grow_apply, Key.grow_term,
        Term.grow_loc, Subst.grow_id, growSucc] <;> rfl
    · intro m hm x
      have obs := resultType_grow h extra (Bool.and_eq_true_iff.mp (good m hm)).2
        (v := none) (fun _ e => nomatch e)
      simp only [Method.grow, Term.grow_pi, Term.grow_weaken]
      first
        | rw (config := {transparency := .default}) [obs _ Subst.preserves_id,
            Term.grow_subst h Subst.preserves_id, head_grow, Subst.grow_id]
        | rw (config := {transparency := .default}) [obs _ Subst.preserves_id.lift,
            Term.grow_subst h Ren.fixed_succ.images, head_grow, growSucc, Subst.grow_lift, Subst.grow_id]
      all_goals rfl
  case none.intros | some.intros =>
    apply List.map_congr_left
    intro i hi
    simp only [introType, Intro.grow, carrierType, Parameters.grow_bind, Term.grow_pi]
    congr 3
    apply fold_grow (n := k+1)
    · simp only [underIndex, receiverHead, Term.grow_pi, Term.grow_weaken, Index.applyTo, Term.grow_app,
        Term.grow_subst h Subst.preserves_id, Term.grow_subst h Ren.fixed_succ.images,
        Parameters.grow_apply, Key.grow_term, Term.grow_loc, Subst.grow_id, growSucc] <;> rfl
    · intro m hm x
      have step := resultType_grow h extra (Bool.and_eq_true_iff.mp (good m hm)).2
        (v := some i.level) (fun _ e => ⟨i,hi,Option.some.inj e⟩)
      simp only [underIndex, Method.grow, Term.grow_pi, Term.grow_weaken, Index.applyTo,
        Term.grow_app, Term.grow_subst h Ren.fixed_succ.images, growSucc]
      first
        | rw (config := {transparency := .default}) [step _ Ren.fixed_succ.images, growSucc]
        | rw (config := {transparency := .default}) [step _ Ren.fixed_succ.images.lift,
            Subst.grow_lift, growSucc]
      all_goals rfl

end Linea.Core.Mixed
