import Linea.Core.Mixed.MarkLayerBase
import Linea.Core.Mixed.MarkDispatchData
import Linea.Core.Mixed.LayerTypedMotive

/-! Formation normalizes the erased arguments, selector and motive.
Rigidity recovers both the actual parameter conversion and the
selector conversion at a visible constructor. -/
namespace Linea.Core.Mixed.Marked
open Dispatch (Args head applyArgs parameters uniform many)
variable {d k n : Nat} {ds : Library d} {b : Bool} {I : Indices d n}
  {M : Ordinary (program ds)} {L : Layer d k} {D T : Family d}
  {s : Subst (d+k) (d+n)} {S R : Term (d+n)}

theorem LayerForm.head (h : LayerForm M I b L D s S) :
    StronglyNormalizing (program ds) (applyArgs D.key.term (L.actuals s S)) := by
  have sn := M.sn h.form
  unfold Layer.apply at sn
  split at sn
  · exact sn
  · exact sn.left

theorem LayerForm.headSN (h : LayerForm M I b L D s S) {key : Key d}
    (inactive : lookup (program ds) key.level = none) :
    HeadSN (program ds) (applyArgs key.term (L.actuals s S)) := by
  intro m r p ys sy
  rw [Term.rename_eq_subst,Dispatch.apply_subst,Key.term,Term.subst,p.fixed key.level,
    ← Dispatch.append]
  apply (prefixOfArgs (l := key.level) _ _).sn
  · intro z hz
    rcases List.mem_append.mp hz with left|right
    · obtain ⟨a,mem,rfl⟩ := List.mem_map.mp left
      have moved := p.sn ((snSpine h.head).2 a mem)
      rw [Term.rename_eq_subst] at moved
      exact moved
    · exact sy _ right
  · intro r e
    rw [inactive] at e
    contradiction

private theorem fresh (ok : load ds = true) (h : LayerForm M I b L D s S) :
    StronglyNormalizing (program ds) (n := n+1)
      (.app .zero (applyArgs D.key.term (L.actuals s S)).weaken (.var 0)) := by
  refine h.headSN (key := D.key) (h.loaded.family ok) (m := n+1) Fin.succ .weaken [(.zero,.var 0)] ?_
  intro z hz
  cases List.mem_singleton.mp hz
  exact snCandidate.loc (d := d) (n := n+1) 0

theorem motiveSN (ok : load ds = true) (hs : LayerForm M I b L D s S)
    (ht : LayerForm M I b L T s R) :
    StronglyNormalizing (program ds)
      (Layer.motive (D.index.map (Term.subst (parameters D.arity (L.actuals s S))))
        (applyArgs D.key.term (L.actuals s S)) (applyArgs T.key.term (L.actuals s R))) := by
  cases e : D.index with
  | none => exact snLam _ hs.head (LocalRen.weaken.sn ht.head)
  | some a =>
    exact snLam _ (M.sn (hs.index a e))
      (snLam _ (fresh ok hs) (LocalRen.weaken.sn (fresh ok ht)))

theorem LayerForm.actualGrades (h : LayerForm M I b L D s S) :
    (L.actuals s S).map Prod.fst = List.replicate D.arity Grade.zero := by
  have eq : ∀ (ts : List (Term (d+n))),
      (uniform .zero ts).map Prod.fst = List.replicate ts.length Grade.zero := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      rw [List.length_cons,List.replicate_succ,← ih]
      rfl
  have size : ∀ {a} (ps : Parameters d a) (t : Subst (d+a) (d+n)), (ps.values t).length = a := by
    intro a ps
    induction ps with
    | nil => intro; rfl
    | snoc ps a ih => intro; rw [Parameters.values,List.length_append,ih,List.length_singleton]
  rw [← Layer.actual_values D.params h.len,eq,size]


/-- Cancel the source family and recover the erased selector. -/
private theorem cancel {t u : Subst (d+D.arity) (d+n)}
    (ok : load ds = true) (decl : Declared ds D) (ht : Fixed t) (hu : Fixed u)
    {x y : Term (d+n)}
    (e : Conv (program ds) (.app .zero ((D.head D.key).subst t) x)
      (.app .zero ((D.head D.key).subst u) y)) :
    Related ds t u ∧ Conv (program ds) x y := by
  have miss := decl.family ok
  rw [D.head_sub _ ht,D.head_sub _ hu,many,many] at e
  have p : Conv (program ds)
      (applyArgs (head D.key.level) (uniform .zero (D.params.values t) ++ [(.zero,x)]))
      (applyArgs (head D.key.level) (uniform .zero (D.params.values u) ++ [(.zero,y)])) := by
    rw [Dispatch.append,Dispatch.append]
    exact e
  obtain ⟨r,tail⟩ := Parameters.inject D.params ht hu (Conv.apps_inj (disjoint ok) miss miss p).2
  cases tail with | cons same _ => exact ⟨r,same⟩

theorem recoverHead (ok : load ds = true) (hs : LayerForm M I b L D s S)
    {ys : Args (d+n)} (i : Index d D.index.isSome n)
    (e : Conv (program ds) (i.applyTo ((D.head D.key).subst (parameters D.arity ys)) Term.var)
      (L.apply D s S)) :
    Conv (program ds) ((D.head D.key).subst (parameters D.arity ys))
      (applyArgs D.key.term (L.actuals s S)) := by
  have sel := hs.sel
  unfold Layer.apply at e
  generalize D.index.isSome = c at i sel
  cases i <;> cases j : L.selector <;> rw [j] at sel e <;> try contradiction
  · exact e
  · rw [← Layer.head_actual D D.key hs.len] at e ⊢
    exact (cancel ok hs.loaded (Subst.preserves_ofLocals _ _) (Subst.preserves_ofLocals _ _) e).1.sub _

theorem transferSelector (ok : load ds = true) (hs : LayerForm M I b L D s S)
    (i : Index d D.index.isSome n)
    (e : Conv (program ds) (i.applyTo (applyArgs D.key.term (L.actuals s S)) Term.var)
      (L.apply D s S)) :
    Conv (program ds) (i.applyTo (applyArgs T.key.term (L.actuals s R)) Term.var)
      (L.apply T s R) := by
  have sel := hs.sel
  unfold Layer.apply at e ⊢
  generalize D.index.isSome = c at i sel
  cases i <;> cases j : L.selector <;> rw [j] at sel e <;> try contradiction
  · exact .refl _
  · rw [← Layer.head_actual D D.key hs.len] at e
    exact .app _ (.refl _) (cancel ok hs.loaded (Subst.preserves_ofLocals _ _)
      (Subst.preserves_ofLocals _ _) e).2

end Linea.Core.Mixed.Marked
