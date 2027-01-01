import Linea.Core.Mixed.MarkLayerBase
import Linea.Core.Mixed.MarkFields

/-! Layer tests are indexed by the same constructor spine before
and after changing the predicate. Only the row interpretation varies. -/
namespace Linea.Core.Mixed.Marked
open Dispatch (Args parameters arg)
variable {d n m k : Nat} {ds : Library d} {M : Ordinary (program ds)} {I : Indices d n}
  {X : FamilyAt d n} {b : Bool} {D : Family d} {L : Layer d k}
  {s t : Subst (d+k) (d+n)} {R x : Term (d+n)} {r : Ren (d+n) (d+m)}

private theorem parameterConv (e : Related ds s t) (L : Layer d k) (R : Term (d+n))
    (a : Nat) : Related ds (parameters a (L.actuals s R)) (parameters a (L.actuals t R)) := by
  have rel : ArgsRel (Conv (program ds)) (L.actuals s R) (L.actuals t R) := by
    have append (us : List (Term (d+k))) (xs ys : Args (d+n))
        (h : ArgsRel (Conv (program ds)) xs ys) :
        ArgsRel (Conv (program ds))
          (us.map (fun u => (Grade.zero,u.subst s)) ++ xs)
          (us.map (fun u => (Grade.zero,u.subst t)) ++ ys) := by
      induction us with
      | nil => exact h
      | cons u us ih => exact .cons (e.sub u) ih
    simp only [Layer.actuals, ← List.map_take, ← List.map_drop, List.append_assoc,
      List.singleton_append]
    apply append
    refine .cons (.refl _) ?_
    simpa only [List.append_nil] using append (L.args.drop L.carrier) [] [] .nil
  have atArg {xs ys : Args (d+n)} (h : ArgsRel (Conv (program ds)) xs ys) (i : Nat) :
      Conv (program ds) (arg xs i) (arg ys i) := by
    induction h generalizing i with
    | nil => exact .refl _
    | cons p _ ih => cases i; exact p; exact ih _
  intro i
  cases i using Slot.cases (d := d) (n := a) with
  | l j =>
    simp only [parameters, Subst.ofLocals_loc]
    exact atArg rel _
  | g j =>
    simp only [parameters, Subst.ofLocals, Slot.split_decl]
    exact .refl _

private theorem applyConv (len : L.args.length + 1 = D.arity) (e : Related ds s t)
    (R : Term (d+n)) : Conv (program ds) (L.apply D s R) (L.apply D t R) := by
  have h := (parameterConv e L R D.arity).sub (D.head D.key)
  rw [Layer.head_actual D D.key len,Layer.head_actual D D.key len] at h
  unfold Layer.apply
  cases L.selector with
  | none => exact h
  | some i => exact .app _ h (e.sub i)

private theorem paramMove {a : Nat} (p : LocalRen r) (ys : Args (d+n)) :
    (fun i => (parameters a ys i).rename r) = parameters a (renameArgs r ys) := by
  simpa only [Term.rename_eq_subst,renameArgs,Dispatch.replace] using
    Dispatch.parameters_subst (k := a) p.fixed.images ys

private theorem actualMove (r : Ren (d+n) (d+m)) (L : Layer d k)
    (s : Subst (d+k) (d+n)) (R : Term (d+n)) :
    renameArgs r (L.actuals s R) = L.actuals (fun i => (s i).rename r) (R.rename r) := by
  simpa only [Term.rename_eq_subst,renameArgs,Dispatch.replace] using
    Layer.actuals_subst (σ := fun i => Term.var (r i)) L s R

private theorem applyMove (p : LocalRen r) (L : Layer d k) (D : Family d)
    (s : Subst (d+k) (d+n)) (R : Term (d+n)) :
    (L.apply D s R).rename r = L.apply D (fun i => (s i).rename r) (R.rename r) := by
  unfold Layer.apply
  cases L.selector <;> simp only [Term.rename_eq_subst,Term.subst,Term.subst_subst,
    Dispatch.apply_subst, Layer.actuals_subst, Key.term, p.fixed D.key.level]

/-- The same visible arguments are tested at every depth. No choice
of witness for a row can depend on the depth. -/
theorem layerInter (Y : Nat → FamilyAt d n) :
    layer M (inter Y) b L D s R x ↔ ∀ l, layer M (Y l) b L D s R x := by
  constructor
  · intro h l
    exact ⟨h.1,fun a ys ha gs p row hm => (rowAt_inter Y).mp (h.2 a ys ha gs p row hm) l⟩
  · intro h
    exact ⟨(h 0).1,fun a ys ha gs p row hm =>
      (rowAt_inter Y).mpr fun l => (h l).2 a ys ha gs p row hm⟩

private theorem markRows {a : D.Ctor} {row : ResponseRow d D.index.isSome b D.arity}
    (hm : mark b L.carrier D a = some row) :
    markFields b (D.arity - 1 - L.carrier) (fixedSlot L.carrier D.arity) a.fields = some row := by
  unfold mark at hm
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp hm
  exact h

/-- At full membership, the marked carrier in the expected parameters
is exactly R. Each marked test then recovers its ordinary field test,
including the comparison of the actual result head with the expected one. -/
theorem layerFull (h : LayerForm M I b L D s R) :
    layer M (full M R) b L D s R x ↔ M.Comp x (L.apply D s R) := by
  have slot : ∀ i : Fin (d+D.arity), i.val = D.arity - 1 - L.carrier →
      parameters D.arity (L.actuals s R) i = R :=
    fun i hi => ((Layer.actual_pair h.len h.bound s R R).2 i hi).1
  rw [h.data x]
  constructor
  · intro hx
    refine ⟨hx.1,?_⟩
    intro a ys ha gs p
    have mem := List.mem_of_find?_eq_some ha
    obtain ⟨row,hm⟩ := h.marks a mem
    exact (rowAt_full (markRows hm) slot (h.rows a mem row hm)).mp (hx.2 a ys ha gs p row hm)
  · intro hx
    refine ⟨hx.1,?_⟩
    intro a ys ha gs p row hm
    exact (rowAt_full (markRows hm) slot (h.rows a (List.mem_of_find?_eq_some ha) row hm)).mpr
      (hx.2 a ys ha gs p)

private theorem transfer (h : LayerForm M I b L D s R) (h' : LayerForm M I b L D t R)
    (good : Good (program ds) I X) (e : Related ds s t) (hx : layer M X b L D s R x) :
    layer M X b L D t R x := by
  refine ⟨hx.1,?_⟩
  intro a ys ha gs p row hm
  have mem := List.mem_of_find?_eq_some ha
  have arg := rowAt_conv (h.rows a mem row hm) (h'.rows a mem row hm) good
    (hx.2 a ys ha gs p row hm) (parameterConv e L R D.arity)
  exact rowAt_transport arg (.refl _) (applyConv h.len e R)

theorem layerConv (h : LayerForm M I b L D s R) (tform : LayerForm M I b L D t R)
    (good : Good (program ds) I X) (e : ∀ i, Conv (program ds) (s i) (t i)) :
    layer M X b L D s R = layer M X b L D t R := by
  funext x
  exact propext ⟨transfer h tform good e,transfer tform h good (fun i => (e i).symm)⟩

/-- Reflect each reachable constructor along the renaming. The original
spine determines both the field tests and the actual result head. -/
theorem layerMove (h : LayerForm M I b L D s R) (good : Good (program ds) I X)
    (hx : layer M X b L D s R x) (p : LocalRen r) :
    layer M (FamilyAt.move X r) b L D (fun i => (s i).rename r) (R.rename r) (x.rename r) := by
  refine ⟨p.sn hx.1,?_⟩
  intro a ys ha gs path row hm
  obtain ⟨zs,q,rfl⟩ := p.reflect path
  simp only [renameArgs,List.map_map] at gs
  have fields := rowAt_move (h.rows a (List.mem_of_find?_eq_some ha) row hm) good
    (hx.2 a zs ha gs q row hm) p
  rw [paramMove p,actualMove r,Term.rename_subst,paramMove p,applyMove p] at fields
  simpa only [renameArgs,List.map_drop] using fields

end Linea.Core.Mixed.Marked
