import Linea.Core.Mixed.OfferCodeBase
import Linea.Core.Mixed.GraphObservation
import Linea.Core.Semantics.Introduction

/-! Open the generated operations on arbitrary graph arguments. The
variables in the observation equation stand for the supplied graphs,
including transitions and the state family at its own universe. -/
namespace Linea.Core.Mixed.Real
open Semantics Domain Operations GraphBase GraphBuild
open Dispatch (Args arg parameters)

variable {d n k : Nat} {g : Val d} {e : Val (d+k)} {p : Parameters d k}

def spine {k : Nat} : Parameters d k → Val (d+k) → List D
  | .nil, _ => []
  | .snoc ps _, v => spine ps (fun j => v j.succ) ++ [v 0]

theorem spine_len (p : Parameters d k) (e : Val (d+k)) : (spine p e).length = k := by
  induction p with
  | nil => rfl
  | snoc ps a ih => simp [spine,ih]

theorem spine_get (p : Parameters d k) (e : Val (d+k)) (j : Fin k) :
    (spine p e)[k-1-j.val]? = some (e (Slot.loc j)) := by
  induction p with
  | nil => exact Fin.elim0 j
  | @snoc n ps a ih =>
    rw [spine]
    cases j using Fin.cases with
    | zero =>
      rw [List.getElem?_append_right (by simp [spine_len]),spine_len]
      simp only [Fin.val_zero,Nat.add_sub_cancel,Nat.sub_zero,Nat.sub_self]
      rfl
    | succ j =>
      rw [List.getElem?_append_left (by rw [spine_len]; simp only [Fin.val_succ]; omega)]
      rw [Fin.val_succ,show n+1-1-(j.val+1) = n-1-j.val by omega]
      exact ih (fun j => e j.succ) j

theorem params_feed (fit : Fits g p e) (f : D) :
    params p f (here e) = feed f (spine p e) := by
  induction fit with
  | nil => rfl
  | snoc _ _ ih => rw [spine,feedAppend]; exact congrArg (fun z => app z _) ih

def indices (b : Bool) (i : D) : List D := if b then [i] else []

/-- The roll and the introduction both bind one argument per method.
Each domain is read in the same environment because the suffix is weakened. -/
theorem methodsIntro {α : Type} {e : Val n} {ms : List α} {q : Grade}
    {A : α → Term n} {T : Term n} {f : D}
    (s : Sorted (den (ms.foldr (fun m t => Term.pi q (A m) t.weaken) T) e))
    (h : ∀ ys : List D, ys.length = ms.length →
      (∀ m (j : Nat), ms[j]? = some m → ∃ x, ys[j]? = some x ∧ H x (den (A m) e)) →
      Sorted (den T e) → H (feed f ys) (den T e)) :
    H f (den (ms.foldr (fun m t => Term.pi q (A m) t.weaken) T) e) := by
  induction ms generalizing f with
  | nil =>
    apply h [] rfl _ s
    intro m j hj
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hj
    exact False.elim (Nat.not_lt_zero _ lt)
  | cons a ms ih =>
    rw [List.foldr_cons] at s ⊢
    apply piIntro s
    intro x hx st
    rw [Term.weaken,Operations.rename] at st ⊢
    apply ih st
    intro ys len hs
    apply h (x :: ys) (by rw [List.length_cons,List.length_cons,len])
    intro m j hj
    cases j with
    | zero => cases hj; exact ⟨x,rfl,hx⟩
    | succ j => exact hs m j hj

private theorem represent (gs : List Grade) (ys : List D) {ds : Library d} {codes : Val d}
    (len : ys.length = gs.length) :
    ∃ (v : Val (d+gs.length)) (xs : Args (d+gs.length)),
      Graph.Pinned ds codes v ∧ xs.map Prod.fst = gs ∧ vals v xs = ys := by
  refine ⟨Slot.split (fun j => (ys[j.rev.val]?).getD emp) (Graph.globals ds codes),
    variables d gs, fun j => Slot.split_decl _ _ j, ?_, ?_⟩
  · apply List.ext_getElem
    · simp [variables]
    · intro i hi hj
      simp [variables]
  · apply List.ext_getElem
    · simp [vals,variables,len]
    · intro i hi hj
      simp only [vals,variables,List.getElem_map,List.getElem_ofFn,den,Slot.split_loc,
        Fin.rev_rev,List.getElem?_eq_getElem hj]
      rfl

private theorem argDen {v : Val n} {xs : Args n} {j : Nat} {x : D}
    (h : (vals v xs)[j]? = some x) : den (arg xs j) v = x := by
  rw [vals,List.getElem?_map] at h
  unfold arg
  cases k : xs[j]? with
  | none => rw [k] at h; contradiction
  | some a => rw [k] at h; exact Option.some.inj h

private theorem indexDen {v : Val (d+n)} {xs : Args (d+n)} {B : Receiver d}
    {ys : List D} {i x : D} (len : ys.length = B.arity+1+B.methods.length)
    (h : vals v xs = ys ++ indices B.index.isSome i ++ [x]) :
    vals v (currentIndex B xs) = indices B.index.isSome i := by
  unfold currentIndex indices at *
  split
  · rename_i hi
    simp only [hi,↓reduceIte] at h
    have he : den (arg xs (B.arity+1+B.methods.length)) v = i := by
      apply argDen
      rw [h, List.getElem?_append_left (by simp [len]),
        List.getElem?_append_right (by omega),len,Nat.sub_self]
      rfl
    exact congrArg (fun z => [z]) he
  · rfl

private theorem envDen {v : Val (d+n)} {ds : Library d} {codes : Val d}
    {xs : Args (d+n)} (fit : Fits g p e) (hg : Graph.Pinned ds (n := 0) codes g)
    (hv : Graph.Pinned ds codes v) (i : D) (a : Option (Term (d+k)))
    (h : vals v xs = spine p e ++ indices a.isSome i) :
    (fun j => den (parameters (d := d) (depth k a.isSome) xs j) v) = ext a e i := by
  funext j
  cases j using Slot.cases (d := d) (n := depth k a.isSome) with
  | g j =>
    rw [parameters,Subst.preserves_ofLocals _ _ j,den,hv,← hg,← globalsEq fit]
    cases a with
    | none => rfl
    | some a =>
      change e (Slot.decl j) = push e i (Slot.decl (n := k+1) j)
      rw [Slot.decl_succ]
      rfl
  | l j =>
    rw [parameters,Subst.ofLocals_loc]
    apply argDen
    rw [h]
    cases a with
    | none =>
      rw [show indices (none : Option (Term (d+k))).isSome i = [] from rfl,List.append_nil]
      exact spine_get p e j
    | some a => exact spine_get (.snoc p a) (push e i) j

variable {ds : Library d} {codes : Val d} {B : Receiver d} {I : Intro d}
    {e : Val (d+B.arity)} {ys : List D} {S : D}

def prefixArgs (B : Receiver d) (e : Val (d+B.arity)) (S : D) (ys : List D) :=
  spine B.params e ++ [S] ++ ys

theorem prefix_len (h : ys.length = B.methods.length) :
    (prefixArgs B e S ys).length = B.arity+1+B.methods.length := by
  simp only [prefixArgs,List.length_append,spine_len,List.length_cons,List.length_nil,h]

theorem input_len (h : ys.length = B.methods.length) (i x : D) :
    (prefixArgs B e S ys ++ indices B.index.isSome i ++ [x]).length = (introGrades B).length := by
  simp only [introGrades,List.length_append,prefix_len h,List.length_replicate,indices]
  split <;> rfl

private theorem lastDen {v : Val n} {xs : Args n} {us : List D} {b : Bool} {i x : D}
    (h : vals v xs = us ++ indices b i ++ [x]) :
    den (arg xs (depth us.length b)) v = x := by
  apply argDen
  rw [h, List.getElem?_append_right (by simp only [depth,indices]; split <;> simp),
    show depth us.length b = (us ++ indices b i).length from by
      simp only [depth,indices]; split <;> simp, Nat.sub_self]
  rfl

private theorem earlierArg {v : Val n} {xs : Args n} {us vs : List D} {j : Nat} {x : D}
    (h : vals v xs = us ++ vs) (get : us[j]? = some x) :
    den (arg xs j) v = x := by
  apply argDen
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp get
  rw [h,List.getElem?_append_left bound]
  exact get

/-- The action equation for a single stored response on semantic arguments.
The recursive graph receives the same prefix on every call. -/
theorem responseEq (ok : load ds = true) (hb : Block.codata B ∈ ds)
    (hi : I ∈ B.intros) (fit : Fits g B.params e) (hg : Graph.Pinned ds (n := 0) codes g)
    (len : ys.length = B.methods.length) {j : Nat}
    {m : Method d B.index.isSome (depth B.arity B.index.isSome)}
    (hm : B.methods[j]? = some m) {f : D} (hf : ys[j]? = some f) (i x : D) :
    Graph.response (program ds) m.key.level I.key.level (Graph.limit (Graph.update ds codes))
        (pack (prefixArgs B e S ys ++ indices B.index.isSome i ++ [x])) =
      MapGraph.act (catalog ds) I.level m.result (ext B.index e i) S
        (feed (Graph.globals ds codes I.key.level) (prefixArgs B e S ys))
        (app (feed f (indices B.index.isSome i)) x) := by
  have hj : (m,j) ∈ B.methods.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hm
  obtain ⟨v,xs,hv,hxs,hval⟩ := represent (ds := ds) (codes := codes)
    (introGrades B) _ (input_len (e := e) (S := S) len i x)
  let obs : Args (d+(introGrades B).length) := (observerGrades B).map fun q => (q,.univ 0)
  have ho : obs.map Prod.fst = observerGrades B := by simp [obs,Function.comp_def]
  have a := Graph.observe_action ok hv hb hj hi ho hxs
  rw [Graph.observe ok hv hb hj ho,feedArgs,Key.term,den,hv,Graph.get_intro ok hb hi,
    hval,Graph.feed_intro _ _ _ _ _ (input_len len i x)] at a
  have sel := Graph.project_pack (xs := B.methods.map fun m =>
    Graph.response (program ds) m.key.level I.key.level (Graph.limit (Graph.update ds codes))
      (pack (prefixArgs B e S ys ++ indices B.index.isSome i ++ [x]))) (i := j)
      (x := Graph.response (program ds) m.key.level I.key.level (Graph.limit (Graph.update ds codes))
        (pack (prefixArgs B e S ys ++ indices B.index.isSome i ++ [x]))) (by
      rw [List.getElem?_map,hm]; rfl)
  refine sel.symm.trans (a.trans ?_)
  have plen := prefix_len (e := e) (S := S) len
  have idx := indexDen (B := B) plen hval
  have last := lastDen hval
  rw [plen] at last
  have pref : vals v (xs.take (B.arity+1+B.methods.length)) = prefixArgs B e S ys := by
    rw [vals,List.map_take,← vals,hval,← plen,List.append_assoc,List.take_left]
  have penv : Graph.producerEnv B xs v = ext B.index e i := by
    apply envDen fit hg hv
    rw [vals,List.map_append,← vals,← vals,idx,vals,List.map_take,← vals,hval]
    simp only [prefixArgs,List.append_assoc]
    conv => lhs; lhs; arg 1; rw [← spine_len B.params e]
    rw [List.take_left]
  rw [List.append_assoc] at hval
  have hs : den (arg xs B.arity) v = S := by
    apply earlierArg hval
    rw [prefixArgs,List.getElem?_append_left (by simp [spine_len]),
      List.getElem?_append_right (by simp [spine_len]),spine_len,Nat.sub_self]
    rfl
  have step : den (arg xs (B.arity+1+j)) v = f := by
    apply earlierArg hval
    rw [prefixArgs,List.getElem?_append_right (by simp [spine_len])]
    simpa only [List.length_append,spine_len,List.length_singleton,Nat.add_sub_cancel_left] using hf
  dsimp only
  rw [penv,hs,callback,feedArgs,pref,Key.term,den,hv,Mixed.offer,den,feedArgs,idx,step,last]

end Linea.Core.Mixed.Real
