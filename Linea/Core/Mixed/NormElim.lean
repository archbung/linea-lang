import Linea.Core.Mixed.NormDispatchElim
import Linea.Core.Mixed.NormFormationReads

/-! Introduce a selected eliminator at its generated Π type. The arguments
arrive under independent local renamings. At the final scrutinee, the
constructor prefix accounts for every method slot required by dispatch. -/
namespace Linea.Core.Mixed.Marked
open Dispatch Indexed

namespace Elimination

variable {d n m : Nat} {ds : Library d} {M : Atoms ds}
  {D : Family d} {r : Rule d} {ρ : Ren (d+n) (d+m)}
  {s : Subst (d+D.arity) (d+n)} {P : Term (d+n)}
  {ms ps : List (Term (d+n))} {cs : List D.Ctor}

def branch (D : Family d) (s : Subst (d+D.arity) (d+n)) (P : Term (d+n))
    (a : D.Ctor) : Term (d+n) :=
  D.method (HeadAt D s) P ((D.head a.key).subst s) s a.fields

theorem branchRename (a : D.Ctor) :
    (branch D s P a).rename ρ =
      branch D (fun i => (s i).rename ρ) (P.rename ρ) a := by
  unfold branch HeadAt
  rw [Term.rename_eq_subst, Family.method_subst, Term.subst_subst, Term.subst_subst]
  simp only [← Term.rename_eq_subst]

theorem methodsRename :
    (D.methods s P cs).rename ρ =
      D.methods (fun i => (s i).rename ρ) (P.rename ρ) cs := by
  rw [Term.rename_eq_subst, Family.methods_subst]
  simp only [← Term.rename_eq_subst]

/-- The consumed method arguments match the corresponding constructor prefix. -/
structure Supplied (M : Atoms ds) (D : Family d) (s : Subst (d+D.arity) (d+n))
    (P : Term (d+n)) (cs : List D.Ctor) (ms : List (Term (d+n))) : Prop where
  len : ms.length = cs.length
  atSlot : ∀ (i : Nat) f, ms[i]? = some f → ∃ a, cs[i]? = some a ∧ Comp M f (branch D s P a)

theorem Supplied.sn (h : Supplied M D s P cs ms) :
    ∀ f ∈ ms, StronglyNormalizing (program ds) f := by
  intro f hf
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hf
  obtain ⟨_, _, hc⟩ := h.atSlot i f hi
  exact hc.sn

theorem Supplied.push (h : Supplied M D s P cs ms) {a : D.Ctor} {f : Term (d+n)}
    (hf : Comp M f (branch D s P a)) : Supplied M D s P (cs ++ [a]) (ms ++ [f]) := by
  refine ⟨by simp [h.len], ?_⟩
  intro i z hz
  by_cases b : i < ms.length
  · rw [List.getElem?_append_left b] at hz
    obtain ⟨x, hx, hc⟩ := h.atSlot _ _ hz
    exact ⟨x, (List.getElem?_append_left (h.len ▸ b)).trans hx, hc⟩
  · rw [List.getElem?_append_right (by omega)] at hz
    rw [List.getElem?_append_right (by rw [← h.len]; omega), ← h.len]
    cases e : i - ms.length with
    | zero =>
      rw [e] at hz
      cases hz
      exact ⟨a,rfl,hf⟩
    | succ k => rw [e] at hz; contradiction

theorem Supplied.move (h : Supplied M D s P cs ms) (u : LocalRen ρ) :
    Supplied M D (fun i => (s i).rename ρ) (P.rename ρ) cs (ms.map (Term.rename ρ)) := by
  refine ⟨by simp [h.len], ?_⟩
  intro i f hf
  rw [List.getElem?_map] at hf
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hf
  obtain ⟨a, ha, hc⟩ := h.atSlot _ _ hz
  exact ⟨a, ha, branchRename a ▸ hc.move u⟩

theorem Supplied.select (h : Supplied M D s P D.ctors ms) (a : D.Ctor) (f : Term (d+n))
    (ha : pick D a.key.level = some a) (hf : ms[slotOf D a]? = some f) :
    Comp M f (branch D s P a) := by
  obtain ⟨c, hc, hv⟩ := h.atSlot _ _ hf
  rw [pick,List.find?_eq_getElem?_findIdx] at ha
  cases Option.some.inj (hc.symm.trans ha)
  exact hv

theorem short (hd : lookup (program ds) r.key.level = some (dataCode r)) {k : Nat}
    (bound : k ≤ r.scheme.arity + 1 + r.scheme.ctors.length) : Short (program ds) r.key.level k := by
  intro u hu
  cases Option.some.inj (hd.symm.trans hu)
  simp only [dataCode,elimGrades, List.length_append, List.length_replicate]
  exact Nat.le_trans bound (Nat.le_add_right _ _)

theorem blockSN (hd : lookup (program ds) r.key.level = some (dataCode r)) (len : ps.length = r.scheme.arity)
    (sm : ms.length ≤ r.scheme.ctors.length) (sn : ∀ x ∈ ps, StronglyNormalizing (program ds) x)
    (sp : StronglyNormalizing (program ds) P) (snm : ∀ x ∈ ms, StronglyNormalizing (program ds) x) :
    StronglyNormalizing (program ds) (block r.scheme ps P ms) := by
  let xs := uniform .zero (ps ++ [P]) ++ uniform r.scheme.methodGrade ms
  have eq : applyArgs (head r.key.level) xs = block r.scheme ps P ms := by
    simp only [xs,uniform,List.map_append,Dispatch.append]
    rfl
  rw [← eq]
  refine (prefixOfArgs (xs := xs) ?_ (short hd ?_)).sn
  · intro z hz
    rcases List.mem_append.mp hz with h|h
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      rcases List.mem_append.mp hx with h|h
      · exact sn _ h
      · cases List.mem_singleton.mp h; exact sp
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact snm _ hx
  · simp only [xs,uniform,List.length_append,List.length_map,List.length_singleton,len]
    exact Nat.add_le_add_left sm _

section
variable {k u : Nat} {q : Grade} {A : Option (Term (d+k))}
  {t : Subst (d+k) (d+n)} {F f x : Term (d+n)} {i : Index d A.isSome n}

theorem goodSN (h : GoodAt M t A i) : IndexSN ds i := by
  cases A <;> cases i
  · trivial
  · rw [GoodAt] at h
    exact h.sn

def motiveAt (F : Term (d+n)) (u : Nat) (t : Subst (d+k) (d+n)) :
    Option (Term (d+k)) → Term (d+n)
  | none => .pi .zero F (.univ u)
  | some a => .pi .zero (a.subst t) (.pi .zero (.app .zero F.weaken (.var 0)) (.univ u))

theorem motiveEq (D : Family d) (s : Subst (d+D.arity) (d+n)) :
    D.motive.subst s = motiveAt (HeadAt D s) D.resultLevel s D.index := by
  unfold Family.motive HeadAt
  cases D.index <;> simp only [motiveAt,Term.subst,Term.subst_weaken] <;> rfl

theorem motiveResult (hp : Comp M P (motiveAt F u t A)) (hi : GoodAt M t A i)
    (hx : Comp M x (indexed F i)) :
    Comp M (result P i x) (.univ u) := by
  cases A <;> cases i
  · rw [motiveAt] at hp
    exact hp.apply hx
  · rw [motiveAt] at hp
    rw [GoodAt] at hi
    have h := hp.apply hi
    rw [Term.open_pi,Term.open_app,Term.instantiate_weaken,Term.open_var] at h
    exact h.apply hx

theorem resultIntro (sn : StronglyNormalizing (program ds) f)
    (g : ∃ Q, Top M (Linea.Core.resultAt q F P t A) Q)
    (part : ∀ {m} (ρ : Ren (d+n) (d+m)), LocalRen ρ → ∀ j : Index d A.isSome m,
      GoodAt M (fun i => (t i).rename ρ) A j → StronglyNormalizing (program ds) (indexed (f.rename ρ) j))
    (last : ∀ {m} (ρ : Ren (d+n) (d+m)), LocalRen ρ → ∀ j : Index d A.isSome m,
      GoodAt M (fun i => (t i).rename ρ) A j → ∀ w, Comp M w (indexed (F.rename ρ) j) →
        Comp M (.app q (indexed (f.rename ρ) j) w) (result (P.rename ρ) j w)) :
    Comp M f (Linea.Core.resultAt q F P t A) := by
  cases A with
  | none =>
    rw [Linea.Core.resultAt] at g ⊢
    refine introAction g sn ?_
    intro m ρ hρ w hw _
    rw [Term.rename,Term.rename_weaken,Term.open_app,Term.instantiate_weaken]
    exact last ρ hρ .none trivial w hw
  | some a =>
    rw [Linea.Core.resultAt] at g ⊢
    refine introAction g sn ?_
    intro m ρ hρ j hj hg
    rw [Term.rename_subst] at hj
    simp only [Term.rename,Term.rename_weaken,Term.open_pi,Term.open_app,
      Term.instantiate_weaken,Term.subst_weaken,Term.subst,Term.open_weak] at hg ⊢
    refine introAction hg (part ρ hρ (.atTerm j) hj) ?_
    intro l σ hσ w hw _
    simp only [Term.rename,Term.rename_weaken,Term.open_app,
      Term.instantiate_weaken,Term.rename_rename] at hw ⊢
    have h : GoodAt M (fun i => (t i).rename (fun i => σ (ρ i))) (some a)
        (.atTerm (j.rename σ)) := by
      rw [GoodAt]
      simpa only [Term.rename_subst,Term.rename_rename] using hj.move hσ
    exact last _ (compose hρ hσ) _ h w hw

end

theorem blockRename (h : LocalRen ρ) :
    (block D (D.params.values s) P ms).rename ρ =
      block D (D.params.values (fun i => (s i).rename ρ)) (P.rename ρ)
        (ms.map (Term.rename ρ)) := by
  unfold block
  rw [manyMove,Term.rename,manyMove,valuesMove,Key.term,Term.rename,h.fixed]
  rfl

theorem blockPush (f : Term (d+n)) :
    Term.app D.methodGrade (block D ps P ms) f = block D ps P (ms ++ [f]) := by
  unfold block many uniform
  rw [List.map_append,Dispatch.append]
  rfl

variable {σ : Subst (d+r.scheme.arity) (d+n)}

theorem suffixSN (hd : lookup (program ds) r.key.level = some (dataCode r))
    (hc : ParamComp M r.scheme.params σ)
    (hp : Comp M P (r.scheme.motive.subst σ))
    (h : Supplied M r.scheme σ P r.scheme.ctors ms)
    (j : Index d r.scheme.index.isSome n) (hj : GoodIndex M r.scheme σ j) :
    StronglyNormalizing (program ds) (indexed (block r.scheme (r.scheme.params.values σ) P ms) j) := by
  rw [argsEq]
  refine (prefixOfArgs (argsSn hc.sn h.sn hp.sn (goodSN hj)) ?_).sn
  intro u hu
  cases Option.some.inj (hd.symm.trans hu)
  exact Nat.le_of_eq (argsLen (valuesLen r.scheme.params σ) h.len j)

/-- Keep the actual child index in dispatch. A computable representative
provides a candidate for the applied motive, which converts back to the
original index without requiring computability of arbitrary expansions. -/
theorem compute (hd : lookup (program ds) r.key.level = some (dataCode r))
    (mem : Declared ds r.owner) (ex : Exposes M r.scheme)
    (hs : Fixed σ) (hc : ParamComp M r.scheme.params σ)
    (hp : Comp M P (r.scheme.motive.subst σ))
    (h : Supplied M r.scheme σ P r.scheme.ctors ms)
    (j : Index d r.scheme.index.isSome n) (hj : GoodIndex M r.scheme σ j)
    (w : Term (d+n)) (hw : Comp M w (indexed (HeadAt r.scheme σ) j)) :
    Comp M (.app r.scrut (indexed (block r.scheme (r.scheme.params.values σ) P ms) j) w)
      (result P j w) := by
  refine eliminatePi M.load mem hd (valuesLen _ _) h.len hc.sn h.sn hp.sn (Application.compatible M)
    (Gd := GoodRep M r.scheme σ) (fun _ hi => hi.1) ?_ ?_
    (j := j) ⟨goodSN hj,j,hj,fun _ => .refl _⟩ ?_
  · intro i x hi hx
    rw [Indexed.FamilyAt,envValues _ hs] at hx
    rw [motiveEq] at hp
    obtain ⟨_, k, hk, eq⟩ := hi
    have hmem := ((ex σ hs hc i x).mpr hx).conv (eq _)
    have ev : Conv (program ds) (result P i x) (result P k x) := .app .zero (eq P) (.refl x)
    rw [(Application.compatible M).conv ev]
    exact (motiveResult hp hk hmem).cand
  · intro a f ha hf
    rw [Indexed.FamilyAt,envValues _ hs]
    exact h.select a f ha hf
  · rw [Indexed.FamilyAt,envValues _ hs]
    exact (ex σ hs hc j w).mp hw

theorem resultAction (hd : lookup (program ds) r.key.level = some (dataCode r))
    (mem : Declared ds r.owner) (ex : Exposes M r.scheme)
    (hs : Fixed σ) (hc : ParamComp M r.scheme.params σ)
    (hp : Comp M P (r.scheme.motive.subst σ))
    (h : Supplied M r.scheme σ P r.scheme.ctors ms)
    (g : ∃ Q, Top M (r.scheme.result σ P) Q) :
    Comp M (block r.scheme (r.scheme.params.values σ) P ms) (r.scheme.result σ P) := by
  rw [Family.result_eq] at g ⊢
  refine resultIntro (blockSN hd (valuesLen _ _) (Nat.le_of_eq h.len) hc.sn hp.sn h.sn) g ?_ ?_
  · intro m ρ u i hi
    rw [blockRename u]
    have p := hp.move u
    rw [Term.rename_subst] at p
    exact suffixSN hd (hc.move u) p (h.move u) i hi
  · intro m ρ u i hi w hw
    rw [blockRename u]
    have p := hp.move u
    rw [Term.rename_subst] at p hw
    exact compute hd mem ex (fixedMove hs u) (hc.move u) p (h.move u) i hi w hw

/-- Induct on the unsupplied constructors. At each method binder, transport
the supplied prefix and extend it with the new argument. -/
theorem methodsAction (hd : lookup (program ds) r.key.level = some (dataCode r))
    (mem : Declared ds r.owner) (ex : Exposes M r.scheme)
    {done todo : List r.scheme.Ctor} (parts : done ++ todo = r.scheme.ctors)
    (hs : Fixed σ) (hc : ParamComp M r.scheme.params σ)
    (hp : Comp M P (r.scheme.motive.subst σ))
    (h : Supplied M r.scheme σ P done ms)
    (g : ∃ Q, Top M (r.scheme.methods σ P todo) Q) :
    Comp M (block r.scheme (r.scheme.params.values σ) P ms) (r.scheme.methods σ P todo) := by
  induction todo generalizing n done with
  | nil =>
    rw [List.append_nil] at parts
    subst done
    rw [Family.methods] at g ⊢
    exact resultAction hd mem ex hs hc hp h g
  | cons a todo ih =>
    have sm : ms.length ≤ r.scheme.ctors.length := by
      rw [h.len,← parts,List.length_append]
      exact Nat.le_add_right _ _
    rw [Family.methods] at g ⊢
    refine introAction g (blockSN hd (valuesLen _ _) sm hc.sn hp.sn h.sn) ?_
    intro m ρ u f hf hg
    rw [Term.rename_weaken,Term.instantiate_weaken,methodsRename] at hg ⊢
    rw [blockRename u,blockPush]
    change Comp M f ((branch r.scheme σ P a).rename ρ) at hf
    rw [branchRename] at hf
    have p := hp.move u
    rw [Term.rename_subst] at p
    exact ih (done := done ++ [a]) (by rw [List.append_assoc]; exact parts)
      (fixedMove hs u) (hc.move u) p ((h.move u).push hf) hg

end Elimination
open Elimination
variable {d n : Nat} {ds : Library d} {M : Atoms ds} {r : Rule d}

abbrev elimBody (D : Family d) : Term (d+D.arity) :=
  .pi .zero D.motive (D.methods (n := D.arity+1) (fun i => .var i.succ) (.var 0) D.ctors)

theorem elimAction (hd : lookup (program ds) r.key.level = some (dataCode r))
    (mem : Declared ds r.owner) (ex : Exposes M r.scheme)
    (s : Subst (d+r.scheme.arity) (d+n)) (hs : Fixed s) (hc : ParamComp M r.scheme.params s)
    (g : ∃ Q, Top M ((elimBody r.scheme).subst s) Q) :
    Comp M (many .zero r.key.term (r.scheme.params.values s)) ((elimBody r.scheme).subst s) := by
  rw [elimBody,Term.subst] at g ⊢
  refine introAction g (hc.prefix _ (short hd (by omega))).sn ?_
  intro m ρ u P hp hg
  rw [Term.rename_subst] at hp
  rw [Term.rename_subst,← Subst.lift_rename,Family.open_methods] at hg ⊢
  rw [manyMove,valuesMove,Key.term,Term.rename,u.fixed]
  exact methodsAction hd mem ex (done := []) (ms := []) rfl
    (fixedMove hs u) (hc.move u) hp ⟨rfl,by simp⟩ hg

/-- Computability at the full generated type, conditional on the
interpretation of family applications and of the declaration type. -/
theorem elimComp (hd : lookup (program ds) r.key.level = some (dataCode r))
    (mem : Declared ds r.owner) (ex : Exposes M r.scheme)
    (g : ∃ Q, Top M (n := 0) r.scheme.eliminatorType Q) :
    Comp M (n := 0) r.key.term r.scheme.eliminatorType :=
  introParams M r.scheme.params (elimBody r.scheme) r.key g
    (fun j hj => short hd (by omega)) (elimAction hd mem ex)

end Linea.Core.Mixed.Marked
