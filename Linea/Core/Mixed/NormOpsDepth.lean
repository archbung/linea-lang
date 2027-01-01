import Linea.Core.Mixed.NormOpsAction
import Linea.Core.Mixed.NormCutGood

/-! At depth l+1 the transition must supply a full input. The generated
map calls the same introduction at depth l on each computed successor. -/
namespace Linea.Core.Mixed.Marked.Ops
open Dispatch Observation
variable {d n m : Nat} {ds : Library d} {M : Atoms ds} {B : Receiver d} {I : Intro d}
  {S x : Term (d+n)} {s : Subst (d+B.arity) (d+n)} {fs : Args (d+n)}
  {i : Index d B.index.isSome n} {r : Ren (d+n) (d+m)}

structure Transitions (M : Atoms ds) (B : Receiver d) (I : Intro d)
    (s : Subst (d+B.arity) (d+n)) (S : Term (d+n)) (fs : Args (d+n)) : Prop where
  fixed : Fixed s
  params : ParamComp M B.params s
  seed : Comp M S (seedTy B.index.isSome ((B.index.getD (.univ 0)).subst s) I.level)
  grades : fs.map Prod.fst = List.replicate B.methods.length .many
  steps : ∀ a j, B.methods[j]? = some a → Comp M (arg fs j)
    ((transition (k := B.arity) (catalog ds) I.level B.index a).subst (Slot.cons S s))

theorem Transitions.move (h : Transitions M B I s S fs) (hr : LocalRen r) :
    Transitions M B I (fun j => (s j).rename r) (S.rename r) (renameArgs r fs) := by
  refine ⟨fixedMove h.fixed hr,h.params.move hr,?_,(renGrades fs r).trans h.grades,?_⟩
  · rw [← Term.rename_subst]
    exact seedMove h.seed hr
  intro a j hj
  have hf := (h.steps a j hj).move hr
  rw [Term.rename_subst] at hf
  have e : (fun l : Fin (d+B.arity+1) => (Slot.cons S s l).rename r) =
      Slot.cons (S.rename r) (fun l => (s l).rename r) := by
    funext l
    cases l using Fin.cases <;> rfl
  rw [e] at hf
  rw [renArg]
  exact hf

theorem preMove (B : Receiver d) (s : Subst (d+B.arity) (d+n))
    (S : Term (d+n)) (fs : Args (d+n)) (r : Ren (d+n) (d+m)) :
    renameArgs r (pre B s S fs) =
      pre B (fun j => (s j).rename r) (S.rename r) (renameArgs r fs) := by
  unfold pre
  rw [← renParams]
  simp only [renameArgs,List.map_append,List.map_singleton]

private theorem useCut {l : Nat} (B : Receiver d) (s : Subst (d+B.arity) (d+n))
    (M : Atoms ds) (r : Ren (d+n) (d+m)) (j : Option (Term (d+m))) :
    cut (actual M) B s l r j = cut (actual M) B (fun k => (s k).rename r) l id j := by
  exact congrArg (fun X : FamilyAt d m => X id j) (cut_move (actual M) B s l r)

private theorem introSN (hb : Block.codata B ∈ ds) (hI : I ∈ B.intros)
    (h : Transitions M B I s S fs) (hi : GoodAt M s B.index i)
    (hx : Comp M x (applyArgs S (suffix i))) :
    StronglyNormalizing (program ds)
      (.app .one (applyArgs I.key.term (pre B s S fs ++ suffix i)) x) := by
  have miss := introRigid M.load hb hI
  change StronglyNormalizing (program ds)
    (applyArgs (applyArgs I.key.term (pre B s S fs ++ suffix i)) [(.one,x)])
  rw [← Dispatch.append]
  refine (prefixOfArgs (l := I.key.level) ?_ (by intro D e; rw [miss] at e; contradiction)).sn
  intro z hz
  simp only [pre,List.mem_append,List.mem_singleton] at hz
  rcases hz with (((hp | rfl) | hf) | hi') | rfl
  · exact paramsSN h.params z hp
  · exact h.seed.sn
  · exact slotSN (ms := B.methods) h.grades (fun a j hj => (h.steps a j hj).sn) z hf
  · exact indexSN hi z hi'
  · exact hx.sn

theorem renSuffix {b : Bool} (i : Index d b n) (r : Ren (d+n) (d+m)) :
    renameArgs r (suffix i) = suffix (renamed r i) ∧
    (opt i).map (Term.rename r) = opt (renamed r i) := by
  cases i <;> exact ⟨rfl,rfl⟩

theorem goodMove {k : Nat} {s : Subst (d+k) (d+n)} {a : Option (Term (d+k))}
    {i : Index d a.isSome n} (hi : GoodAt M s a i) (hr : LocalRen r) :
    GoodAt M (fun x => (s x).rename r) a (renamed r i) := by
  cases a <;> cases i
  · trivial
  · rw [GoodAt] at hi
    have h := hi.move hr
    rw [Term.rename_subst] at h
    exact h

private theorem seedArg {b : Bool} {i : Index d b n}
    (hx : Comp M x (applyArgs S (suffix i))) (hr : LocalRen r) :
    Comp M (x.rename r) (applyArgs (S.rename r) (suffix (renamed r i))) := by
  cases i <;> exact hx.move hr

theorem renAppend (r : Ren (d+n) (d+m)) (xs ys : Args (d+n)) :
    renameArgs r (xs ++ ys) = renameArgs r xs ++ renameArgs r ys :=
  List.map_append

/-- Induct simultaneously over all local contexts, indices and seeds.
The induction hypothesis becomes the callback for the generated action.
The new index may come from a reply under additional binders. -/
theorem introDepth (hb : Block.codata B ∈ ds) (forms : Forms M B) (hI : I ∈ B.intros)
    (l : Nat) (h : Transitions M B I s S fs) (hi : GoodAt M s B.index i)
    (hx : Comp M x (applyArgs S (suffix i))) :
    cut (actual M) B s l id (opt i)
      (.app .one (applyArgs I.key.term (pre B s S fs ++ suffix i)) x) := by
  induction l generalizing n with
  | zero => exact introSN hb hI h hi hx
  | succ l ih =>
    refine ⟨introSN hb hI h hi hx,?_⟩
    intro m r hr y path a ha xs z root
    obtain ⟨suffixEq,indexEq⟩ := renSuffix i r
    rw [Term.rename,renArgs _ _ hr,renAppend,preMove,suffixEq] at path
    rw [Function.comp_id,cut_move,Term.rename_subst,indexEq,methodSubst,useEnv]
    have h' := h.move hr
    have hi' := goodMove hi hr
    have hx' := seedArg hx hr
    have form := forms.target h'.fixed h'.params hi' a ha
    let ps := pre B (fun j => (s j).rename r) (S.rename r) (renameArgs r fs)
    let ys := ps ++ suffix (renamed r i) ++ [(.one,x.rename r)]
    have p : Steps (program ds) (applyArgs I.key.term ys) y := by
      unfold ys
      rw [Dispatch.append]
      exact path
    refine producerSat M.load hb ha (introRigid M.load hb hI)
      (resultAt_cand M.load form (cutGood M.load)) p root ?_
    intro j hj ho
    refine mapped hb forms h'.fixed h'.params hI h'.seed h'.grades hi' hx' hj ho
      (h'.steps a j (selected hj)) (cutGood M.load) ?_
    intro k t ht v hv u hu
    obtain ⟨b,rfl,gb⟩ := fromDomain (s := fun j => (s j).rename r) (a := B.index) hv
    rw [full,useIndex] at hu
    rw [useCut,renArgs _ _ ht,preMove,useIndex,← Dispatch.append]
    exact ih (h'.move ht) gb hu

end Linea.Core.Mixed.Marked.Ops
