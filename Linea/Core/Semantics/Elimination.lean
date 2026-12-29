import Linea.Core.Semantics.Environments
import Linea.Core.Semantics.Codes

namespace Linea.Core.Semantics

/-! The graph recursor realizes each generated dependent eliminator.
The action on a child uses its full value with the induction hypothesis
at that child's own graph index. No numerical encoding of indices is needed. -/
namespace GraphAction
open Operations
open Domain (D H Val Cont app lam beta push atom L R condD node)

variable {d k n : Nat} {b : Bool}

private theorem weak (t : Term n) (v : Val n) (x : D) :
    den t.weaken (push v x) = den t v := by
  rw [Term.weaken,Operations.rename]
  rfl

private def images (s : Subst k n) (v : Val n) := fun j => den (s j) v

private theorem lifted (s : Subst k n) (v : Val n) (x : D) :
    images (Subst.lift s) (push v x) = push (images s v) x := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j => exact weak (s j) v x

private theorem bundleApp {g : D → D} (hg : Cont g) (x : D) :
    app (bundle (k+1) g) x = bundle k (fun p => g (pair x p)) :=
  beta (bundleCont _ (f := fun y p => g (pair y p)) (fun _ => comp hg (.mk _ .id (.cst _)))) _

/-- An actual method is at the same position as its constructor. -/
private theorem chosen {cs : List (Constructor d b k)} {c : Constructor d b k}
    {ms : List D} {m : D} {j : Nat} (hc : cs[j]? = some c) (hm : ms[j]? = some m)
    (r p : D) :
    choose r cs (pack ms) (tag j p) = invoke r c.fields m p := by
  induction cs generalizing ms j with
  | nil => contradiction
  | cons a cs ih =>
    cases ms with
    | nil => contradiction
    | cons f ms =>
      cases j with
      | zero =>
        cases hc
        cases hm
        funext t
        simp [choose,tag,pack,pair,L,condD,atom,node]
        rfl
      | succ j =>
        rw [← ih (j := j) (ms := ms) hc hm]
        funext t
        simp [choose,tag,pack,pair,L,condD,atom,node]
        rfl

open GraphBase GraphCode

private def atIndex (b : Bool) (f i : D) := if b then app f i else f

private theorem denIndex (j : Index d b k) (f : Term (d+n))
    (s : Subst (d+k) (d+n)) (v : Val (d+n)) :
    den (j.applyTo f s) v = atIndex b (den f v) (index j (images s v)) := by
  cases j with
  | none => rfl
  | atTerm i =>
    rw [Index.applyTo,den,Operations.subst]
    rfl

private theorem fixed (j : Index d b k) (v : Val (d+k)) :
    (if b then index j v else atom .refl) = index j v := by
  cases j <;> rfl

/-- The motive is applied to the original child, even in the presence of a
second, synthetic binder for the recursive answer. The answer is consumed
by the method alone. It does not change the later field environment. -/
private theorem invokeReal (F : Family d) {C : D → D} {A P r : D}
    (head : ∀ i, atIndex b A i = C (if b then i else atom .refl))
    (fs : Fields d b k) {s : Subst (d+k) (d+n)} {v : Val (d+n)}
    {f t c : Term (d+n)} {g : D → D} {i m p : D}
    (hf : den f v = A) (ht : den t v = P)
    (hc : den c v = bundle (Dispatch.fieldGrades fs).length g) (hg : Cont g)
    (hm : H m (den (F.method f t c s fs) v))
    (args : Args (fun a x => H x (C a) ∧ H (app r x) (app (atIndex b P a) x))
      fs (images s v) i p) :
    H (invoke r fs m p) (app (atIndex b P i) (g p)) := by
  induction fs generalizing n g p m with
  | result j =>
    obtain ⟨rfl,rfl⟩ := args
    rw [Family.method,den,denIndex,ht,hc] at hm
    exact hm
  | field q a fs ih =>
    obtain ⟨x,u,hx,ha,rfl⟩ := args
    rw [Family.method] at hm
    have hdom : H x (den (a.subst s) v) := by rw [Operations.subst]; exact hx
    have next := piApply hm hdom
    refine ih (n := n+1) (s := Subst.lift s) (v := push v x)
      (g := fun w => g (pair x w)) (p := u)
      ((weak f v x).trans hf) ((weak t v x).trans ht) ?_
      (comp hg (.mk _ (.cst _) .id)) next ?_
    · rw [den,weak,hc,Dispatch.fieldGrades,List.length_cons,bundleApp hg]
      rfl
    · rw [lifted]; exact ha
  | child q j fs ih =>
    obtain ⟨x,u,⟨hx,hr⟩,ha,rfl⟩ := args
    rw [Family.method] at hm
    have hdom : H x (den (j.applyTo f s) v) := by
      rw [denIndex,hf,head,fixed]; exact hx
    have hans : H (app r x) (den (.app .zero (j.applyTo t s).weaken (.var 0)) (push v x)) := by
      rw [den,weak,denIndex,ht]; exact hr
    have next := piApply (piApply hm hdom) hans
    rw [weak] at next
    refine ih (n := n+1) (s := Subst.lift s) (v := push v x)
      (g := fun w => g (pair x w)) (p := u)
      ((weak f v x).trans hf) ((weak t v x).trans ht) ?_
      (comp hg (.mk _ (.cst _) .id)) next ?_
    · rw [den,weak,hc,Dispatch.fieldGrades,List.length_cons,bundleApp hg]
      rfl
    · rw [lifted]; exact ha

/-- Every supplied method realizes its literal generated type. -/
private def Ready (F : Family d) (s : Subst (d+F.arity) (d+n)) (t : Term (d+n))
    (v : Val (d+n)) (cs : List F.Ctor) (ms : List D) :=
  ∀ (c : F.Ctor) (j : Nat), cs[j]? = some c → ∃ m, ms[j]? = some m ∧
    H m (den (F.method ((F.head F.key).subst s) t ((F.head c.key).subst s) s c.fields) v)

private theorem methodsIntro (F : Family d) (s : Subst (d+F.arity) (d+n))
    (t : Term (d+n)) (v : Val (d+n)) (cs : List F.Ctor) {g : D → D} (hg : Cont g)
    (sorted : Sorted (den (F.methods s t cs) v))
    (done : ∀ ms, Ready F s t v cs ms → Sorted (den (F.result s t) v) →
      H (g (pack ms)) (den (F.result s t) v)) :
    H (bundle cs.length g) (den (F.methods s t cs) v) := by
  induction cs generalizing g with
  | nil => exact done [] (by intro c j hj; contradiction) sorted
  | cons a cs ih =>
    rw [Family.methods] at sorted ⊢
    refine piIntro sorted ?_
    intro m hm rest
    rw [weak] at rest ⊢
    rw [List.length_cons,bundleApp hg]
    refine ih (g := fun w => g (pair m w)) (comp hg (.mk _ (.cst _) .id)) rest ?_
    intro ms ready sr
    refine done (m :: ms) ?_ sr
    intro c j hj
    cases j with
    | zero =>
      cases hj
      exact ⟨m,rfl,hm⟩
    | succ j => exact ready c j hj

private theorem action (laws : Laws) (F : Family d) (e : Val (d+F.arity))
    (head : ∀ i, atIndex F.index.isSome (den (F.head F.key) e) i =
      code F.ctors e (if F.index.isSome then i else atom .refl))
    (ctor : ∀ c ∈ F.ctors, den (F.head c.key) e =
      bundle (Dispatch.fieldGrades c.fields).length (make c.fields (pos F c)))
    (small : Small F.universeLevel F.ctors e)
    (positions : ∀ (c : F.Ctor) (j : Nat), F.ctors[j]? = some c → pos F c = j)
    {s : Subst (d+F.arity) (d+n)} {v : Val (d+n)} {t : Term (d+n)}
    (he : images s v = e) {ms : List D} (ready : Ready F s t v F.ctors ms)
    (i x : D) (hx : H x (code F.ctors e i)) :
    H (app (recG F (pack ms)) x) (app (atIndex F.index.isSome (den t v) i) x) := by
  refine laws.inductionOn small
    (fun j y => H (app (recG F (pack ms)) y) (app (atIndex F.index.isSome (den t v) j) y))
    ?_ i x hx
  intro c j a p hj args
  obtain ⟨m,hm,hmeth⟩ := ready c j hj
  have hc := ctor c (List.mem_of_getElem? hj)
  rw [positions c j hj] at hc
  have hsub (u : Term (d+F.arity)) : den (u.subst s) v = den u e := by
    rw [Operations.subst,← he]
    rfl
  change H (app (recG F (pack ms)) (make c.fields j p)) _
  rw [unroll]
  change H (choose _ _ _ (tag j p)) _
  rw [chosen hj hm]
  exact invokeReal F (C := code F.ctors e) head c.fields
    (hsub _) rfl ((hsub _).trans hc) (makeCont _ _) hmeth (by rw [he]; exact args)

private theorem resultIntro (F : Family d) (s : Subst (d+F.arity) (d+n))
    (t : Term (d+n)) (v : Val (d+n)) (r : D)
    (sorted : Sorted (den (F.result s t) v))
    (act : ∀ i x, H x (atIndex F.index.isSome (den ((F.head F.key).subst s) v) i) →
      H (app r x) (app (atIndex F.index.isSome (den t v) i) x)) :
    H (selectIndex F.index.isSome r) (den (F.result s t) v) := by
  unfold Family.result at sorted ⊢
  dsimp only at sorted ⊢
  cases h : F.index with
  | none =>
    rw [h] at sorted act
    refine piIntro sorted ?_
    intro x hx _
    rw [den,weak]
    exact act (atom .refl) x hx
  | some a =>
    rw [h] at sorted act
    refine piIntro sorted ?_
    intro i _ body
    refine piIntro body ?_
    intro x hx _
    rw [den,weak] at hx
    change H (app (app (lam fun _ => r) i) x) _
    rw [beta (.cst _)]
    simp only [den,weak]
    exact act i x hx

/-- Once the parameters are supplied, the graph operation independent of
scrutiny grade realizes the generated motive, method and result binders. -/
theorem realize (laws : Laws) (F : Family d) (e : Val (d+F.arity))
    (sorted : Sorted (den (.pi .zero F.motive
      (F.methods (n := F.arity+1) (fun i => .var i.succ) (.var 0) F.ctors)) e))
    (head : ∀ i, (if F.index.isSome then app (den (F.head F.key) e) i else den (F.head F.key) e) =
      code F.ctors e (if F.index.isSome then i else atom .refl))
    (ctor : ∀ c ∈ F.ctors, den (F.head c.key) e =
      bundle (Dispatch.fieldGrades c.fields).length (make c.fields (pos F c)))
    (small : Small F.universeLevel F.ctors e)
    (positions : ∀ (c : F.Ctor) (j : Nat), F.ctors[j]? = some c → pos F c = j) :
    H (discard 1 (bundle F.ctors.length (fun ms => selectIndex F.index.isSome (recG F ms))))
      (den (.pi .zero F.motive
        (F.methods (n := F.arity+1) (fun i => .var i.succ) (.var 0) F.ctors)) e) := by
  refine piIntro sorted ?_
  intro P _ body
  rw [Operations.discard,beta (.cst _)]
  refine methodsIntro F _ _ _ _ (selectCont F.index.isSome (recCont F)) body ?_
  intro ms ready sr
  refine resultIntro F _ _ _ _ sr ?_
  intro i x hx
  rw [Operations.subst] at hx
  have eq : atIndex F.index.isSome (den (F.head F.key) e) i =
      code F.ctors e (if F.index.isSome then i else atom .refl) := head i
  change H x (atIndex F.index.isSome (den (F.head F.key) e) i) at hx
  rw [eq] at hx
  have result := action laws F e head ctor small positions rfl ready _ x hx
  have same (b : Bool) (f : D) : atIndex b f (if b then i else atom .refl) = atIndex b f i := by
    cases b <;> rfl
  rw [same] at result
  exact result

end GraphAction

end Linea.Core.Semantics
