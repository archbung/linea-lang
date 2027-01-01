import Linea.Core.Mixed.Joining

/-! Reducibility over compatible β and generated ι. Every candidate uses the
same mixed program. Renaming may identify locals but cannot make a local
into a declaration and hence expose a new dispatch. -/
namespace Linea.Core.Mixed.Marked
open Dispatch (Args view spine head view_args applyArgs no_lam apply_subst replace from_view)
variable {d n m : Nat} {ds : Program d} {x y : Term (d+n)}
  {r : Ren (d+n) (d+m)}

def StronglyNormalizing (ds : Program d) (x : Term (d+n)) :=
  Acc (fun y x => Step ds x y) x

/-- The renamings used in the function interpretation. -/
structure LocalRen (r : Ren (d+n) (d+m)) : Prop where
  fixed : Ren.Fixed r
  loc : ∀ i : Fin n, ∃ j : Fin m, r (Slot.loc i) = Slot.loc j

theorem LocalRen.id : LocalRen (d := d) (n := n) (m := n) _root_.id :=
  ⟨fun _ => rfl, fun i => ⟨i,rfl⟩⟩

theorem LocalRen.weaken : LocalRen (d := d) (n := n) (m := n+1) Fin.succ :=
  ⟨Ren.fixed_succ, fun i => ⟨i.succ,rfl⟩⟩

theorem LocalRen.lift (p : LocalRen r) :
    LocalRen (d := d) (n := n+1) (m := m+1) (Ren.lift r) := by
  refine ⟨p.fixed.lift,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact ⟨0,rfl⟩
  | succ i =>
    obtain ⟨j,h⟩ := p.loc i
    exact ⟨j.succ,congrArg Fin.succ h⟩

theorem compose {k} {s : Ren (d+m) (d+k)} (p : LocalRen r) (h : LocalRen s) :
    LocalRen (fun i => s (r i)) := by
  refine ⟨fun i => (congrArg s (p.fixed i)).trans (h.fixed i),?_⟩
  intro i
  obtain ⟨j,e⟩ := p.loc i
  obtain ⟨l,f⟩ := h.loc j
  exact ⟨l,(congrArg s e).trans f⟩

def renameArgs (r : Ren (d+n) (d+m)) (xs : Args (d+n)) : Args (d+m) :=
  xs.map fun a => (a.1,a.2.rename r)

theorem LocalRen.view_eq (p : LocalRen r) (t : Term (d+n)) (xs : Args (d+n)) :
    view (d := d) (t.rename r) (renameArgs r xs) =
      (view (d := d) t xs).map (fun a => (a.1,renameArgs r a.2)) := by
  cases t with
  | var i =>
    cases i using Slot.cases (d := d) (n := n) with
    | l i =>
      obtain ⟨j,e⟩ := p.loc i
      simp [Term.rename,e,view,spine,Slot.split_loc]
    | g j => simp [Term.rename,p.fixed j,view,spine,Slot.split_decl]
  | app q f a => exact p.view_eq f ((q,a)::xs)
  | _ => rfl
termination_by sizeOf t

private theorem originRoot (p : LocalRen r) {u : Term (d+m)}
    (h : step ds (x.rename r) = some u) :
    ∃ y, step ds x = some y ∧ u = y.rename r := by
  cases x with
  | app q f a =>
    have vf := p.view_eq f []
    have va := p.view_eq a []
    rw [show renameArgs r [] = [] from rfl] at vf va
    rw [Term.rename,step,vf,va] at h
    cases hf : view (d := d) f [] with
    | none => rw [hf] at h; contradiction
    | some l =>
      obtain ⟨j,xs⟩ := l
      cases ha : view (d := d) a [] with
      | none => rw [hf,ha] at h; contradiction
      | some l =>
        obtain ⟨k,ys⟩ := l
        rw [hf,ha] at h
        simp only [Option.map_some] at h
        split at h <;> try contradiction
        rename_i D hd
        rw [fire] at h
        split at h <;> try contradiction
        rename_i c hc
        have grades (zs : Args (d+n)) : (renameArgs r zs).map Prod.fst = zs.map Prod.fst := by
          rw [renameArgs,List.map_map]
          rfl
        rw [grades,grades] at h
        split at h <;> try contradiction
        rename_i ok
        have e : step ds (.app q f a) = some (c.run xs ys) := by
          rw [step,hf,ha]
          simp only [hd,fire,hc,ite_eq_left ok]
        refine ⟨_,e,?_⟩
        have b := step_subst p.fixed.images e
        rw [← Term.rename_eq_subst,← Term.rename_eq_subst] at b
        rw [Term.rename,step,vf,va,hf,ha] at b
        simp only [Option.map_some,hd,fire,hc,grades,ite_eq_left ok] at b
        exact Option.some.inj (h.symm.trans b)
  | _ => contradiction

/-- Reflection of one compatible step includes reduction under binders. -/
theorem LocalRen.origin {n m : Nat} {x : Term (d+n)} {r : Ren (d+n) (d+m)} (p : LocalRen r) {u : Term (d+m)}
    (h : Step ds (x.rename r) u) : ∃ y, Step ds x y ∧ u = y.rename r := by
  cases x with
  | var | univ => cases h with | root e => contradiction
  | pi q a b =>
    cases h with
    | root e => contradiction
    | piL h =>
      obtain ⟨_,s,rfl⟩ := LocalRen.origin (x := a) p h
      exact ⟨_,.piL s,rfl⟩
    | piR h =>
      obtain ⟨_,s,rfl⟩ := LocalRen.origin (x := b) p.lift h
      exact ⟨_,.piR s,rfl⟩
  | lam q a b =>
    cases h with
    | root e => contradiction
    | lamL h =>
      obtain ⟨_,s,rfl⟩ := LocalRen.origin (x := a) p h
      exact ⟨_,.lamL s,rfl⟩
    | lamR h =>
      obtain ⟨_,s,rfl⟩ := LocalRen.origin (x := b) p.lift h
      exact ⟨_,.lamR s,rfl⟩
  | app q f a =>
    generalize he : (Term.app q f a).rename r = t at h
    cases h with
    | root e =>
      rw [← he] at e
      obtain ⟨_,s,rfl⟩ := originRoot p e
      exact ⟨_,.root s,rfl⟩
    | beta =>
      simp only [Term.rename,Term.app.injEq] at he
      obtain ⟨rfl,e,rfl⟩ := he
      cases f <;> try contradiction
      rw [Term.rename] at e
      cases e
      exact ⟨_,.beta,(Term.rename_instantiate ..).symm⟩
    | appL h =>
      rw [Term.rename] at he
      cases he
      obtain ⟨_,s,rfl⟩ := LocalRen.origin (x := f) p h
      exact ⟨_,.appL s,rfl⟩
    | appR h =>
      rw [Term.rename] at he
      cases he
      obtain ⟨_,s,rfl⟩ := LocalRen.origin (x := a) p h
      exact ⟨_,.appR s,rfl⟩
    | _ => contradiction
termination_by sizeOf x

theorem LocalRen.sn (p : LocalRen r) (h : StronglyNormalizing ds x) :
    StronglyNormalizing ds (x.rename r) := by
  induction h with
  | intro x _ ih =>
    refine Acc.intro _ fun u s => ?_
    obtain ⟨y,e,rfl⟩ := p.origin s
    exact ih y e

/-- Every declaration spine reached after renaming has a preimage.
This works even when two local variables have the same image. -/
theorem LocalRen.reflect {j : Fin d} {ys : Args (d+m)} (p : LocalRen r)
    (e : Steps ds (x.rename r) (applyArgs (head j) ys)) :
    ∃ xs : Args (d+n), Steps ds x (applyArgs (head j) xs) ∧ ys = renameArgs r xs := by
  have liftPath {u : Term (d+m)} (h : Steps ds (x.rename r) u) :
      ∃ y, Steps ds x y ∧ u = y.rename r := by
    induction h with
    | nil => exact ⟨_,.nil,rfl⟩
    | snoc _ s ih =>
      obtain ⟨y,t,rfl⟩ := ih
      obtain ⟨z,f,rfl⟩ := p.origin s
      exact ⟨_,.snoc t f,rfl⟩
  obtain ⟨y,t,eq⟩ := liftPath e
  have v := p.view_eq y []
  rw [← eq,show renameArgs r [] = [] from rfl,view_args,List.append_nil] at v
  cases h : view (d := d) y [] with
  | none => rw [h] at v; contradiction
  | some q =>
    obtain ⟨j',xs⟩ := q
    rw [h,Option.map_some] at v
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj v)
    have hy : y = applyArgs (head j) xs := from_view h
    exact ⟨_,hy ▸ t,rfl⟩

/-- Safe heads for expansion. A partial eliminator can compute on receiving
another argument. A saturated one can only compute inside the function
position of a larger application. -/
inductive Safe (ds : Program d) : Term (d+n) → Prop where
  | loc (i : Fin n) : Safe ds (.var (Slot.loc i))
  | beta : Safe ds (.app q (.lam q a b) u)
  | full {j : Fin d} {D : Code d} {xs : Args (d+n)} :
      lookup ds j = some D → xs.length = D.grades.length + 1 →
      Safe ds (applyArgs (head j) xs)
  | app : Safe ds f → Safe ds (.app q f u)

theorem Safe.rename (h : Safe ds x) (p : LocalRen r) : Safe ds (x.rename r) := by
  induction h with
  | loc i =>
    obtain ⟨j,e⟩ := p.loc i
    rw [Term.rename,e]
    exact .loc j
  | beta => exact .beta
  | @full j D xs hd len =>
    rw [Term.rename_eq_subst,apply_subst,Term.subst_decl p.fixed.images]
    exact .full hd (by simpa [replace])
  | app _ ih => exact .app ih

theorem Safe.view (h : Safe ds x) (xs : Args (d+n)) {ys : Args (d+n)} {j : Fin d}
    (e : Dispatch.view x xs = some (j,ys)) :
    ∃ D, lookup ds j = some D ∧ D.grades.length + 1 + xs.length ≤ ys.length := by
  induction h generalizing xs with
  | loc i => simp [Dispatch.view,spine,Slot.split_loc] at e
  | beta => contradiction
  | full hd len =>
    rw [view_args] at e
    cases e
    exact ⟨_,hd,by simp [len]⟩
  | @app f q z _ ih =>
    obtain ⟨D,hd,len⟩ := ih ((q,z)::xs) e
    exact ⟨_,hd,by simp only [List.length_cons] at len; omega⟩

theorem Safe.noLam {q a b} (h : Safe ds (.lam q a b : Term (d+n))) : False := by
  generalize e : (Term.lam q a b : Term (d+n)) = t at h
  cases h with
  | full => exact no_lam e.symm
  | _ => contradiction

theorem Safe.noRoot (h : Safe ds x) {q z} (e : step ds (.app q x z) = some y) : False := by
  obtain ⟨D,c,xs,ys,m,eq,_⟩ := parts e
  rw [call] at eq
  cases eq
  obtain ⟨_,hd,len⟩ := h.view [] (view_args _ _ _)
  rw [m.elim] at hd
  cases hd
  rw [← m.methods] at len
  simp at len
  omega

abbrev Pred (k : Nat) := Term k → Prop

/-- Immediate reducts in every position must be computable, including
annotations, erased arguments and branches that a root step discards. -/
structure Candidate (ds : Program d) (P : Pred (d+n)) : Prop where
  sn : ∀ {x}, P x → StronglyNormalizing ds x
  down : ∀ {x y}, P x → Steps ds x y → P y
  expand : ∀ {x}, Safe ds x → (∀ y, Step ds x y → P y) → P x

theorem snCandidate : Candidate (n := n) ds (StronglyNormalizing ds) := by
  refine ⟨id,?_,fun _ h => .intro _ h⟩
  intro x y hx p
  induction p with
  | nil => exact hx
  | snoc _ s ih => exact ih.inv s

theorem Candidate.loc {P : Pred (d+n)} (c : Candidate ds P) (i : Fin n) : P (.var (Slot.loc i)) := by
  refine c.expand (.loc i) fun y e => ?_
  cases e with | root h => contradiction

abbrev Domain (d n : Nat) := ∀ {m : Nat}, Ren (d+n) (d+m) → Pred (d+m)
abbrev Codomain (d n : Nat) := ∀ {m : Nat}, Ren (d+n) (d+m) → Term (d+m) → Pred (d+m)

/-- A function must act on computable arguments even when it has no
lambda reduct. This includes generated constants and partial applications. -/
def FunctionAt (ds : Program d) (q : Grade) (D : Domain d n) (R : Codomain d n)
    (f : Term (d+n)) : Prop :=
  StronglyNormalizing ds f ∧ ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r →
    ∀ x, D r x → R r x (.app q (f.rename r) x)

theorem FunctionAt.apply {D : Domain d n} {R : Codomain d n} {q}
    (f : Term (d+n)) (h : FunctionAt ds q D R f) (a : D (m := n) id x) :
    R (m := n) id x (.app q f x) := by
  simpa only [Term.rename_id] using h.2 id LocalRen.id x a

theorem functionCandidate {D : Domain d n} {R : Codomain d n} {q}
    (dom : ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → Candidate ds (D r))
    (cod : ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → ∀ x, D r x → Candidate ds (R r x))
    (coh : ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → ∀ x y, D r x → Step ds x y → R r x = R r y) :
    Candidate ds (FunctionAt ds q D R) := by
  refine ⟨fun h => h.1,?_,?_⟩
  · intro f g hf path
    refine ⟨snCandidate.down hf.1 path,?_⟩
    intro m r p a ha
    apply (cod r p a ha).down (hf.2 r p a ha)
    rw [Term.rename_eq_subst,Term.rename_eq_subst]
    exact (path.subst p.fixed.images).map (fun v => Term.app q v a) Step.appL
  · intro f safe ih
    refine ⟨.intro _ (fun y s => (ih y s).1),?_⟩
    intro m r p a ha
    have sn := (dom r p).sn ha
    have hf := safe.rename p
    induction sn with
    | intro a _ smaller =>
      refine (cod r p a ha).expand (.app hf) fun y s => ?_
      generalize eq : f.rename r = g at hf s
      cases s with
      | beta => exact hf.noLam.elim
      | root e => exact (hf.noRoot e).elim
      | appL e =>
        rw [← eq] at e
        obtain ⟨u,v,rfl⟩ := p.origin e
        exact (ih u v).2 r p a ha
      | appR e =>
        rw [← eq,coh r p _ _ ha e]
        exact smaller _ e ((dom r p).down ha (.snoc .nil e))

variable {q : Grade} {P : Pred (d+n)} {a : Term (d+n)} {b : Term (d+(n+1))}

theorem snLam (q : Grade) (ha : StronglyNormalizing ds a) (hb : StronglyNormalizing ds b) :
    StronglyNormalizing ds (.lam q a b) := by
  induction ha generalizing b with
  | intro a _ ih =>
    induction hb with
    | intro b smaller jh =>
      refine Acc.intro _ fun y s => ?_
      cases s with
      | root e => contradiction
      | lamL e => exact ih _ e (.intro _ smaller)
      | lamR e => exact jh _ e

/-- A computable contractum suffices when all components separately
normalize. The argument can reduce even if the binder is erased. -/
theorem Candidate.beta (c : Candidate ds P)
    (ha : StronglyNormalizing ds a) (hb : StronglyNormalizing ds b)
    (hx : StronglyNormalizing ds x) (h : P (b.instantiate x)) :
    P (.app q (.lam q a b) x) := by
  induction ha generalizing b x with
  | intro a _ ih =>
    induction hb generalizing x with
    | intro b smaller jh =>
      induction hx with
      | intro x next kh =>
        refine c.expand .beta fun y s => ?_
        cases s with
        | root e => contradiction
        | beta => exact h
        | appL e =>
          cases e with
          | root r => contradiction
          | lamL r => exact ih _ r (.intro _ smaller) (.intro _ next) h
          | lamR r =>
            exact jh _ r (.intro _ next) (c.down h (.snoc .nil (r.subst (Subst.preserves_instantiate x))))
        | appR e =>
          exact kh _ e (c.down h ((Par.refl b).inst (step_par e)).steps)

end Linea.Core.Mixed.Marked
