import Linea.Core.Mixed.NormDispatch
import Linea.Core.Mixed.NormDataBase
import Linea.Core.Mixed.DataTypedRecovery

/-! How do two interpretations agree on a datum? dataUnique compares
the fields of reachable constructors, descending into recursive children. -/
namespace Linea.Core.Mixed.Marked
open Dispatch Indexed
variable {d n m k : Nat} {b : Bool}

def Plain (ds : Library d) (I : Term (d+n) → Pred (d+n)) (F Y : Term (d+n))
    {k} (s : Subst (d+k) (d+n)) : Fields d b k → Args (d+n) → Prop
  | .result i, [] => Conv (program ds) (i.applyTo F s) Y
  | .field _ a rest, (_,x)::xs =>
      I (a.subst s) x ∧ Plain ds I F Y (k := k+1) (Slot.cons x s) rest xs
  | .child _ _ rest, (_,x)::xs =>
      Plain ds I F Y (k := k+1) (Slot.cons x s) rest xs
  | _, _ => False

inductive Data (ds : Library d) (D : Family d) (I : Term (d+n) → Pred (d+n))
    (F : Term (d+n)) : Index d D.index.isSome n → Term (d+n) → Prop where
  | intro {j w} : StronglyNormalizing (program ds) w →
      (∀ (a : D.Ctor) ys, pick D a.key.level = some a → ys.map Prod.fst = ctorGrades D a →
        Steps (program ds) w (applyArgs (head a.key.level) ys) →
        Plain ds I (HeadAt D (CEnv D ys)) (indexed F j) (CEnv D ys) a.fields (Tail D ys)) →
      (∀ (a : D.Ctor) ys, pick D a.key.level = some a → ys.map Prod.fst = ctorGrades D a →
        Steps (program ds) w (applyArgs (head a.key.level) ys) →
        ∀ i x, Child i x (CEnv D ys) a.fields (Tail D ys) → IndexSN ds i) →
      (∀ (a : D.Ctor) ys, pick D a.key.level = some a → ys.map Prod.fst = ctorGrades D a →
        Steps (program ds) w (applyArgs (head a.key.level) ys) →
        ∀ i x, Child i x (CEnv D ys) a.fields (Tail D ys) → Data ds D I F i x) →
      Data ds D I F j w

end Linea.Core.Mixed.Marked

namespace Linea.Core.Mixed.Marked
open Dispatch Indexed
variable {d n m k : Nat} {b : Bool} {D : Family d} {ds : Library d}
  {I : Term (d+n) → Pred (d+n)} {F G Y w : Term (d+n)}
  {j : Index d D.index.isSome n} {r : Ren (d+n) (d+m)}
  {s : Subst (d+k) (d+n)} {fs : Fields d b k} {xs : Args (d+n)}

theorem Data.sn (h : Data ds D I F j w) : StronglyNormalizing (program ds) w := by
  cases h with | intro sn => exact sn

private theorem firstStep {z : Term (d+n)} (h : Steps (program ds) w z) :
    w = z ∨ ∃ y, Step (program ds) w y ∧ Steps (program ds) y z := by
  induction h with
  | nil => exact .inl rfl
  | snoc _ e ih =>
    rcases ih with rfl | ⟨y,u,v⟩
    · exact .inr ⟨_,e,.nil⟩
    · exact .inr ⟨_,u,.snoc v e⟩

theorem dataCandidate (ok : load ds = true) (mem : Declared ds D) :
    Candidate (program ds) (Data ds D I F j) := by
  refine ⟨Data.sn,?_,?_⟩
  · intro x y hx p
    cases hx with
    | intro sn payload indices children =>
      exact .intro (snCandidate.down sn p)
        (fun a ys k g e => payload a ys k g (p.trans e))
        (fun a ys k g e => indices a ys k g (p.trans e))
        (fun a ys k g e => children a ys k g (p.trans e))
  · intro x sx ih
    have via (a : D.Ctor) (ys : Args (d+n)) (k : pick D a.key.level = some a)
        (p : Steps (program ds) x (applyArgs (head a.key.level) ys)) :
        ∃ y, Data ds D I F j y ∧ Steps (program ds) y (applyArgs (head a.key.level) ys) := by
      rcases firstStep p with e | ⟨y,t,u⟩
      · rw [e] at sx
        obtain ⟨_,h,_⟩ := sx.view [] (view_args _ _ _)
        rw [mem.ctor ok (List.mem_of_find?_eq_some k)] at h
        contradiction
      · exact ⟨_,ih y t,u⟩
    refine .intro (.intro _ fun y t => (ih y t).sn) ?_ ?_ ?_
    all_goals
      intro a ys k g p
      obtain ⟨y,hy,t⟩ := via a ys k p
      cases hy with
      | intro _ u v z => first | exact u a ys k g t | exact v a ys k g t | exact z a ys k g t

theorem indexedConv (e : Conv (program ds) F G) (i : Index d b n) :
    Conv (program ds) (indexed F i) (indexed G i) := by
  cases i with
  | none => exact e
  | atTerm x => exact .app _ e (.refl x)

def renamed {b : Bool} (r : Ren (d+n) (d+m)) : Index d b n → Index d b m
  | .none => .none
  | .atTerm x => .atTerm (x.rename r)

theorem renamed_indexed (r : Ren (d+n) (d+m)) (F : Term (d+n)) (j : Index d b n) :
    (indexed F j).rename r = indexed (F.rename r) (renamed r j) := by
  cases j <;> rfl

private theorem renameCons (r : Ren (d+n) (d+m)) (x : Term (d+n)) (s : Subst (d+k) (d+n)) :
    (fun j : Fin (d+(k+1)) => (Slot.cons x s j).rename r) =
      Slot.cons (x.rename r) (fun j => (s j).rename r) := by
  funext j
  cases j using Fin.cases <;> rfl

private theorem renameEnv (p : LocalRen r) (D : Family d) (xs : Args (d+n)) :
    CEnv D (renameArgs r xs) = fun j => (CEnv D xs j).rename r := by
  simp only [CEnv,renameArgs,Term.rename_eq_subst]
  exact (parameters_subst p.fixed.images xs).symm

private theorem renameTail (r : Ren (d+n) (d+m)) (D : Family d) (xs : Args (d+n)) :
    Tail D (renameArgs r xs) = renameArgs r (Tail D xs) := by
  simp only [Tail,renameArgs,List.map_drop]

theorem Plain.move {I : Interp d} (h : Plain ds I F Y s fs xs)
    (st : Stable ds I) (p : LocalRen r) :
    Plain ds I (F.rename r) (Y.rename r) (fun j => (s j).rename r) fs (renameArgs r xs) := by
  induction fs generalizing xs with
  | result i =>
    cases xs with
    | nil =>
      rw [Plain] at h
      have q := h.rename p.fixed
      have e : (i.applyTo F s).rename r =
          i.applyTo (F.rename r) (fun j => (s j).rename r) := by
        cases i <;> simp only [Index.applyTo,Term.rename,Term.rename_subst]
      rw [e] at q
      exact q
    | cons => contradiction
  | field _ _ _ ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [Plain] at h
      have a := st.move p h.1
      have u := ih h.2
      rw [Term.rename_subst] at a
      rw [renameCons r x.2 s] at u
      exact ⟨a,u⟩
  | child _ _ _ ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [Plain] at h
      have u := ih h
      rw [renameCons r x.2 s] at u
      exact u

private theorem childOrigin {l : Index d b m} {z : Term (d+m)}
    (h : Child l z (fun j => (s j).rename r) fs (renameArgs r xs)) :
    ∃ i x, Child i x s fs xs ∧ l = renamed r i ∧ z = x.rename r := by
  induction fs generalizing xs with
  | result => cases xs <;> contradiction
  | field _ _ _ ih =>
    cases xs with
    | nil => contradiction
    | cons a xs =>
      simp only [renameArgs,List.map_cons,Child,← renameCons] at h
      obtain ⟨i,x,c,e,f⟩ := ih h
      exact ⟨i,x,c,e,f⟩
  | child _ i _ ih =>
    cases xs with
    | nil => contradiction
    | cons a xs =>
      simp only [renameArgs,List.map_cons,Child,← renameCons] at h
      rcases h with ⟨rfl,rfl⟩ | h
      · refine ⟨i.eval s,a.2,.inl ⟨rfl,rfl⟩,?_,rfl⟩
        cases i <;> simp only [Index.eval,renamed,Term.rename_subst]
      · obtain ⟨j,x,c,e,f⟩ := ih h
        exact ⟨j,x,.inr c,e,f⟩

private theorem renameGrades (r : Ren (d+n) (d+m)) (xs : Args (d+n)) :
    (renameArgs r xs).map Prod.fst = xs.map Prod.fst := by
  rw [renameArgs,List.map_map]
  rfl

theorem moveIndexSN {l : Index d b n} (p : LocalRen r) (h : IndexSN ds l) :
    IndexSN ds (renamed r l) := by
  cases l with
  | none => trivial
  | atTerm x => exact p.sn h

/-- Every constructor reachable after a local renaming has a source constructor.
Recover each child there before applying the induction hypothesis. -/
theorem Data.move {I : Interp d} (h : Data ds D I F j w) (st : Stable ds I)
    (p : LocalRen r) : Data ds D I (F.rename r) (renamed r j) (w.rename r) := by
  induction h with
  | intro sn payload indices _ ih =>
    refine .intro (p.sn sn) ?_ ?_ ?_
    · intro a ys k g path
      obtain ⟨xs,t,rfl⟩ := p.reflect path
      rw [renameGrades] at g
      have u := (payload a xs k g t).move st p
      rw [renamed_indexed,HeadAt,Term.rename_subst] at u
      rw [renameTail,renameEnv p]
      exact u
    all_goals
      intro a ys k g path l z c
      obtain ⟨xs,t,rfl⟩ := p.reflect path
      rw [renameGrades] at g
      rw [renameTail,renameEnv p] at c
      obtain ⟨i,x,e,rfl,rfl⟩ := childOrigin c
    · exact moveIndexSN p (indices a xs k g t i x e)
    · exact ih a xs k g t i x e

end Linea.Core.Mixed.Marked

namespace Linea.Core.Mixed.Marked
open Dispatch Indexed
variable {d n k : Nat} {ds : Library d} {D : Family d}
  {I J : Interp d} {R S : Rel d}

private theorem plainResult {b : Bool} {u : Subst (d+k) (d+n)} {F Y : Term (d+n)}
    {fs : Fields d b k} {xs : Args (d+n)}
    (h : Plain ds I F Y u fs xs) : ∃ i : Index d b n, Conv (program ds) (indexed F i) Y := by
  induction fs generalizing xs with
  | result i =>
    cases xs <;> simp only [Plain] at h
    exact ⟨i.eval u,by rw [Index.eval_eq]; exact h⟩
  | field _ _ _ ih =>
    cases xs <;> simp only [Plain] at h
    exact ih h.2
  | child _ _ _ ih =>
    cases xs <;> simp only [Plain] at h
    exact ih h

/-- Keep the constructor's own substitution for the payload. Each cover runs
in its own environment, extended with the same actual argument at each step. -/
private theorem plainChange {b : Bool} {u s t : Subst (d+k) (d+n)}
    {F Y Z : Term (d+n)} {fs : Fields d b k} {xs : Args (d+n)}
    (si : Stable ds I) (sj : Stable ds J)
    (agree : ∀ {m} {a b : Term (d+m)} {U V}, R a U → S b V → Conv (program ds) a b → U = V)
    (e : Conv (program ds) Y Z)
    (us : Related ds u s) (ut : Related ds u t)
    (ci : Covers I R s fs) (cj : Covers J S t fs)
    (h : Plain ds I F Y u fs xs) : Plain ds J F Z u fs xs := by
  induction fs generalizing xs with
  | result =>
    cases xs <;> simp only [Plain] at h ⊢
    exact h.trans e
  | field _ a _ ih =>
    cases xs with
    | nil => contradiction
    | cons p xs =>
      obtain ⟨_,x⟩ := p
      rw [Covers] at ci cj
      rw [Plain] at h ⊢
      have left : I (a.subst s) x := si.conv (us.sub a) ▸ h.1
      have same := agree ci.1 cj.1 ((us.sub a).symm.trans (ut.sub a))
      have right : J (a.subst t) x := same ▸ left
      exact ⟨(sj.conv (ut.sub a)).symm ▸ right,
        ih (us.push (.refl x)) (ut.push (.refl x)) (ci.2 x left) (cj.2 x right) h.2⟩
  | child _ _ _ ih =>
    cases xs with
    | nil => contradiction
    | cons p xs =>
      obtain ⟨_,x⟩ := p
      rw [Covers] at ci cj
      rw [Plain] at h ⊢
      exact ih (us.push (.refl x)) (ut.push (.refl x)) (ci x) (cj x) h

variable {s t : Subst (d+D.arity) (d+n)} {i j : Index d D.index.isSome n}

private theorem dataChange
    (ok : load ds = true) (mem : Declared ds D)
    (si : Stable ds I) (sj : Stable ds J) (hs : Fixed s) (ht : Fixed t)
    (ci : ∀ c : D.Ctor, c ∈ D.ctors → Covers I R s c.fields)
    (cj : ∀ c : D.Ctor, c ∈ D.ctors → Covers J S t c.fields)
    (agree : ∀ {m} {a b : Term (d+m)} {U V}, R a U → S b V → Conv (program ds) a b → U = V)
    (e : Conv (program ds) (indexed (HeadAt D s) i) (indexed (HeadAt D t) j))
    {w} (x : Data ds D I (HeadAt D s) i w) : Data ds D J (HeadAt D t) j w := by
  have heads : Conv (program ds) (HeadAt D s) (HeadAt D t) :=
    (familyInject D ok (mem.family ok) hs ht e).1.sub _
  induction x generalizing j with
  | intro sn fields indexSN _ ih =>
    refine .intro sn ?_ indexSN ?_
    · intro c ys picked grades path
      have h := fields c ys picked grades path
      have hc : c ∈ D.ctors := List.mem_of_find?_eq_some picked
      have hu : Fixed (CEnv D ys) := Subst.preserves_ofLocals _ _
      obtain ⟨_,out⟩ := plainResult h
      exact plainChange si sj agree e (familyInject D ok (mem.family ok) hu hs out).1
        (familyInject D ok (mem.family ok) hu ht (out.trans e)).1 (ci c hc) (cj c hc) h
    · intro c ys picked grades path k y child
      exact ih c ys picked grades path k y child (indexedConv heads k)

theorem dataUnique
    (ok : load ds = true) (mem : Declared ds D)
    (si : Stable ds I) (sj : Stable ds J) (hs : Fixed s) (ht : Fixed t)
    (ci : ∀ c : D.Ctor, c ∈ D.ctors → Covers I R s c.fields)
    (cj : ∀ c : D.Ctor, c ∈ D.ctors → Covers J S t c.fields)
    (agree : ∀ {m} {a b : Term (d+m)} {U V}, R a U → S b V → Conv (program ds) a b → U = V)
    (e : Conv (program ds) (indexed (HeadAt D s) i) (indexed (HeadAt D t) j)) :
    Data ds D I (HeadAt D s) i = Data ds D J (HeadAt D t) j := by
  funext w
  apply propext
  exact ⟨dataChange ok mem si sj hs ht ci cj agree e,
    dataChange ok mem sj si ht hs cj ci (fun b a c => (agree a b c.symm).symm) e.symm⟩

end Linea.Core.Mixed.Marked
