import Linea.Core.Reducibility.Spine

/-! A conditional List interpretation for generated Core declarations.
The theorem uses the actual graded dispatch and permits arbitrary neighboring
families and local binders. It does not construct the universe interpretation
or establish computability of every well-typed substitution. -/
namespace Linea.Core.Reducibility
open Dispatch

/-- Names and levels may vary. The first rule and any additional rule
share the same constructors and can have different scrutiny grades. -/
structure ListShape (d : Nat) where
  typeKey : Key d
  nilKey : Key d
  consKey : Key d
  primary : Key d × ElimMode
  additional : List (Key d × ElimMode) := []

namespace ListShape
variable {d n : Nat} {ds : Families d} (L : ListShape d)

def nilCtor : Constructor d false 1 := ⟨L.nilKey,.result .none⟩
def consCtor : Constructor d false 1 :=
  ⟨L.consKey,.field .one (.var 0) (.child .one .none (.result .none))⟩

def family : Family d where
  key := L.typeKey
  arity := 1
  params := .snoc .nil (.univ 0)
  index := none
  universeLevel := 0
  ctors := [L.nilCtor,L.consCtor]
  elim := L.primary.1
  primary := L.primary.2
  additional := L.additional

def nil (A : Term (d+n)) := Term.app .zero L.nilKey.term A
def cons (A h t : Term (d+n)) := Term.app .one (.app .one (.app .zero L.consKey.term A) h) t

def op (r : Rule d) (A P z s : Term (d+n)) :=
  Term.app .many (.app .many (.app .zero (.app .zero r.key.term A) P) z) s

def branch (r : Rule d) (s h t u : Term (d+n)) :=
  Term.app (r.scheme.fieldGrade .one)
    (.app (r.scheme.childGrade .one) (.app (r.scheme.fieldGrade .one) s h) t) u

/-- Using List only requires the relevant table entries to be loaded.
The local result makes no inference from loading to general normalization. -/
structure Loaded (ds : Families d) : Prop where
  ok : ds.load = true
  mem : L.family ∈ ds

variable {L} {r : Rule d} {A B P z s h t w y : Term (d+n)}

theorem Loaded.nilRigid (l : L.Loaded ds) : find ds L.nilKey.level = none :=
  disjoint l.ok l.mem (by simp [family,nilCtor])

theorem Loaded.consRigid (l : L.Loaded ds) : find ds L.consKey.level = none :=
  disjoint l.ok l.mem (by simp [family,consCtor])

theorem Loaded.distinct (l : L.Loaded ds) : L.nilKey.level ≠ L.consKey.level := by
  intro e
  have a := picked l.ok l.mem (c := L.nilCtor) (List.mem_cons_self ..)
  have b := picked l.ok l.mem (c := L.consCtor) (.tail _ (List.mem_cons_self ..))
  change pick L.family L.nilKey.level = _ at a
  rw [e] at a
  have eq : L.nilCtor = L.consCtor := Option.some.inj (a.symm.trans b)
  have h := congrArg (fun c : Constructor d false 1 => c.fields) eq
  cases h

private theorem splitOne {xs : Args (d+n)} (h : xs.map Prod.fst = [.zero]) :
    ∃ a, xs = [(.zero,a)] := by
  cases xs with
  | nil => contradiction
  | cons p xs =>
    obtain ⟨q,a⟩ := p
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨a,rfl⟩

private theorem splitThree {xs : Args (d+n)} (h : xs.map Prod.fst = [.zero,.one,.one]) :
    ∃ a b c, xs = [(.zero,a),(.one,b),(.one,c)] := by
  cases xs with
  | nil => contradiction
  | cons p xs =>
    obtain ⟨q,a⟩ := p
    obtain ⟨rfl,h1⟩ := List.cons.inj h
    cases xs with
    | nil => contradiction
    | cons p xs =>
      obtain ⟨q,b⟩ := p
      obtain ⟨rfl,h2⟩ := List.cons.inj h1
      cases xs with
      | nil => contradiction
      | cons p xs =>
        obtain ⟨q,c⟩ := p
        simp at h2
        obtain ⟨rfl,rfl⟩ := h2
        exact ⟨a,b,c,rfl⟩

theorem Loaded.contract (l : L.Loaded ds) (rule : r ∈ L.family.rules)
    (e : step ds (.app r.scrut (op r A P z s) w) = some y) :
    (∃ B, w = L.nil B ∧ y = z) ∨
    (∃ B h t, w = L.cons B h t ∧ y = branch r s h t (.app r.scrut (op r A P z s) t)) := by
  obtain ⟨u,c,xs,ys,m,eq,rfl⟩ := parts e
  rw [call] at eq
  obtain ⟨_,ef,rfl⟩ := Term.app.inj eq
  let as : Args (d+n) := [(.zero,A),(.zero,P),(.many,z),(.many,s)]
  have e' : applyArgs (head r.key.level) as = applyArgs (head u.key.level) xs := ef
  obtain ⟨key,rfl⟩ := head_inj e'
  have hd := found l.ok l.mem rule
  rw [key,m.elim] at hd
  cases Option.some.inj hd
  have own := L.family.owns rule
  obtain ⟨D,k⟩ := r
  change D = L.family at own
  subst D
  have refl (i : Nat) : (i == i) = true := Nat.beq_refl _
  have hc := List.mem_of_find?_eq_some m.ctor
  have fs := m.fields
  change c ∈ [L.nilCtor,L.consCtor] at hc
  rcases List.mem_cons.mp hc with rfl|hc
  · obtain ⟨B,rfl⟩ := splitOne fs
    exact .inl ⟨B,rfl,by
      simp only [Dispatch.contract,family,nilCtor,consCtor,List.findIdx_cons,refl,ite_true]
      rfl⟩
  · have eq := List.mem_singleton.mp hc
    subst c
    obtain ⟨B,h,t,rfl⟩ := splitThree fs
    have ne : (L.nilKey.level.val == L.consKey.level.val) = false :=
      Bool.eq_false_iff.mpr (fun e => l.distinct (Fin.ext (Nat.eq_of_beq_eq_true e)))
    exact .inr ⟨B,h,t,rfl,by
      simp only [Dispatch.contract,family,nilCtor,consCtor,List.findIdx_cons,refl,ite_true,
        ne,Bool.false_eq_true,ite_false]
      rfl⟩


/-- Retain evidence for every reachable Cons, including the current term.
The induction hypothesis is available for its stored tail even when the
tail is an open variable. Parameter spellings may differ by conversion. -/
inductive Lists (ds : Families d) (L : ListShape d) (A : Term (d+n)) (X : Pred (d+n)) :
    Term (d+n) → Prop where
  | intro {v} : StronglyNormalizing ds v →
      (∀ b, Steps ds v (L.nil b) → Conv ds A b) →
      (∀ b x u, Steps ds v (L.cons b x u) → Conv ds A b ∧ X x) →
      (∀ b x u, Steps ds v (L.cons b x u) → Lists ds L A X u) →
      Lists ds L A X v

variable {X : Pred (d+n)}

private theorem first {x : Term (d+n)} (p : Steps ds x y) :
    x = y ∨ ∃ z, Step ds x z ∧ Steps ds z y := by
  induction p with
  | nil => exact .inl rfl
  | snoc _ e ih =>
    rcases ih with rfl|⟨z,a,b⟩
    · exact .inr ⟨_,e,.nil⟩
    · exact .inr ⟨z,a,.snoc b e⟩

theorem Lists.sn (h : Lists ds L A X w) : StronglyNormalizing ds w := by
  cases h with | intro sn => exact sn

theorem Loaded.candidate (l : L.Loaded ds) : Candidate ds (Lists ds L A X) := by
  refine ⟨Lists.sn,?_,?_⟩
  · intro x y hx p
    cases hx with
    | intro sn nil cons tail =>
      exact .intro (snCandidate.down sn p) (fun b e => nil b (p.trans e))
        (fun b h t e => cons b h t (p.trans e)) (fun b h t e => tail b h t (p.trans e))
  · intro x hx ih
    have nil (b) (p : Steps ds x (L.nil b)) : Conv ds A b := by
      rcases first p with rfl|⟨z,s,v⟩
      · have e : view (L.nil b) [] = some (L.nilKey.level,[(.zero,b)]) :=
          view_args L.nilKey.level [(.zero,b)] []
        obtain ⟨_,j,_⟩ := hx.view [] e
        rw [l.nilRigid] at j
        contradiction
      · cases ih _ s with | intro _ k => exact k _ v
    have cons (b h t) (p : Steps ds x (L.cons b h t)) :
        (Conv ds A b ∧ X h) ∧ Lists ds L A X t := by
      rcases first p with rfl|⟨z,s,v⟩
      · have e : view (L.cons b h t) [] = some (L.consKey.level,[(.zero,b),(.one,h),(.one,t)]) :=
          view_args L.consKey.level [(.zero,b),(.one,h),(.one,t)] []
        obtain ⟨_,j,_⟩ := hx.view [] e
        rw [l.consRigid] at j
        contradiction
      · cases ih _ s with | intro _ _ k u => exact ⟨k _ _ _ v,u _ _ _ v⟩
    exact .intro (.intro _ fun y s => (ih y s).sn) nil
      (fun b h t p => (cons b h t p).1) (fun b h t p => (cons b h t p).2)

private theorem shortOfNone {j : Fin d} {k : Nat} (h : find ds j = none) :
    Short ds j k := by
  intro _ e
  rw [h] at e
  contradiction

theorem Loaded.nil (l : L.Loaded ds) (sa : StronglyNormalizing ds B) (e : Conv ds A B) :
    Lists ds L A X (L.nil B) := by
  have a := Prefix.head (n := n) (ds := ds) L.nilKey.level
  have k := a.arg (shortOfNone l.nilRigid) .zero sa
  refine .intro k.sn ?_ ?_ ?_
  · intro b p
    obtain ⟨g,z,eq,_,pz⟩ := a.split (shortOfNone l.nilRigid) p
    cases eq
    exact e.trans pz.conv
  all_goals
    intro b h t p
    obtain ⟨xs,eq,len⟩ := k.shape _ p
    have eq' : applyArgs (head L.consKey.level) [(.zero,b),(.one,h),(.one,t)] =
        applyArgs (head L.nilKey.level) xs := eq
    exact (l.distinct (head_inj eq').1.symm).elim

theorem Loaded.cons (l : L.Loaded ds) (sa : StronglyNormalizing ds B) (e : Conv ds A B)
    (c : Candidate ds X) (hh : X h) (ht : Lists ds L A X t) :
    Lists ds L A X (L.cons B h t) := by
  have a := Prefix.head (n := n) (ds := ds) L.consKey.level
  have k := a.arg (shortOfNone l.consRigid) .zero sa
  have i := k.arg (shortOfNone l.consRigid) .one (c.sn hh)
  have j := i.arg (shortOfNone l.consRigid) .one ht.sn
  refine .intro j.sn ?_ ?_ ?_
  · intro b p
    obtain ⟨xs,eq,_⟩ := j.shape _ p
    have eq' : applyArgs (head L.nilKey.level) [(.zero,b)] =
        applyArgs (head L.consKey.level) xs := eq
    exact (l.distinct (head_inj eq').1).elim
  · intro b x u p
    obtain ⟨_,_,eq,p1,_⟩ := i.split (shortOfNone l.consRigid) p
    cases eq
    obtain ⟨_,_,eq,p2,px⟩ := k.split (shortOfNone l.consRigid) p1
    cases eq
    obtain ⟨_,_,eq,_,pb⟩ := a.split (shortOfNone l.consRigid) p2
    cases eq
    exact ⟨e.trans pb.conv,c.down hh px⟩
  · intro b x u p
    obtain ⟨_,_,eq,_,pu⟩ := i.split (shortOfNone l.consRigid) p
    cases eq
    exact l.candidate.down ht pu


/-- Interpret the motive after substitution. Only the resulting types
are transported along conversion. Computability of terms is required
only along forward paths. -/
structure Motive (ds : Families d) (L : ListShape d) (A P : Term (d+n)) (X : Pred (d+n))
    (R : Term (d+n) → Pred (d+n)) : Prop where
  candidate : ∀ w, Lists ds L A X w → Candidate ds (R (.app .zero P w))
  conv : ∀ a b, Conv ds a b → R a = R b

/-- Computability of the selected generated List eliminator at the applied
motive. The parameter, motive and step method must normalize, the base
and step must realize their generated result types, and the scrutinee
must belong to the inductive List candidate. There is no usage premise.

Induct on List membership for recursive calls. Inside each case use
accessibility of operator and scrutinee for all compatible steps.
A root may see independently reduced parameter copies. Reduce the original
method application to the actual contractum, retaining the exact child. -/
theorem Loaded.eliminate (l : L.Loaded ds) (rule : r ∈ L.family.rules)
    {R : Term (d+n) → Pred (d+n)}
    (sa : StronglyNormalizing ds A) (sp : StronglyNormalizing ds P)
    (ss : StronglyNormalizing ds s)
    (m : Motive ds L A P X R)
    (base : R (.app .zero P (L.nil A)) z)
    (method : ∀ x t u, X x → Lists ds L A X t → R (.app .zero P t) u →
      R (.app .zero P (L.cons A x t)) (branch r s x t u))
    (hw : Lists ds L A X w) :
    R (.app .zero P w) (.app r.scrut (op r A P z s) w) := by
  have hd := found l.ok l.mem rule
  have count : (elimGrades r.owner).length = 4 := by rw [L.family.owns rule]; rfl
  have len (k) (h : k ≤ 4) : Short ds r.key.level k := by
    intro u e
    rw [hd] at e
    cases e
    rwa [count]
  have a := Prefix.head (d := d) (n := n) (ds := ds) r.key.level
  have b := a.arg (len 1 (by decide)) .zero sa
  have f := b.arg (len 2 (by decide)) .zero sp
  have sz := (m.candidate _ (l.nil sa (.refl _))).sn base
  have g := f.arg (len 3 (by decide)) .many sz
  have oper : Prefix ds r.key.level 4 (op r A P z s) := g.arg (len 4 (by decide)) .many ss
  induction hw with
  | @intro w sn nil cons tail ih =>
    have hw : Lists ds L A X w := .intro sn nil cons tail
    have goal := m.candidate _ hw
    refine application goal oper.sn sn
      (fun v y p _ => oper.saturated hd count.symm v y p) oper.noBeta ?_
    intro v y u pv py e
    obtain ⟨g',s',rfl,pg,ps⟩ := g.split (len 4 (by decide)) pv
    obtain ⟨f',z',rfl,pf,pz⟩ := f.split (len 3 (by decide)) pg
    obtain ⟨b',P',rfl,pb,_⟩ := b.split (len 2 (by decide)) pf
    obtain ⟨a',A',rfl,pa,_⟩ := a.split (len 1 (by decide)) pb
    obtain ⟨xs,rfl,hx⟩ := a.shape _ pa
    rw [List.length_eq_zero_iff.mp hx] at e pv
    rcases l.contract (A := A') (P := P') (z := z') (s := s') rule e with
      ⟨B,rfl,rfl⟩|⟨B,x,t,rfl,rfl⟩
    · have eq : Conv ds (L.nil A) w := (Conv.app .zero (.refl _) (nil B py)).trans py.conv.symm
      have h := base
      rw [m.conv _ _ (Conv.app .zero (.refl P) eq)] at h
      exact goal.down h pz
    · obtain ⟨eq,hx⟩ := cons B x t py
      have et : Conv ds (L.cons A x t) w :=
        (Conv.app .one (.app .one (.app .zero (.refl _) eq) (.refl _)) (.refl _)).trans py.conv.symm
      have h := method x t _ hx (tail B x t py) (ih B x t py)
      rw [m.conv _ _ (Conv.app .zero (.refl P) et)] at h
      exact goal.down h (appPath _ (appPath _ (appPath _ ps .nil) .nil) (appPath _ pv .nil))

end ListShape
end Linea.Core.Reducibility
