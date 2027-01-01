import CoreTests.SortingTemplates

/-! Check the input constructors and the sort function once, on open
arguments. The induction over words works in any valid target context.
Each payload occurrence contributes its own shared allowance. -/
namespace Tests.Sorting.Code
open Linea.Core Checker Tests.Prelude Budget
local infixl:70 " ·₀ " => Term.app Grade.zero
local infixl:70 " ·₁ " => Term.app Grade.one

variable {n m : Nat} (c : Code)

-- Declaration levels in the ordered prelude.
def nat : T n := key 13
def vector (a i : T n) : T n := key 36 ·₀ a ·₀ i
def vnil (a : T n) := key c.nilKey ·₀ a
def vcons (a k x xs : T n) := key c.consKey ·₀ a ·₀ k ·₁ x ·₁ xs
def vec (a i : T n) : T n := vector (c.row a) i

/-- Reusing one payload variable under two different keys still adds
both allowances. A pair of linear occurrences costs ω at that slot. -/
def price (u : Nat → Budget n) (xs : Rows) :=
  xs.foldr (fun z b => add (u z.2) b) empty

theorem repeatedPrice : price (fun _ => single (0 : Fin 1)) [(false,0),(true,0)] 0 = .many := rfl

open Tests.Sorting.Template

def arg : Locals width 1 := .push .empty (.univ 0)
def indexed : Locals width 2 := .push arg nat
private def cells : Locals width 4 :=
  .push (.push indexed (.var 1)) (vector (.var 2) (.var 1))
private def sorter : T 0 :=
  .pi .zero (.univ 0) (.pi .zero nat
    (.pi .one (c.vec (n := 2) (.var 1) (.var 0)) (c.vec (n := 3) (.var 2) (.var 1))))

private def packOK (ds : Library width) (b : Bool) :=
  Template.check ds (.push arg (.var 0)) (c.record (.var 1) b (.var 0))
    (c.row (.var 1)) (single 0)

/-- The only finite tests used to type and charge the call. Their size
does not depend on the number of rows or any substituted payload. -/
def basic (ds : Library width) : Bool :=
  [c.nilKey, c.consKey, c.pack, c.off, c.onKey].all
    (fun i => (ds.signature.choice i).isNone) &&
  Template.check ds .empty c.zero nat &&
  Template.check ds (.push .empty nat) (c.succ (.var 0)) nat (single 0) &&
  Template.check ds arg (c.row (.var 0)) (.univ 0) &&
  Template.check ds indexed (vector (.var 1) (.var 0)) (.univ 0) &&
  Template.check ds arg (c.vnil (.var 0)) (vector (.var 0) c.zero) &&
  c.packOK ds false && c.packOK ds true &&
  Template.check ds cells (c.vcons (.var 3) (.var 2) (.var 1) (.var 0))
    (vector (.var 3) (c.succ (.var 2))) (add (single 1) (single 0)) &&
  Template.check ds .empty c.sort c.sorter

variable {c} {ds : Library width} {l : Locals width n} {a x i : T n}

private structure Basics (c : Code) (ds : Library width) : Prop where
  ordinary : ∀ j ∈ [c.nilKey, c.consKey, c.pack, c.off, c.onKey], ds.signature.choice j = none
  zero : Typing ds .empty c.zero nat
  succ : Typing ds (.push .empty nat) (c.succ (.var 0)) nat
  row : Typing ds arg (c.row (.var 0)) (.univ 0)
  vec : Typing ds indexed (vector (.var 1) (.var 0)) (.univ 0)
  nil : Typing ds arg (c.vnil (.var 0)) (vector (.var 0) c.zero)
  pack : ∀ b, Typing ds (.push arg (.var 0)) (c.record (.var 1) b (.var 0)) (c.row (.var 1))
  cons : Typing ds cells (c.vcons (.var 3) (.var 2) (.var 1) (.var 0))
    (vector (.var 3) (c.succ (.var 2)))
  sort : Judgment ds .empty c.sort c.sorter empty

private theorem basics (ok : c.basic ds = true) : Basics c ds := by
  simp only [basic,packOK,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨p,z⟩,s⟩,r⟩,v⟩,e⟩,f⟩,t⟩,k⟩,h⟩ := ok
  refine ⟨fun j hj => Option.isNone_iff_eq_none.mp (List.all_eq_true.mp p j hj),
    (Template.sound z).2.2.1,(Template.sound s).2.2.1,(Template.sound r).2.2.1,(Template.sound v).2.2.1,
    (Template.sound e).2.2.1,?_,(Template.sound k).2.2.1,Template.sound h⟩
  intro b
  cases b
  · exact (Template.sound f).2.2.1
  · exact (Template.sound t).2.2.1

variable (c)

theorem numTyped (ok : c.basic ds = true) (v : Valid ds l) (i : Nat) :
    Typing ds l (c.num i) nat := by
  have e := start v
  induction i with
  | zero =>
    have h := e.typed (basics ok).zero
    simpa only [num,zero,nat,e.key] using! h
  | succ i ih =>
    have p := e.push (a := nat) (x := c.num i) (by rw [nat,e.key]; exact ih)
    have h := p.typed (basics ok).succ
    simpa only [num,succ,nat,Term.subst,p.key] using! h

theorem rowTyped (ok : c.basic ds = true) (v : Valid ds l)
    (ha : Typing ds l a (.univ 0)) : Typing ds l (c.row a) (.univ 0) := by
  have e := (start v).push (a := .univ 0) ha
  have h := e.typed (basics ok).row
  simpa only [row,family,Term.subst,Term.subst_weaken,e.key] using! h

theorem indexedInst (v : Valid ds l)
    (ha : Typing ds l a (.univ 0)) (hi : Typing ds l i nat) :
    Inst ds indexed l (Template.extend (Template.extend initial a) i) := by
  have e := (start v).push (a := .univ 0) ha
  exact e.push (a := nat) (by rw [nat,e.key]; exact hi)

theorem vectorTyped (ok : c.basic ds = true) (v : Valid ds l)
    (ha : Typing ds l a (.univ 0)) (hi : Typing ds l i nat) :
    Typing ds l (vector a i) (.univ 0) := by
  have e := indexedInst v ha hi
  have h := e.typed (basics ok).vec
  simpa only [vector,Term.subst,e.key] using! h

theorem vecTyped (ok : c.basic ds = true) (v : Valid ds l)
    (ha : Typing ds l a (.univ 0)) (hi : Typing ds l i nat) :
    Typing ds l (c.vec a i) (.univ 0) := c.vectorTyped ok v (c.rowTyped ok v ha) hi

theorem nilTyped (ok : c.basic ds = true) (v : Valid ds l)
    (ha : Typing ds l a (.univ 0)) : Typing ds l (c.vnil a) (vector a c.zero) := by
  have e := (start v).push (a := .univ 0) ha
  have h := e.typed (basics ok).nil
  simpa only [vnil,vector,zero,Term.subst,e.key] using! h

theorem recordTyped (ok : c.basic ds = true) (v : Valid ds l)
    (ha : Typing ds l a (.univ 0)) (b : Bool) (hx : Typing ds l x a) :
    Typing ds l (c.record a b x) (c.row a) := by
  have e := ((start v).push (a := .univ 0) ha).push (a := .var 0) hx
  have h := e.typed ((basics ok).pack b)
  simpa only [record,row,family,Term.subst,Term.subst_weaken,e.key] using! h

theorem consTyped {xs : T n} (ok : c.basic ds = true) (v : Valid ds l)
    (ha : Typing ds l a (.univ 0)) (hi : Typing ds l i nat)
    (hx : Typing ds l x a) (ht : Typing ds l xs (vector a i)) :
    Typing ds l (c.vcons a i x xs) (vector a (c.succ i)) := by
  have p := (indexedInst v ha hi).push (a := .var 1) hx
  have e := p.push (a := vector (.var 2) (.var 1)) (x := xs) (by
    simp only [vector,Term.subst,p.key]
    exact ht)
  have h := e.typed (basics ok).cons
  simpa only [vcons,vector,succ,Term.subst,e.key] using! h

/-- Only payloads in this word need a type. No usage hypothesis is
required to instantiate an erased vector argument. -/
theorem inputTyped (ok : c.basic ds = true) (v : Valid ds l)
    (ha : Typing ds l a (.univ 0)) (f : Nat → T n) (xs : Rows)
    (typed : ∀ z ∈ xs, Typing ds l (f z.2) a) :
    Typing ds l (c.encode a f xs) (c.vec a (c.num xs.length)) := by
  have row := c.rowTyped ok v ha
  induction xs with
  | nil => exact c.nilTyped ok v row
  | cons z xs ih =>
    exact c.consTyped ok v row (c.numTyped ok v xs.length)
      (c.recordTyped ok v ha z.1 (typed z (.head _))) (ih fun y hy => typed y (.tail _ hy))

private theorem ordinary {j : Fin width} (h : ds.signature.choice j = none) :
    Usage.Demand ds.signature (key (n := n) j) empty := by
  simp only [Usage.Demand,key,Usage.scan,Slot.split_decl,Usage.start,h]
  exact Usage.Paid.decl _

theorem linear {q r : Budget n} {t : T n}
    (ht : Usage.Demand ds.signature t q) (hx : Usage.Demand ds.signature x r) :
    Usage.Demand ds.signature (t ·₁ x) (add q r) := by
  simpa only [scale_one] using ht.app (q := .one) (fun _ => hx)

private theorem inputPaid (ok : c.basic ds = true)
    (a : T n) (f : Nat → T n) (u : Nat → Budget n) (xs : Rows)
    (pay : ∀ z ∈ xs, Usage.Demand ds.signature (f z.2) (u z.2)) :
    Usage.Demand ds.signature (c.encode a f xs) (price u xs) := by
  have head := (basics ok).ordinary
  induction xs with
  | nil => exact (ordinary (head c.nilKey (by simp))).erased _
  | cons z xs ih =>
    have bit : ds.signature.choice (if z.1 then c.onKey else c.off) = none := by
      split <;> apply head <;> simp
    have item : Usage.Demand ds.signature (c.item a f z) (u z.2) :=
      linear (linear (((ordinary (head c.pack (by simp))).erased _).erased _)
        (ordinary bit)) (pay z (.head _))
    exact linear (linear (((ordinary (head c.consKey (by simp))).erased _).erased _) item)
      (ih fun y hy => pay y (.tail _ hy))

theorem inputChecked (ok : c.basic ds = true) (v : Valid ds l)
    (ha : Typing ds l a (.univ 0)) (f : Nat → T n) (u : Nat → Budget n) (xs : Rows)
    (pay : ∀ z ∈ xs, Typing ds l (f z.2) a ∧ Usage.Demand ds.signature (f z.2) (u z.2)) :
    Judgment ds l (c.encode a f xs) (c.vec a (c.num xs.length)) (price u xs) :=
  ⟨(basics ok).sort.1,v,c.inputTyped ok v ha f xs (fun z h => (pay z h).1),
    c.inputPaid ok a f u xs (fun z h => (pay z h).2)⟩

theorem applyAt {s : Subst (width+m) (width+n)} {f : T n}
    {A : T m} {B : T (m+1)} {q : Grade}
    (w : Mixed.Ready ds (l.context ds.signature))
    (hf : Typing ds l f ((Term.pi q A B).subst s))
    (hx : Typing ds l x (A.subst s)) :
    Typing ds l (.app q f x) (B.subst (Template.extend s x)) := by
  rw [Term.subst] at hf
  rw [Template.extend,Slot.cons_eq,← Term.instantiate_lift]
  exact w.apply hf hx (.refl _)

/-- The charged call is the source sorter applied to the actual encoded
input. Erased indices need types, but their usage is immaterial. -/
theorem runChecked {xs : T n} {b : Budget n}
    (ok : c.basic ds = true) (v : Valid ds l) (ha : Typing ds l a (.univ 0))
    (hi : Typing ds l i nat) (h : Judgment ds l xs (c.vec a i) b) :
    Judgment ds l (c.run a i xs) (c.vec a i) b := by
  have j := Template.closed v (basics ok).sort
  refine ⟨h.1,v,?_,linear ((j.2.2.2.erased a).erased i) h.2.2.2⟩
  have w := Mixed.Ready.ofValid v (Library.loaded h.1)
  have e := start v
  have p := e.push (a := .univ 0) ha
  have r := indexedInst v ha hi
  have typed : Typing ds l xs ((c.vec (n := 2) (.var 1) (.var 0)).subst
      (Template.extend (Template.extend initial a) i)) := by
    simp only [vec,vector,row,family,Term.subst,Term.subst_weaken,r.key]
    exact h.2.2.1
  have z := r.push typed
  have sort := e.typed (basics ok).sort.2.2.1
  unfold sorter at sort
  have a₁ := applyAt w sort ha
  have a₂ := applyAt w a₁ (x := i) (by rw [nat,p.key]; exact hi)
  have a₃ := applyAt w a₂ typed
  simp only [vec,vector,row,family,Term.subst,Term.subst_weaken,z.key] at a₃
  unfold run lift
  rw [Term.rename_eq_subst]
  exact a₃

/-- The sorter accepts every finite word with typed and paid payloads.
The type and the payload terms may refer to any valid local context. -/
theorem callChecked (ok : c.basic ds = true) (v : Valid ds l)
    (ha : Typing ds l a (.univ 0)) (f : Nat → T n) (u : Nat → Budget n) (xs : Rows)
    (pay : ∀ z ∈ xs, Typing ds l (f z.2) a ∧ Usage.Demand ds.signature (f z.2) (u z.2)) :
    Judgment ds l (c.run a (c.num xs.length) (c.encode a f xs))
      (c.vec a (c.num xs.length)) (price u xs) :=
  c.runChecked ok v ha (c.numTyped ok v xs.length) (c.inputChecked ok v ha f u xs pay)

end Tests.Sorting.Code
