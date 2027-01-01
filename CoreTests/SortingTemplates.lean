import CoreTests.Sorting.Budgets
import CoreTests.SortingTypes

/-! Check finite templates once, then substitute open terms. The target
telescope must be valid and every image must have the substituted type.
An erased template asks for no usage information about those images. -/
namespace Tests.Sorting.Template
open Linea.Core Checker Tests.Prelude
variable {m n : Nat} {ds : Library width} {l : Locals width m} {r : Locals width n}
  {s : Subst (width+m) (width+n)} {t a : T m} {x y : T n}

def check (ds : Library width) (l : Locals width m) (t a : T m)
    (u : Budget m := Budget.empty) : Bool :=
  Types.check ds l t a u

theorem sound {u : Budget m} (h : check ds l t a u = true) : Judgment ds l t a u :=
  Types.sound h

structure Inst (ds : Library width) (l : Locals width m) (r : Locals width n)
    (s : Subst (width+m) (width+n)) : Prop where
  valid : Valid ds r
  fixed : Fixed s
  images : Mixed.Images ds (l.context ds.signature) (r.context ds.signature) s

def initial : Subst (width+0) (width+n) := fun i => Code.key i.rev
def extend (s : Subst (width+m) (width+n)) (x : T n) : Subst (width+(m+1)) (width+n) :=
  Slot.cons x s

private theorem lookup (r : Locals width n) (i : Fin width) :
    r.context ds.signature (Slot.decl i.rev) = (ds.signature.types i).subst initial := by
  induction r with
  | empty =>
    have eq : initial (n := 0) = Term.var := by
      funext j
      unfold initial Code.key
      congr 1
      apply Fin.ext
      simp only [Slot.decl, Fin.val_rev]
      omega
    rw [eq, Term.subst_var]
    have e : Slot.decl (n := 0) i.rev = i := by
      apply Fin.ext
      simp only [Slot.decl, Fin.val_rev]
      omega
    rw [e]
    rfl
  | push r a ih =>
    rw [Slot.decl_succ, Locals.context, Context.push, Slot.cons_succ, ih,
      Term.weaken, Term.rename_subst]
    congr 1
    funext j
    simp only [initial, Code.key, Term.rename, Slot.decl_succ]

theorem start (v : Valid ds r) : Inst ds .empty r initial := by
  refine ⟨v,?_,?_⟩
  · intro i
    unfold initial Code.key
    rw [show (Slot.decl (n := 0) i).rev = i by
      apply Fin.ext
      simp only [Slot.decl, Fin.val_rev]
      omega]
    rfl
  · intro i
    change Typing ds r (.var (Slot.decl i.rev)) ((ds.signature.types i).subst initial)
    rw [← lookup r i]
    exact .var

theorem subst_extend (a : T m) (s : Subst (width+m) (width+n)) (x : T n) :
    a.weaken.subst (extend s x) = a.subst s := by
  rw [Term.weaken,Term.subst_rename]
  rfl

theorem Inst.push (i : Inst ds l r s) (h : Typing ds r x (a.subst s)) :
    Inst ds (.push l a) r (extend s x) := by
  refine ⟨i.valid,?_,?_⟩
  · intro j
    rw [Slot.decl_succ]
    exact i.fixed j
  · intro j
    cases j using Fin.cases with
    | zero =>
      rw [Locals.context,Context.push,Slot.cons_zero,subst_extend]
      exact h
    | succ j =>
      rw [Locals.context,Context.push,Slot.cons_succ,subst_extend]
      exact i.images j

theorem Inst.key (i : Inst ds l r s) (j : Fin width) :
    (Code.key j).subst s = Code.key j := i.fixed j

theorem Inst.typed (i : Inst ds l r s) (h : Typing ds l t a) :
    Typing ds r (t.subst s) (a.subst s) := Mixed.Typed.subst h i.fixed i.images

theorem Inst.proof (i : Inst ds l r s) (h : Judgment ds l t a Budget.empty) :
    Judgment ds r (t.subst s) (a.subst s) Budget.empty := by
  let M : Matrix m n := ⟨fun _ => Budget.empty, rfl, fun _ _ => rfl, fun q _ => by
    funext j; cases q <;> rfl, fun _ => Budget.fits_self⟩
  have pay : Usage.Rows ds.signature s M Budget.empty := fun _ h => False.elim (h rfl)
  exact ⟨h.1,Mixed.Checked.subst h.2 i.valid i.fixed i.images pay⟩

theorem closed (v : Valid ds r) {t a : T 0} (h : Judgment ds .empty t a Budget.empty) :
    Judgment ds r (Code.lift t) (Code.lift a) Budget.empty := by
  unfold Code.lift
  rw [Term.rename_eq_subst,Term.rename_eq_subst]
  exact (start v).proof h

theorem applyTy {f a : T n} {b : T (n+1)} {q}
    (ok : ds.load = true) (v : Valid ds r)
    (hf : Typing ds r f (.pi q a b)) (hx : Typing ds r x a) :
    Typing ds r (.app q f x) (b.instantiate x) :=
  (Mixed.Ready.ofValid v ok).apply hf hx (.refl _)

theorem lift_fixed (t : T 0) (h : Fixed s) : (Code.lift t).subst s = Code.lift t :=
  Code.lift_fixed t h

theorem Inst.lift (i : Inst ds l r s) (t : T 0) :
    (Code.lift t).subst s = Code.lift t := lift_fixed t i.fixed

theorem soundConv (h : Code.test ds x y = true) : Mixed.Conv ds.program x y := Code.sound h

def idTy (a x y : T n) := Term.app .zero (.app .zero (.app .zero (Code.key 22) a) x) y
def refl (a x : T n) := Term.app .zero (.app .zero (Code.key 23) a) x

private def point : Locals width 2 := .push (.push .empty (.univ 0)) (.var 0)

def identity (ds : Library width) : Bool :=
  check ds point (refl (.var 1) (.var 0)) (idTy (.var 1) (.var 0) (.var 0)) &&
  check ds (.push point (.var 1)) (idTy (.var 2) (.var 1) (.var 0)) (.univ 0)

/-- Reflexivity at the right endpoint proves a comparison only after
both endpoints have been typed and their conversion established. -/
theorem witness {a : T n} (ok : identity ds = true) (v : Valid ds r)
    (ha : Typing ds r a (.univ 0)) (hx : Typing ds r x a) (hy : Typing ds r y a)
    (e : Mixed.Conv ds.program x y) : Judgment ds r (refl a y) (idTy a x y) Budget.empty := by
  simp only [identity, Bool.and_eq_true] at ok
  obtain ⟨p,q⟩ := ok
  have A := (start v).push (a := .univ 0) ha
  have Y := A.push (a := .var 0) hy
  have XY := (A.push (a := .var 0) hx).push (a := .var 1) hy
  have h := Y.proof (sound p)
  have k := XY.typed (sound q).2.2.1
  exact ⟨h.1,v,.conv h.2.2.1 k (.app .zero (.app .zero (.refl _) e.symm) (.refl _)),h.2.2.2⟩

end Tests.Sorting.Template
