import Linea.Core
import CoreTests.Preservation
import CoreTests.Reducibility

/-! All-path normalization with eleven families together, then an indexed
family with a function-valued ordinary field after a recursive child. -/
namespace NormalizationTests
open Linea.Core
open Linea.Core.Reducibility (ListShape)
open Linea.Core.Mixed.Marked (StronglyNormalizing)

private def key (i : Fin 38) : Key 38 := ⟨i.val,i⟩
abbrev T (n : Nat) := Term (38+n)
def g {n} (i : Fin 38) : T n := (key i).term
def succ {n} (x : T n) : T n := .app .one (g 11) x

def emptyD : Family 38 := ⟨key 0,0,.nil,none,0,[],key 1,.one,[]⟩

def unitD : Family 38 :=
  ⟨key 2,0,.nil,none,0,[⟨key 3,.result .none⟩],key 4,.one,[]⟩

def bitD : Family 38 :=
  ⟨key 5,0,.nil,none,0,[⟨key 6,.result .none⟩,⟨key 7,.result .none⟩],key 8,.one,[]⟩

def natD : Family 38 :=
  ⟨key 9,0,.nil,none,0,
   [⟨key 10,.result .none⟩,⟨key 11,.child .one .none (.result .none)⟩],key 12,.one,[]⟩

def pairD : Family 38 :=
  ⟨key 13,2,.snoc (.snoc .nil (.univ 0)) (.univ 0),none,0,
   [⟨key 14,.field .one (.var 1) (.field .one (.var 1) (.result .none))⟩],key 15,.one,[]⟩

def sigmaD : Family 38 :=
  ⟨key 16,2,.snoc (.snoc .nil (.univ 0)) (.pi .zero (.var 0) (.univ 0)),none,0,
   [⟨key 17,.field .one (.var 1) (.field .one (.app .zero (.var 1) (.var 0))
     (.result .none))⟩],key 18,.one,[]⟩

def idD : Family 38 :=
  ⟨key 19,2,.snoc (.snoc .nil (.univ 0)) (.var 0),some (.var 1),0,
   [⟨key 20,.result (.atTerm (.var 0))⟩],key 21,.zero,[]⟩

def lists : ListShape 38 := ⟨key 22,key 23,key 24,(key 25,.one),[]⟩

def vecD : Family 38 :=
  ⟨key 26,1,.snoc .nil (.univ 0),some (g 9),0,
   [⟨key 27,.result (.atTerm (g 10))⟩,
    ⟨key 28,.field .zero (g 9) (.field .one (.var 1) (.child .one (.atTerm (.var 1))
      (.result (.atTerm (succ (.var 2))))))⟩],key 29,.one,[]⟩

def finD : Family 38 :=
  ⟨key 30,0,.nil,some (g 9),0,
   [⟨key 31,.field .zero (g 9) (.result (.atTerm (succ (.var 0))))⟩,
    ⟨key 32,.field .zero (g 9) (.child .one (.atTerm (.var 0))
      (.result (.atTerm (succ (.var 1)))))⟩],key 33,.one,[]⟩

def treeD : Family 38 :=
  ⟨key 34,1,.snoc .nil (.univ 0),some (g 9),0,
   [⟨key 35,.field .zero (g 9) (.field .one (.var 1) (.result (.atTerm (.var 1))))⟩,
    ⟨key 36,.field .zero (g 9) (.child .one (.atTerm (.var 0)) (.child .one (.atTerm (.var 1))
      (.result (.atTerm (succ (.var 2))))))⟩],key 37,.one,[]⟩

/-- One table with primitive Pair, dependent Sigma and erased J. -/
def mixed : Library 38 :=
  Library.ofFamilies [emptyD,unitD,bitD,natD,pairD,sigmaD,idD,lists.family,vecD,finD,treeD]

set_option maxHeartbeats 4000000 in
theorem admitted : mixed.admit = true := by decide +kernel

theorem allFamilies {n} {l : Locals 38 n} {t a}
    (v : Checker.Valid mixed l) (h : Checker.Typing mixed l t a) :
    StronglyNormalizing mixed.program t ∧ StronglyNormalizing mixed.program a :=
  Mixed.normalizeBoth admitted v h

theorem everySlot (i : Fin 38) :
    StronglyNormalizing mixed.program (n := 0) (.var i) ∧
    StronglyNormalizing mixed.program (n := 0) (mixed.types i) :=
  allFamilies (l := .empty) trivial .var

private theorem replaceHead {d n} {ds : Library d} {l : Locals d n} {a : Term (d+n)}
    {x : Term (d+(n+1))} (h : Checker.Typing ds (l.push a) x a.weaken) :
    Mixed.Images ds ((l.push a).context ds.signature) ((l.push a).context ds.signature)
      (Slot.cons x (fun i => .var i.succ)) := by
  have skip (t : Term (d+n)) :
      t.weaken.subst (Slot.cons x (fun i => .var i.succ)) = t.weaken := by
    unfold Term.weaken
    rw [Term.subst_rename]
    exact (Term.rename_eq_subst t Fin.succ).symm
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [Locals.context,Context.push,Slot.cons_zero,skip]
    exact h
  | succ i =>
    simp only [Locals.context,Context.push,Slot.cons_succ,skip]
    exact .var

namespace Tail
open Linea.Core.Reducibility.ListShape

def A : T 3 := .var 2
def x : T 3 := .var 1
def xs : T 3 := .var 0
def expanded : T 3 := .app .zero (.lam .zero (.univ 0) (.var 0)) A
def ty : T 3 := .app .zero lists.typeKey.term A
def locals : Locals 38 3 := ((Locals.empty.push (.univ 0)).push (.var 0)).push
  (.app .zero lists.typeKey.term (.var 1))
def motive : T 3 := .lam .zero ty ty.weaken
def project : T 3 := .lam .one A (.lam .zero ty.weaken (.lam .one ty.weaken.weaken (.var 1)))
def rule := lists.family.rule
def elim : T 3 := op rule A motive (lists.nil A) project
def node := lists.cons expanded x xs
def call : T 3 := .app .one elim node
def expected : T 3 := .app .zero motive node
def neutral : T 3 := .app .one elim xs
def replace : Subst (38+3) (38+3) := Slot.cons node (fun i => .var i.succ)

/-- The original local survives the β expansion of the constructor parameter. -/
theorem openTail : Mixed.Steps mixed.program call xs := by
  have e : Mixed.Step mixed.program call (branch rule project x xs neutral) := .root (by decide +kernel)
  exact .snoc (.snoc (.snoc (.snoc .nil e) (.appL (.appL .beta))) (.appL .beta)) .beta

theorem substituted :
    Fixed (d := 38) (n := 3) (m := 3) replace ∧
    Mixed.step mixed.program neutral = none ∧ neutral.subst replace = call ∧
    Mixed.Steps mixed.program (neutral.subst replace) xs :=
  ⟨by intro c; simp only [replace,Slot.decl_succ,Slot.cons_succ,Fin.castLE_refl],
   rfl,rfl,openTail⟩

set_option maxHeartbeats 6000000 in
theorem images : Mixed.Images mixed (locals.context mixed.signature) (locals.context mixed.signature)
    replace :=
  replaceHead (l := (Locals.empty.push (.univ 0)).push (.var 0))
    (a := .app .zero lists.typeKey.term (.var 1))
    (Checker.accepted (r := Checker.tryEqual mixed 16 locals node node ty) (by decide +kernel)).2.2.1

def neutralType : T 3 := .app .zero motive xs

set_option maxHeartbeats 6000000 in
theorem before : Checker.EqualAt mixed locals neutral neutral neutralType :=
  Checker.accepted (r := Checker.tryEqual mixed 16 locals neutral neutral neutralType)
    (by decide +kernel)

/-- Static typing. The projection method returns an erased child. -/
theorem typed : Checker.EqualAt mixed locals call xs expected := by
  have h : Checker.Typing mixed locals call expected :=
    before.2.2.1.subst substituted.1 images
  exact ⟨admitted,before.2.1,h,Mixed.preserve (Library.loaded admitted) before.2.1 h openTail,
    openTail.conv⟩

theorem normalizeBoth :
    StronglyNormalizing mixed.program (neutral.subst replace) ∧ StronglyNormalizing mixed.program expected :=
  allFamilies typed.2.1 typed.2.2.1

theorem normalizeBefore :
    StronglyNormalizing mixed.program neutral ∧ StronglyNormalizing mixed.program neutralType :=
  allFamilies before.2.1 before.2.2.1

end Tail

private theorem reaches {d n} {ds : Library d} {l : Locals d n} {t u a}
    (eq : Checker.EqualAt ds l t u a)
    (h : (match Mixed.Marked.reductionCase ds.program u with | .done _ => true | .next .. => false) = true) :
    Mixed.Steps ds.program t u := by
  have norm : Mixed.Marked.Normal ds.program u := by
    cases e : Mixed.Marked.reductionCase ds.program u with
    | done hn => exact hn
    | next _ _ => simp [e] at h
  obtain ⟨_,p,q⟩ := eq.2.2.2.2.join (Mixed.disjoint (Library.loaded eq.1))
  exact (norm.stop q).symm ▸ p

namespace Indexed

private def lam (q : Grade) (a : T n) (b : T (n+1)) : T n := .lam q a b

def zero : T n := g 10
def one : T n := succ zero
def two : T n := succ one
def fin (i : T n) : T n := .app .zero (g 30) i
def base (i : T n) : T n := .app .zero (g 31) i
def next (i x : T n) : T n := .app .one (.app .zero (g 32) i) x
def value : T n := next one (base zero)

def countMotive : T n := lam .zero (g 9) (lam .zero (fin (.var 0)) (g 9))
def countBase : T n := lam .zero (g 9) zero
def countStep : T n :=
  lam .zero (g 9) (lam .zero (fin (.var 0)) (lam .one (g 9) (succ (.var 0))))
def count (x : T n) : T n := .app .one (.app .zero
  (.app .many (.app .many (.app .zero (g 33) countMotive) countBase) countStep) two) x
def countType : T 0 := .app .zero (.app .zero countMotive two) value

-- Fold a tree carrying Fin 2. Count the payload of the rightmost tip.
-- Selecting the left answer or the predecessor would yield zero.
def tree (i : T n) : T n := .app .zero (.app .zero (g 34) (fin two)) i
def tip (x : T n) : T n := .app .one (.app .zero (.app .zero (g 35) (fin two)) zero) x
def fork : T 0 := .app .one (.app .one (.app .zero (.app .zero (g 36) (fin two)) zero)
  (tip (base one))) (tip value)
def treeMotive : T 0 := lam .zero (g 9) (lam .zero (tree (.var 0)) (g 9))
def leaf : T 0 := lam .zero (g 9) (lam .one (fin two) (count (.var 0)))
def combine : T 0 :=
  lam .zero (g 9) (lam .zero (tree (.var 0)) (lam .one (g 9)
    (lam .zero (tree (.var 2)) (lam .one (g 9) (.var 0)))))
def fold : T 0 := .app .one (.app .zero (.app .many (.app .many
  (.app .zero (.app .zero (g 37) (fin two)) treeMotive) leaf) combine) one) fork
def foldType : T 0 := .app .zero (.app .zero treeMotive one) fork

set_option maxHeartbeats 6000000 in
theorem finTyped : Checker.EqualAt mixed .empty (count value) one countType :=
  Checker.accepted (r := Checker.tryEqual mixed 24 .empty (count value) one countType)
    (by decide +kernel)

set_option maxHeartbeats 10000000 in
theorem treeTyped : Checker.EqualAt mixed .empty fold one foldType :=
  Checker.accepted (r := Checker.tryEqual mixed 32 .empty fold one foldType)
    (by decide +kernel)

theorem reductions :
    Mixed.Steps mixed.program (count value) (one (n := 0)) ∧ Mixed.Steps mixed.program fold one :=
  ⟨reaches finTyped (by decide +kernel),reaches treeTyped (by decide +kernel)⟩

theorem normalizeBoth :
    (StronglyNormalizing mixed.program (n := 0) (count value) ∧ StronglyNormalizing mixed.program countType) ∧
    (StronglyNormalizing mixed.program fold ∧ StronglyNormalizing mixed.program foldType) :=
  ⟨allFamilies finTyped.2.1 finTyped.2.2.1,allFamilies treeTyped.2.1 treeTyped.2.2.1⟩

end Indexed

namespace Outside

/- A family B A x with an unrestricted recursor.
   point x                  : B A x
   join x l f r             : B A x
   where l : B A x, f : A → A and r : B A (f x).
   The index of r reads fields stored on opposite sides of l. -/
def familyKey : Key 4 := ⟨40,0⟩
def pointKey : Key 4 := ⟨51,1⟩
def joinKey : Key 4 := ⟨63,2⟩
def elimKey : Key 4 := ⟨70,3⟩
def family : Family 4 :=
  ⟨familyKey,1,.snoc .nil (.univ 0),some (.var 0),0,
    [⟨pointKey,.field .one (.var 0) (.result (.atTerm (.var 0)))⟩,
     ⟨joinKey,.field .one (.var 0) (.child .one (.atTerm (.var 0))
       (.field .one (.pi .one (.var 2) (.var 3))
         (.child .one (.atTerm (.app .one (.var 0) (.var 2)))
           (.result (.atTerm (.var 3))))))⟩],elimKey,.many,[]⟩

def ds : Library 4 := Library.ofFamilies [family]
theorem admitted : ds.admit = true := by decide +kernel

abbrev S (n : Nat) := Term (4+n)
def endo (a : S n) : S n := .pi .one a a.weaken
def fiber (a i : S n) : S n := .app .zero (.app .zero familyKey.term a) i
def locals : Locals 4 5 :=
  ((((Locals.empty.push (.univ 0)).push (.var 0)).push
    (fiber (.var 1) (.var 0))).push (endo (.var 2))).push
      (fiber (.var 3) (.app .one (.var 0) (.var 2)))

def A : S 5 := .var 4
def x : S 5 := .var 3
def l : S 5 := .var 2
def f : S 5 := .var 1
def r : S 5 := .var 0
def fx : S 5 := .app .one f x
def betaA : S 5 := .app .zero (.lam .zero (.univ 0) (.var 0)) A
def point : S 5 := .app .one (.app .zero pointKey.term A) fx
def node : S 5 := .app .one (.app .one (.app .one (.app .one
  (.app .zero joinKey.term betaA) x) l) f) r

private def bindW (a : S n) (b : S (n+1)) : S n := .lam .many a b
def motive : S 5 := .lam .zero A (.lam .zero (fiber (n := 6) A.weaken (.var 0)) (.var 6))
def leaf : S 5 := bindW A (.var 0)
def right : S 5 :=
  bindW A (bindW (fiber (.var 5) (.var 0)) (bindW (.var 6)
    (bindW (endo (.var 7)) (bindW (fiber (.var 8) (.app .one (.var 0) (.var 3)))
      (bindW (.var 9) (.var 0))))))
def op : S 5 := .app .many (.app .many (.app .zero (.app .zero elimKey.term A) motive) leaf) right
def invoke (i t : S 5) : S 5 := .app .many (.app .zero op i) t
def call := invoke x node
def expected : S 5 := .app .zero (.app .zero motive x) node
def replace : Subst (4+5) (4+5) := Slot.cons point (fun i => .var i.succ)
def dispatch : S 5 := .app .many (.app .many (.app .many (.app .many
  (.app .many (.app .many right x) l) (invoke x l)) f) r) (invoke fx r)

theorem split :
    Mixed.Step ds.program call dispatch ∧
    Fixed (d := 4) (n := 5) (m := 5) replace ∧
    Mixed.step ds.program (invoke fx r) = none ∧
    (invoke fx r).subst replace = invoke fx point ∧
    Mixed.Step ds.program (invoke fx point) (.app .many leaf fx) :=
  ⟨.root (by decide +kernel),
   by intro c; simp only [replace,Slot.decl_succ,Slot.cons_succ,Fin.castLE_refl],
   rfl,rfl,.root (by decide +kernel)⟩

set_option maxHeartbeats 6000000 in
theorem typed : Checker.EqualAt ds locals call (invoke fx r) expected :=
  Checker.accepted (r := Checker.tryEqual ds 28 locals call (invoke fx r) expected) (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem images : Mixed.Images ds (locals.context ds.signature) (locals.context ds.signature) replace :=
  replaceHead (l := (((Locals.empty.push (.univ 0)).push (.var 0)).push
      (fiber (.var 1) (.var 0))).push (endo (.var 2)))
    (a := fiber (.var 3) (.app .one (.var 0) (.var 2)))
    (Checker.accepted (r := Checker.tryEqual ds 16 locals point point (fiber A fx))
      (by decide +kernel)).2.2.1

/-- Contract the two generated calls before contracting the method.
The right recursive call reduces in argument position. -/
theorem reduces : Mixed.Steps ds.program (call.subst replace) fx := by
  have root := split.1.subst split.2.1
  have child := split.2.2.2.2
  have p := Path.snoc (.snoc .nil root) (Mixed.Step.appR child)
  have q := Path.snoc p (Mixed.Step.appR Mixed.Step.beta)
  exact .snoc (.snoc (.snoc (.snoc (.snoc (.snoc q
    (.appL (.appL (.appL (.appL (.appL .beta)))))) (.appL (.appL (.appL (.appL .beta)))))
    (.appL (.appL (.appL .beta)))) (.appL (.appL .beta))) (.appL .beta)) .beta

theorem substituted : Checker.EqualAt ds locals (call.subst replace) fx (expected.subst replace) := by
  have h := typed.2.2.1.subst split.2.1 images
  exact ⟨admitted,typed.2.1,h,Mixed.preserve (Library.loaded admitted) typed.2.1 h reduces,
    reduces.conv⟩

theorem normalizeBoth :
    (StronglyNormalizing ds.program call ∧ StronglyNormalizing ds.program expected) ∧
    (StronglyNormalizing ds.program (call.subst replace) ∧ StronglyNormalizing ds.program (expected.subst replace)) :=
  ⟨Mixed.normalizeBoth admitted typed.2.1 typed.2.2.1,
    Mixed.normalizeBoth admitted substituted.2.1 substituted.2.2.1⟩

end Outside

section
open DeclarationTests DeclarationTests.Indexed

/-- The child index evaluates at the constructor's parameter.
The recursive call keeps the independently reducing eliminator prefix. -/
theorem unequalPeak :
    StronglyNormalizing ds.program peak ∧ StronglyNormalizing ds.program expected :=
  Mixed.normalizeBoth DeclarationTests.admitted unequal.1 unequal.2.1

theorem unequalMiddle :
    StronglyNormalizing ds.program middle ∧ StronglyNormalizing ds.program expected :=
  Mixed.normalizeBoth DeclarationTests.admitted unequal.1
    (Mixed.Checked.preserve loaded unequal bothPaths.2.1).2.1
end

section
variable {d n : Nat} {ds : Library d}

private def decideAdmitted (ok : ds.admit = true) (l : Locals d n)
    (t a : Term (d+n)) (u : Budget n) :
    Decidable (Checker.Judgment ds l t a u) :=
  Checker.decideCheck ok l t a u

open ReducibilityTests
def unrestrictedProjection : Bool :=
  match Checker.decideEqual ReducibilityTests.admitted
      locals callW tail ty with
  | .isTrue _ => true
  | .isFalse _ => false

#guard unrestrictedProjection
end

end NormalizationTests
