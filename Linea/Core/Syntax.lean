import Linea.Core.Grade

/-!
# Scoped Core terms

A variable is a de Bruijn index, with zero the newest slot. Both the type
of a parameter and the argument of an application live in the outer scope.
Only the codomain and the lambda body gain a slot. See de Bruijn (1972),
*Lambda calculus notation with nameless dummies*.

The scope index rules out dangling variables. Types, usage bounds and the
agreement between a function's grade and an application's grade are separate
judgments.
-/
namespace Linea.Core

/-- Five term forms. A scope of size `n` includes any declaration slots. -/
inductive Term : Nat → Type where
  | var {n} (index : Fin n) : Term n
  | univ {n} (level : Nat) : Term n
  | pi {n} (grade : Grade) (domain : Term n) (codomain : Term (n+1)) : Term n
  | lam {n} (grade : Grade) (domain : Term n) (body : Term (n+1)) : Term n
  | app {n} (grade : Grade) (fn arg : Term n) : Term n
  deriving DecidableEq

abbrev Ren (n m : Nat) := Fin n → Fin m
abbrev Subst (n m : Nat) := Fin n → Term m

variable {n m : Nat}

/-- Extend an environment with a constant-time lookup. Recursing through
all smaller indices at each binder makes nested lookups expensive. -/
def Slot.cons {α : Type} (x : α) (xs : Fin n → α) : Fin (n+1) → α
  | ⟨0, _⟩ => x
  | ⟨i+1, h⟩ => xs ⟨i, Nat.lt_of_succ_lt_succ h⟩

theorem Slot.cons_eq {α : Type} (x : α) (xs : Fin n → α) :
    Slot.cons x xs = Fin.cases x xs := by
  funext i
  cases i using Fin.cases <;> rfl

@[simp] theorem Slot.cons_zero {α : Type} (x : α) (xs : Fin n → α) :
    Slot.cons x xs 0 = x := rfl

@[simp] theorem Slot.cons_succ {α : Type} (x : α) (xs : Fin n → α) (i : Fin n) :
    Slot.cons x xs i.succ = xs i := rfl

/-- Bind a fresh variable on both sides of a renaming. -/
def Ren.lift (r : Ren n m) : Ren (n+1) (m+1) :=
  Slot.cons 0 (fun i => (r i).succ)

/-- Rename all free slots, retaining universe levels and grades. -/
def Term.rename {n m : Nat} (r : Ren n m) : Term n → Term m
  | .var i => .var (r i)
  | .univ l => .univ l
  | .pi q a b => .pi q (a.rename r) (b.rename (Ren.lift r))
  | .lam q a b => .lam q (a.rename r) (b.rename (Ren.lift r))
  | .app q f x => .app q (f.rename r) (x.rename r)

/-- Make room for one new local at index zero. -/
def Term.weaken (t : Term n) : Term (n+1) := t.rename Fin.succ

/-- Keep the bound variable and shift each old image past it, avoiding capture.
An image referring to outer slot 0 must refer to slot 1 in the body.
The domain stays outside the binder and uses the original substitution. -/
def Subst.lift (s : Subst n m) : Subst (n+1) (m+1) :=
  Slot.cons (.var 0) (fun i => (s i).weaken)

/-- Simultaneously replace free slots. Images are already in the target scope. -/
def Term.subst {n m : Nat} (s : Subst n m) : Term n → Term m
  | .var i => s i
  | .univ l => .univ l
  | .pi q a b => .pi q (a.subst s) (b.subst (Subst.lift s))
  | .lam q a b => .lam q (a.subst s) (b.subst (Subst.lift s))
  | .app q f x => .app q (f.subst s) (x.subst s)

/-- Discharge the newest binder with an argument in the outer scope. -/
def Term.instantiate (body : Term (n+1)) (arg : Term n) : Term n :=
  body.subst (Fin.cases arg Term.var)

end Linea.Core
