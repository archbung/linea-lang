import Linea.Core

/-! Check the public operations against the allowed pairs of branch demands. -/
namespace Tests
open Linea.Core

private def expected : Grade → Grade → Grade → Bool
  | .zero, .zero, .zero => true
  | .one, .one, .one => true
  | _, _, .many => true
  | _, _, _ => false

theorem branch_table (a b limit : Grade) :
    decide (Grade.join a b ≤ limit) = expected a b limit := by
  cases a <;> cases b <;> cases limit <;> rfl

#guard decide (Grade.join .one .one ≤ .one)
#guard !(decide (Grade.join .one .zero ≤ .one))
#guard !(decide (Grade.join .zero .one ≤ .one))
#guard decide (Grade.join .zero .one ≤ .many)
#guard !(decide (Grade.join .zero .zero ≤ .one))

/- A free variable under a lambda stays free. The annotation uses the outer scope. -/
def underBinder : Term 2 :=
  .lam .one (.var 0) (.app .many (.var 1) (.var 0))

theorem avoids_capture :
    underBinder.instantiate (.var 0) =
      .lam .one (.var 0) (.app .many (.var 1) (.var 0)) := by decide

#guard underBinder.instantiate (.var 0) !=
  .lam .one (.var 0) (.app .many (.var 0) (.var 0))

-- A simultaneous replacement must not substitute again inside its own images.
#guard (Term.app .zero (.var 0) (.var 1) : Term 2).subst
    (Fin.cases (.var 1 : Term 2) (fun _ => .univ 3)) ==
  .app .zero (.var 1) (.univ 3)

#guard (Term.pi .many (.univ 2) (.var 1) : Term 1).weaken ==
  .pi .many (.univ 2) (.var 2)

-- Growing one declaration to two leaves local zero alone and moves the old
-- declaration past the new slot. Under the binder its index is now three.
def withDecl : Term (1+1) := .pi .zero (.var 0) (.app .one (.var 2) (.var 0))

#guard withDecl.grow (by decide : 1 ≤ 2) ==
  .pi .zero (.var 0) (.app .one (.var 3) (.var 0))

-- A local can be replaced by a new declaration while the old level stays fixed.
def replaceLocal : Subst (1+1) (2+1) :=
  Subst.ofLocals (n := 1) (m := 1) (by decide : 1 ≤ 2)
    (fun _ => .var (Slot.decl (n := 1) 1))

#guard (Term.app .one (.var 1) (.var 0)).subst replaceLocal ==
  .app .one (.var 2) (.var 1)

theorem swap_rejected :
    ¬ Subst.Preserves (n := 0) (m := 0) (Nat.le_refl 2) (fun i => .var i.rev) := by
  intro h
  exact (by decide : (Term.var (Slot.decl (n := 0) (0 : Fin 2)).rev) ≠
    Term.var (Slot.decl (n := 0) (0 : Fin 2))) (h 0)

end Tests
