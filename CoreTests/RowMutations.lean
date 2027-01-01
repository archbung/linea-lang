import Linea.Core.Public

/-! Exercise row distinctions through generated signatures, admission and
root steps. Each rejected table has a nearby admitted version. -/
namespace RowMutationTests
open Linea.Core

private def key (i : Fin 4) : Key 4 := ⟨i.val, i⟩

-- T has constructors Z and S. Both spellings give S the type %0 T → T.
private def tree (fields : Fields 4 false 0) : Family 4 :=
  ⟨key 0, 0, .nil, none, 0, [⟨key 1, .result .none⟩, ⟨key 2, fields⟩], key 3, .one, []⟩

private def child := tree (.child .zero .none (.result .none))
private def ordinary := tree (.field .zero (.var 3) (.result .none))

example : (Library.ofFamilies [child]).admit = true := by decide +kernel
example : (Library.ofFamilies [ordinary]).load = true ∧ ordinary.annotations = false ∧
    (Library.ofFamilies [ordinary]).admit = false := by decide +kernel

example : (Library.ofFamilies [child]).signature.types 1 = (Library.ofFamilies [ordinary]).signature.types 1 ∧
    child.methodGrade = .many ∧ ordinary.methodGrade = .one := by decide +kernel

-- Read S's method domain under the motive P and the base case.
-- The child adds a binder for P t before returning P (S t).
private def stepDomain (D : Family 4) : Option (Term (4+2)) :=
  match (Library.ofFamilies [D]).signature.types 0 with
  | .pi _ _ (.pi _ _ (.pi _ s _)) => some s
  | _ => none

example : stepDomain child = some (.pi .zero (.var 5)
      (.pi .zero (.app .zero (.var 2) (.var 0))
        (.app .zero (.var 3) (.app .zero (.var 5) (.var 1))))) ∧
    stepDomain ordinary = some (.pi .zero (.var 5)
      (.app .zero (.var 2) (.app .zero (.var 4) (.var 0)))) := by decide +kernel

-- The open slots are the motive, base and step method, newest last.
-- Only the marked child supplies an induction hypothesis, even at grade zero.
private def recursor (q : Grade) : Term (4+3) :=
  .app q (.app q (.app .zero (.var 3) (.var 2)) (.var 1)) (.var 0)

private def call (q : Grade) : Term (4+3) :=
  .app .one (recursor q) (.app .zero (.var 4) (.var 5))

private def answer : Term (4+3) :=
  .app .zero (.app .zero (.var 0) (.var 5)) (.app .one (recursor .many) (.var 5))

example : Mixed.step (Library.ofFamilies [child]).program (call .many) = some answer ∧
    Mixed.step (Library.ofFamilies [ordinary]).program (call .one) = some (.app .zero (.var 0) (.var 5)) :=
  by decide +kernel

-- Reuse the same levels twice. The first rule determines both method
-- sharing and dispatch, even when only the second rule would fire.
example : (Library.ofFamilies [child, ordinary]).load = false ∧
    ((Library.ofFamilies [child, ordinary]).signature.choice 3).isNone = true ∧
    ((Library.ofFamilies [ordinary, child]).signature.choice 3).isSome = true ∧
    Mixed.step (Library.ofFamilies [child, ordinary]).program (call .many) = some answer ∧
    Mixed.step (Library.ofFamilies [ordinary, child]).program (call .many) = none := by decide +kernel

-- The primary mode defaults to result level zero.
private def unitWith (mode : ElimMode) : Family 4 :=
  ⟨key 0, 0, .nil, none, 0, [⟨key 1, .result .none⟩], key 2, .one, [(key 3, mode)]⟩

private def duplicate := unitWith ⟨.one, some 0⟩

example : (Library.ofFamilies [duplicate]).load = true ∧ duplicate.modesOK = false ∧
    (Library.ofFamilies [duplicate]).admit = false ∧ (Library.ofFamilies [unitWith ⟨.one, some 1⟩]).admit = true :=
  by decide +kernel

-- On an open Unit argument the source step is stuck. Erased scrutiny
-- reconstructs the unique constructor and selects the method.
private def units : Library 4 := Library.ofFamilies [unitWith .zero]
private def openCall : Term (4+1) :=
  .app .zero (.app .one (.app .zero (.var 1) (.lam .zero (.var 4) (.var 5))) (.var 3)) (.var 0)

example : units.admit = true ∧ Mixed.step units.program openCall = none ∧
    Mixed.Runtime.root units (Runtime.erase openCall) = some (.var 3) := by decide +kernel

end RowMutationTests
