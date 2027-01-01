import Linea.Core.Row

/-! Check substitution under dependent replies and decoding at grade zero
on raw rows. The response and the successor can be indexed independently. -/
namespace RowScopeTests
open Linea.Core

private def appVars {n : Nat} (f x : Fin n) : Term n := .app .zero (.var f) (.var x)

private def expand : Subst 1 2 := fun _ => appVars 1 0

-- The first reply depends on the payload, the second on the first reply.
-- The target sees both replies. In the suffix, slot 1 is the payload again
-- because only the closure joins the row.
private def indexedTarget : ResponseRow 0 false true 1 :=
  .field .one (.var 0) (.child .many
    (.bind .zero (appVars 1 0) (.bind .one (appVars 2 0)
      (.direct (.atTerm (.app .zero (appVars 3 1) (.var 0))))))
    (.field .zero (appVars 2 1) (.result .none)))

example : Row.subst (m := 2) Reply.subst expand indexedTarget =
    .field .one (appVars 1 0) (.child .many
      (.bind .zero (.app .zero (appVars 2 1) (.var 0))
        (.bind .one (.app .zero (appVars 3 2) (.var 0))
          (.direct (.atTerm (.app .zero (.app .zero (appVars 4 3) (.var 1)) (.var 0))))))
      (.field .zero (.app .zero (appVars 3 2) (.var 1)) (.result .none))) := rfl

-- Here the closure is erased and the reply is linear.
private def indexedResult : ResponseRow 0 true false 1 :=
  .child .zero (.bind .one (.var 0) (.direct .none)) (.result (.atTerm (.var 1)))

example : Row.subst (m := 2) Reply.subst expand indexedResult =
    .child .zero (.bind .one (appVars 1 0) (.direct .none))
      (.result (.atTerm (appVars 2 1))) := rfl

-- Erasing both grades still leaves a reply binder to distinguish from a direct child.
private def erased (p : Reply 0 false 0) : ResponseRow 0 false false 0 :=
  .child .zero p (.result .none)

example : (erased (.bind .zero (.univ 0) (.direct .none))).toData = none := rfl
example : (erased (.direct .none)).toData = some (.child .zero .none (.result .none)) := rfl

end RowScopeTests
