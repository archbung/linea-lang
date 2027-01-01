import Linea.Core.Mixed.RealData

/-! A constructor with two recursive children, a function field between
them, and an index that uses the function and an earlier ordinary field. -/
namespace Tests.LiteralStrengthening
open Linea.Core

private def key (i : Fin 4) : Key 4 := ⟨i.val,i⟩

-- D (A : U₀) (i : A). The node telescope binds x, left, f, right.
-- The children have indices x and f x respectively.
private def node (domain : Term 7) (second : Term 8) (result : Term 9) :
    Constructor 4 true 1 :=
  ⟨key 2, .field .one (.var 0) (.child .one (.atTerm (.var 0))
    (.field .many domain (.child .zero (.atTerm second) (.result (.atTerm result)))))⟩

private def tree (c : Constructor 4 true 1) : Family 4 :=
  ⟨key 0,1,.snoc .nil (.univ 0),some (.var 0),0,
    [⟨key 1,.field .one (.var 0) (.result (.atTerm (.var 0)))⟩,c],key 3,.one,[]⟩

private def domain : Term 7 := .pi .one (.var 2) (.var 3)
private def second : Term 8 := .app .one (.var 0) (.var 2)
private def result : Term 9 := .app .one (.var 1) (.var 3)
private def branch := node domain second result

private def block (c : Constructor 4 true 1) : Mixed.Instance 4 := ⟨⟨0,[]⟩,tree c⟩

private theorem accepted : Mixed.admit [.data (block branch)] = true := by decide +kernel

private theorem branchIndependent :
    branch.fields.independent (allowed (fun j => j.val < (key 0).level.val)) :=
  Mixed.Real.independent accepted (a := block branch) (c := branch) (.head _) (.tail _ (.head _))

-- The original scope check allows every earlier local. Attempt to use
-- left in the domain or second index, and right in the result index.
private def blocked (c : Constructor 4 true 1) : Bool :=
  (tree c).annotations && !(Mixed.admit [.data (block c)])

#guard blocked (node (.var 0) second result)
#guard blocked (node domain (.app .one (.var 0) (.var 1)) result)
#guard blocked (node domain second (.var 0))

-- The stronger conclusion itself excludes right, independently of inference.
private theorem excludesRight : ¬ (node domain second (.var 0)).fields.independent
    (allowed (fun j => j.val < (key 0).level.val)) := fun h => h.2.2.2.2

end Tests.LiteralStrengthening
