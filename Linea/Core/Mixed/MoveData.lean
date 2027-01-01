import Linea.Core.Mixed.Data
import Linea.Core.GrowDispatch

/-! `dataCode_grow` transports the compiled arms themselves. The constructor
order and both grade lists stay fixed when inserting declarations. -/
namespace Linea.Core.Mixed
open Dispatch
variable {d e : Nat} (h : d ≤ e)

theorem variables_grow (gs : List Grade) :
    variables e gs = argsGrow h (variables d gs) := by
  simp only [variables, argsGrow, List.map_ofFn, Function.comp_def, Term.grow_loc]

private theorem dataArm_grow (r : Rule d) (c : r.owner.Ctor) (a : (r.grow h).owner.Ctor)
    (key : a.key.level = c.key.level.castLE h)
    (grades : ctorGrades (r.grow h).owner a = ctorGrades r.owner c)
    (body : ∀ {n} (xs ys : Args (d+n)),
      contract (r.grow h) a (argsGrow h xs) (argsGrow h ys) = (contract r c xs ys).grow h) :
    dataArm (r.grow h) a = (dataArm r c).grow h := by
  have elim : elimGrades (r.grow h).owner = elimGrades r.owner := elim_grow h _
  dsimp only [dataArm, Arm.grow]
  rw [key, grades, elim, variables_grow h, ← body]
  simp only [argsGrow, List.map_take, List.map_drop]

theorem dataCode_grow (r : Rule d) : dataCode (r.grow h) = (dataCode r).grow h := by
  have elim : elimGrades (r.grow h).owner = elimGrades r.owner := elim_grow h _
  dsimp only [dataCode, Code.grow]
  rw [elim, List.map_map]
  congr 1
  suffices moves : ∃ move : r.owner.Ctor → (r.grow h).owner.Ctor,
      (r.grow h).owner.ctors = r.owner.ctors.map move ∧
      ∀ c, dataArm (r.grow h) (move c) = (dataArm r c).grow h by
    obtain ⟨move, cs, arms⟩ := moves
    rw [cs, List.map_map]
    exact congrArg (fun f => r.owner.ctors.map f) (funext arms)
  have live : (r.grow h).scheme.scrut = r.scheme.scrut := rfl
  obtain ⟨⟨key, k, p, i, u, cs, m, l, more⟩, slot⟩ := r
  cases i
  all_goals
    refine ⟨Constructor.grow h, rfl, ?_⟩
    intro c
    apply dataArm_grow h
    · rfl
    · simp only [ctorGrades, Rule.grow, Family.grow, Constructor.grow, grow_grades]
    · intro n xs ys
      dsimp only [contract, Rule.key, Rule.grow, growSlot]
      rw [grow_supply h live _ _ _ (show Fixed (parameters k ys) from Subst.preserves_ofLocals _ _),
        grow_args, grow_arg, grow_parameters, Key.grow_term]
      simp only [Family.grow, Constructor.grow, List.length_map, List.findIdx_map,
        argsGrow, List.map_take, List.map_drop]
      rfl

end Linea.Core.Mixed
