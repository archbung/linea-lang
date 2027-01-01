import Linea.Core.Mixed.MarkReply

/-! Open the body of a generated request. The same actual argument
supplies the next request's environment and the transition application. -/
namespace Linea.Core.Mixed.Marked
variable {d k n m : Nat} {b : Bool} {r : Ren (d+n) (d+m)}

private theorem openFixed (hr : LocalRen r) (a : Term (d+m)) : Fixed (openAt r a) := by
  intro i
  unfold openAt
  rw [Slot.decl_succ, Slot.cons_succ, hr.fixed i]
  rfl

theorem requestType (cat : Catalog d) (v : Option Nat) (res : Result d b (k+1))
    (s : Subst (d+k) (d+n)) (R : Term (d+n)) (hr : LocalRen r) (a : Term (d+m)) :
    ((resultType cat v (k := k+1) (n := n+1) R.weaken (Subst.lift s) res).rename
      (Ren.lift r)).instantiate a =
      resultType cat v (k := k+1) (R.rename r) (extendAt s r a) res := by
  rw [openAt_eq, resultType_subst (openFixed hr a), openAt_weaken, ← openAt_extend (r := r) s a]
  rfl

theorem requestAction {cat : Catalog d} {v : Nat} {res : Result d b (k+1)}
    {s : Subst (d+k) (d+n)} {S R g x : Term (d+n)} {q : Grade} {body : Term (d+(n+1))}
    (ht : action cat v (n := n+1) res (Subst.lift s) S.weaken R.weaken g.weaken
      (.app q x.weaken (.var 0)) = some body)
    (hr : LocalRen r) (a : Term (d+m)) :
    action cat v res (extendAt s r a) (S.rename r) (R.rename r) (g.rename r)
      (.app q (x.rename r) a) = some ((body.rename (Ren.lift r)).instantiate a) := by
  have e := action_subst (openFixed hr a) cat v res (Subst.lift s) S.weaken R.weaken
    g.weaken (.app q x.weaken (.var 0))
  rw [ht, Option.map_some, openAt_weaken, openAt_weaken, openAt_weaken,
    Term.subst, openAt_weaken] at e
  rw [openAt_eq, ← openAt_extend (r := r) s a]
  exact e.symm

end Linea.Core.Mixed.Marked
