import CoreTests.Sorting.Computation
import CoreTests.Reify

/-! Reify intermediate terms so kernel reduction does not have to
recompute the preceding passes at each variable occurrence. The replay
checks every step, the lengths, and equality of the two endpoints. -/
namespace Tests.Sorting.Sweeps
open Linea.Core Tests.Prelude
variable {n : Nat} {ds : Library width}

def follow (ds : Library width) : Nat → T n → List (T n) → Option (T n)
  | 0, t, [] => some t
  | k+1, t, u::us => if sweep ds 64 t = u then follow ds k u us else none
  | _, _, _ => none

theorem follow_eq {k : Nat} {t u : T n} {xs : List (T n)}
    (h : follow ds k t xs = some u) : run ds k t = u := by
  induction k generalizing t xs with
  | zero => cases xs <;> simp_all only [follow,run,Option.some.injEq, reduceCtorEq]
  | succ k ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [follow] at h
      split at h
      · rename_i e
        rw [run,e]
        exact ih h
      · contradiction

def replay (ds : Library width) : List (T n × T n) → List (List (T n)) → Bool
  | [], [] => true
  | (x,y)::ps, l::r::ts =>
    match follow ds 8 x l, follow ds 8 y r with
    | some a,some b => decide (a = b) && replay ds ps ts
    | _,_ => false
  | _, _ => false

theorem verified {ps : List (T n × T n)} (ts : List (List (T n))) (h : replay ds ps ts = true) :
    ps.all (fun p => Code.test ds p.1 p.2) = true := by
  induction ps generalizing ts with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    match ts with
    | [] | [_] => contradiction
    | l::r::ts =>
      rw [replay] at h
      split at h <;> try contradiction
      rename_i a b f g
      obtain ⟨e,k⟩ := Bool.and_eq_true_iff.mp h
      rw [List.all_cons, Bool.and_eq_true]
      refine ⟨Bool.or_eq_true_iff.mpr (.inl ?_),ih ts k⟩
      exact decide_eq_true ((follow_eq f).trans ((of_decide_eq_true e).trans (follow_eq g).symm))

open Lean in
private def listExpr (a : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x r => mkApp3 (mkConst ``List.cons [.zero]) a x r)
    (mkApp (mkConst ``List.nil [.zero]) a)

open Lean in
def traces (name : Name) (ds : Library width) (ps : List (T n × T n)) : Declaration :=
  let term := mkApp (mkConst ``Linea.Core.Term) (toExpr (width+n))
  let list := (mkConst ``List [.zero])
  let emit := fun x : T n => Id.run do
    let mut t := x
    let mut rev := []
    for _ in [:8] do
      t := sweep ds 64 t
      rev := Tests.Reify.encode t :: rev
    return listExpr term rev.reverse
  .defnDecl {
    name, levelParams := [], type := mkApp list (mkApp list term)
    value := listExpr (mkApp list term) (ps.flatMap fun p => [emit p.1,emit p.2])
    hints := .regular 1, safety := .safe }

end Tests.Sorting.Sweeps
