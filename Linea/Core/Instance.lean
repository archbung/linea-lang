import Linea.Core.Scheme
import Linea.Core.Mixed.Reduction

/-! From uniform checking to a concrete Core judgment. The type comparison
can exhibit a common reduct by grade-matched beta steps under binders.
Exhausting the search does not prove inequivalence. -/
namespace Linea.Core.Scheme
variable {p d n : Nat}

namespace Expr
def contract (q : Grade) (t x : Expr p n) : Expr p n :=
  match t with
  | .lam r _ b => if q = r then b.openAt x else .app q t x
  | _ => .app q t x

def pass {n} : Expr p n → Expr p n
  | .app q t x => contract q (pass t) (pass x)
  | .lam q a b => .lam q (pass a) (pass b)
  | .pi q a b => .pi q (pass a) (pass b)
  | x => x

def reduce {n} (t : Expr p n) : Nat → Expr p n
  | 0 => t
  | k+1 => if t.eq t.pass then t else reduce t.pass k

def fits (fuel : Nat) {n} (a b : Expr p n) :=
  a.eq b || (a.reduce fuel).eq (b.reduce fuel)

variable (ds : Mixed.Program d) (ρ : Val p)
theorem contract_conv (q : Grade) (t x : Expr p (d+n)) :
    Mixed.Conv ds (n := n) (.app q (t.atLevels ρ) (x.atLevels ρ)) ((contract q t x).atLevels ρ) := by
  cases t <;> try exact .refl _
  rw [contract]
  split
  · rename_i h
    rw [h,atLevels,at_open]
    exact .red .beta
  · exact .refl _

theorem pass_conv {n} (t : Expr p (d+n)) :
    Mixed.Conv ds (n := n) (t.atLevels ρ) (t.pass.atLevels ρ) := by
  cases t with
  | var | univ => exact .refl _
  | pi q a b => exact .pi q (pass_conv a) (pass_conv (n := n+1) b)
  | lam q a b => exact .lam q (pass_conv a) (pass_conv (n := n+1) b)
  | app q t x => exact .trans (.app q (pass_conv t) (pass_conv x)) (contract_conv ds ρ _ _ _)
termination_by sizeOf t

theorem reduce_conv (t : Expr p (d+n)) (fuel : Nat) :
    Mixed.Conv ds (n := n) (t.atLevels ρ) ((t.reduce fuel).atLevels ρ) := by
  induction fuel generalizing t with
  | zero => exact .refl _
  | succ k ih =>
    rw [reduce]
    split
    · exact .refl _
    · exact .trans (pass_conv ds ρ t) (ih _)

theorem fits_conv {t x : Expr p (d+n)} {fuel : Nat} (ok : fits fuel t x = true) :
    Mixed.Conv ds (n := n) (t.atLevels ρ) (x.atLevels ρ) := by
  rcases Bool.or_eq_true_iff.mp ok with h|h
  · rw [agrees ρ h]; exact .refl _
  · have left := reduce_conv (n := n) ds ρ t fuel
    rw [agrees ρ h] at left
    exact left.trans (reduce_conv ds ρ x fuel).symm

end Expr

/-- A definition after resolving its term binders and the global slots it
references. Open function arguments remain as binders in the term. -/
structure Definition (d : Nat) where
  term : Term d
  type : Term d

end Linea.Core.Scheme
