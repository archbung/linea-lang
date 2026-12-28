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

end Tests
