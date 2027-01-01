import Linea.Core.Mixed.MarkReplyBase
import Linea.Core.Mixed.RowTyped

/-! A visible constructor supplies its graded arguments in declaration
order. The family head A carries the actual erased parameters and B is
the expected result, including the selector when present. -/
namespace Linea.Core.Mixed.Marked
open Dispatch (Args applyArgs)
variable {d k n : Nat} {b c : Bool} {ds : Program d}

/-- Ordinary membership on a nonrecursive constructor. -/
def fieldsAt (M : Ordinary ds) {k} (fs : Fields d c k) (s : Subst (d+k) (d+n))
    (A B : Term (d+n)) (xs : Args (d+n)) : Prop :=
  match fs, xs with
  | .result i, [] => Conv ds (i.applyTo A s) B
  | .field q a rest, (u,x)::ys => q = u ∧ M.Comp x (a.subst s) ∧
      fieldsAt M rest (Slot.cons x s) A B ys
  | _, _ => False

def rowAt (M : Ordinary ds) (X : FamilyAt d n) {k} (row : ResponseRow d c b k)
    (s : Subst (d+k) (d+n)) (A B : Term (d+n)) (xs : Args (d+n)) : Prop :=
  match row, xs with
  | .result i, [] => Conv ds (i.applyTo A s) B
  | .field q a rest, (u,x)::ys => q = u ∧ M.Comp x (a.subst s) ∧
      rowAt M X rest (Slot.cons x s) A B ys
  | .child q p rest, (u,x)::ys => q = u ∧ replyAt M X p s x ∧
      rowAt M X rest (Slot.cons x s) A B ys
  | _, _ => False

/-- Marking forbids dependence on earlier marked slots. Their images
can be arbitrary in the formation of the suffix. Ordinary slots need
only be considered at computable inputs. -/
def RowForm (M : Ordinary ds) {n k} (I : Indices d n) (S : Term (d+n))
    (row : ResponseRow d c b k) (s : Subst (d+k) (d+n)) : Prop :=
  match row with
  | .result _ => True
  | .field _ a rest => M.Form (a.subst s) ∧
      ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → ∀ x, M.Comp x ((a.subst s).rename r) →
        RowForm M (Indices.move I r) (S.rename r) rest (extendAt s r x)
  | .child _ p rest => ReplyForm M I S p s ∧
      ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → ∀ x,
        RowForm M (Indices.move I r) (S.rename r) rest (extendAt s r x)

def HeadSN (ds : Program d) (ctor : Term (d+n)) : Prop :=
  ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → ∀ ys : Args (d+m),
    (∀ a ∈ ys, StronglyNormalizing ds a.2) → StronglyNormalizing ds (applyArgs (ctor.rename r) ys)

end Linea.Core.Mixed.Marked
