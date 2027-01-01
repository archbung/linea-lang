import Linea.Core.Mixed.MarkDispatch

/-! An interpretation may vary with the local context. Coverage records
the smaller interpretations needed to compare ordinary payload fields. -/
namespace Linea.Core.Mixed.Marked
variable {d n : Nat} {b : Bool}

def Covers (I : Term (d+n) → Pred (d+n)) (R : Term (d+n) → Pred (d+n) → Prop)
    {k} (s : Subst (d+k) (d+n)) : Fields d b k → Prop
  | .result _ => True
  | .field _ a rest => R (a.subst s) (I (a.subst s)) ∧
      ∀ x, I (a.subst s) x → Covers I R (k := k+1) (Slot.cons x s) rest
  | .child _ _ rest => ∀ x, Covers I R (k := k+1) (Slot.cons x s) rest

abbrev Interp (d : Nat) := {n : Nat} → Term (d+n) → Pred (d+n)
abbrev Rel (d : Nat) := {n : Nat} → Term (d+n) → Pred (d+n) → Prop
structure Stable (ds : Library d) (I : Interp d) : Prop where
  conv : ∀ {n} {A B : Term (d+n)}, Conv (program ds) A B → I A = I B
  move : ∀ {n m} {A x : Term (d+n)} {r : Ren (d+n) (d+m)}, LocalRen r → I A x → I (A.rename r) (x.rename r)

end Linea.Core.Mixed.Marked
