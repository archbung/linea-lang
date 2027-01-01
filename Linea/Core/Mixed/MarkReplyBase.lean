import Linea.Core.Mixed.MarkedBase

/-! A reply telescope tests its continuation at every ordinary input.
Only its final successor uses the supplied candidate. -/
namespace Linea.Core.Mixed.Marked
variable {d k n m : Nat} {b : Bool} {ds : Program d}

def extendAt (s : Subst (d+k) (d+n)) (r : Ren (d+n) (d+m)) (y : Term (d+m)) :
    Subst (d+(k+1)) (d+m) :=
  Slot.cons y (fun i => (s i).rename r)

def replyAt (M : Ordinary ds) {n k} (X : FamilyAt d n) (p : Reply d b k)
    (s : Subst (d+k) (d+n)) : Pred (d+n) :=
  match p with
  | .direct i => X id (indexAt i s)
  | .bind q a more => FunctionAt ds q (fun r y => M.Comp y ((a.subst s).rename r))
      (fun r y => replyAt M (FamilyAt.move X r) more (extendAt s r y))

/-- Ordinary formation is needed at the input carrier. For each
computable sequence of replies the final index must be meaningful. -/
def ReplyForm (M : Ordinary ds) {n k} (I : Indices d n) (S : Term (d+n))
    (p : Reply d b k) (s : Subst (d+k) (d+n)) : Prop :=
  M.Form (replyType p s S) ∧
  match p with
  | .direct i => ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r →
      I r ((indexAt i s).map (Term.rename r))
  | .bind _ a more => M.Form (a.subst s) ∧
      ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → ∀ y, M.Comp y ((a.subst s).rename r) →
        ReplyForm M (Indices.move I r) (S.rename r) more (extendAt s r y)

end Linea.Core.Mixed.Marked
