import Linea.Core.Mixed.NormDataBase
import Linea.Core.Mixed.MarkedLaws

/-! Only fixed domains request a smaller graph. A successor records
a valid index for the next observation. Ordinary arguments are shared
by the two interpretations, including under future local renamings. -/
namespace Linea.Core.Mixed.Marked
open Dispatch (parameters)
variable {d n k : Nat} {ds : Library d} {b c : Bool}

def IndexConv (ds : Library d) : Option (Term (d+n)) → Option (Term (d+n)) → Prop
  | none, none => True
  | some i, some j => Conv (program ds) i j
  | _, _ => False

def DomainCover (M : Ordinary (program ds)) (R : Rel d) (A : Term (d+n)) : Prop :=
  ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r →
    R (A.rename r) (fun x => M.Comp x (A.rename r))

def ReplyCover (M : Ordinary (program ds)) (R : Rel d) {n k} (I : Indices d n)
    (p : Reply d b k) (s : Subst (d+k) (d+n)) : Prop :=
  match p with
  | .direct i => I id (indexAt i s)
  | .bind _ a more => DomainCover M R (a.subst s) ∧
      ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → ∀ y, M.Comp y ((a.subst s).rename r) →
        ReplyCover M R (Indices.move I r) more (extendAt s r y)

def RowCover (M : Ordinary (program ds)) (R : Rel d) {n k} (I : Indices d n)
    (row : ResponseRow d c b k) (s : Subst (d+k) (d+n)) : Prop :=
  match row with
  | .result _ => True
  | .field _ a rest => DomainCover M R (a.subst s) ∧
      ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → ∀ x, M.Comp x ((a.subst s).rename r) →
        RowCover M R (Indices.move I r) rest (extendAt s r x)
  | .child _ p rest => ReplyCover M R I p s ∧
      ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → ∀ x,
        RowCover M R (Indices.move I r) rest (extendAt s r x)

def ResultCover (M : Ordinary (program ds)) (R : Rel d) {n k} (I : Indices d n)
    (S : Term (d+n)) (s : Subst (d+k) (d+n)) (res : Result d b k) : Prop :=
  match res with
  | .fixed a => DomainCover M R (a.subst s)
  | .direct i => I id (indexAt i s)
  | .layer L => ∀ D, resolve (catalog ds) L.target = some D →
      ∀ a ∈ D.ctors, ∀ row, mark b L.carrier D a = some row →
        RowCover M R I row (parameters D.arity (L.actuals s S))
  | .request _ a rest => DomainCover M R (a.subst s) ∧
      ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → ∀ y, M.Comp y ((a.subst s).rename r) →
        ResultCover M R (Indices.move I r) (S.rename r) (extendAt s r y) rest

end Linea.Core.Mixed.Marked
