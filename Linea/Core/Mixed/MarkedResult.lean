import Linea.Core.Mixed.MarkLayerBase
import Linea.Core.Mixed.MarkedRequest
import Linea.Core.Mixed.MarkedFamily

/-! Interpret a method at either specialization. Requests quantify over
all future local renamings, with their ordinary domains. Only a direct
successor or the marked fields inside a resolved layer consult X. -/
namespace Linea.Core.Mixed.Marked
variable {d k n : Nat} {b : Bool} {ds : Library d}

def resultAt (M : Ordinary (program ds)) (v : Option Nat) {n k : Nat}
    (X : FamilyAt d n) (R : Term (d+n)) (s : Subst (d+k) (d+n))
    (res : Result d b k) : Pred (d+n) :=
  match res with
  | .fixed a => fun x => M.Comp x (a.subst s)
  | .direct i => X id (indexAt i s)
  | .layer L =>
    match resolve (catalog ds) (match v with | none => L.target | some u => L.source u) with
    | none => fun _ => False
    | some D => layer M X b L D s R
  | .request q a rest => FunctionAt (program ds) q
    (fun r y => M.Comp y ((a.subst s).rename r))
    (fun r y => resultAt M v (FamilyAt.move X r) (R.rename r) (extendAt s r y) rest)

/-- Ordinary formation at each computable request prefix. The
specialization must resolve to a declared family. The layer assumptions
are ordinary data laws and formation along ordinary field prefixes. -/
def ResultForm (M : Ordinary (program ds)) (v : Option Nat) {n k : Nat}
    (I : Indices d n) (R : Term (d+n)) (s : Subst (d+k) (d+n))
    (res : Result d b k) : Prop :=
  match res with
  | .fixed a => M.Form (a.subst s)
  | .direct i => M.Form (i.applyTo R s) ∧ I id (indexAt i s)
  | .layer L => ∃ D,
    resolve (catalog ds) (match v with | none => L.target | some u => L.source u) = some D ∧
    LayerForm M I b L D s R
  | .request q a rest =>
    M.Form (resultType (catalog ds) v R s (.request q a rest)) ∧ M.Form (a.subst s) ∧
    ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → ∀ y, M.Comp y ((a.subst s).rename r) →
      ResultForm M v (Indices.move I r) (R.rename r) (extendAt s r y) rest

end Linea.Core.Mixed.Marked
