import Linea.Core.Mixed.OfferCodeBase
import Linea.Core.Mixed.SemanticRow

/-! Interpret a method signature before choosing the receiver family.
A delayed request extends the same valuation for the offer and its
action. The product of methods uses the exact layout of graph packs. -/
namespace Linea.Core.Mixed.Real
open Semantics Domain Operations
variable {d n k : Nat} {b : Bool}

def offer (cat : Catalog d) (source : Option Nat) {k : Nat} :
    Result d b k → Val (d+k) → D → D
  | .fixed a, e, _ => den a e
  | .direct i, e, X => atArg b X (GraphCode.index i e)
  | .layer l, e, X => layerCode cat source l e X
  | .request _ a r, e, X => node .pi (den a e)
      (lam fun x => offer cat source r (push e x) X)

theorem den_resultType {s : Subst (d+k) (d+n)} (hs : Fixed s) (e : Val (d+n))
    (X : Term (d+n)) (r : Result d b k) (cat : Catalog d) (source : Option Nat) :
    den (resultType cat source X s r) e = offer cat source r (fun j => den (s j) e) (den X e) := by
  induction r generalizing n with
  | fixed a => exact Operations.subst _ _ _
  | direct i =>
    cases i with
    | none => rfl
    | atTerm j => exact congrArg (app _) (Operations.subst j s e)
  | layer l => exact layerCode_eq hs e X l cat source
  | request q a r ih =>
    rw [resultType,den,offer,Operations.subst]
    apply congrArg (node .pi _)
    apply congrArg lam
    funext x
    have eq : (fun j => den (Subst.lift s j) (push e x)) = push (fun j => den (s j) e) x := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ i => exact Operations.rename (s i) Fin.succ (push e x)
    rw [ih (n := n+1) hs.lift,Term.weaken,Operations.rename]
    exact congrArg (fun env => offer cat source r env (den X e)) eq

theorem offer_cont (cat : Catalog d) (source : Option Nat) (r : Result d b k)
    {e : D → Val (d+k)} {X : D → D} (he : Vary e) (hX : Cont X) :
    Cont fun t => offer cat source r (e t) (X t) := by
  induction r with
  | fixed a => exact cont a he
  | direct i =>
    cases i with
    | none => exact hX
    | atTerm j => exact hX.ap (cont j he)
  | layer l => exact layerCode_cont cat source l he hX
  | request q a r ih => exact .mk _ (cont a he) (.abs fun _ => ih (he.more (.cst _)))

def vector : List D → D
  | [] => node .eq emp emp
  | A :: As => GraphCode.sigma A fun _ => vector As

def offers (cat : Catalog d) (B : Receiver d) (e : Val (d+B.arity)) (X : D → D) (i : D) :=
  vector (B.methods.map fun m => offer cat none m.result (ext B.index e i)
    (carrier B.index.isSome X))

private theorem vector_cont {α : Type} {f : D → α → D}
    (xs : List α) (h : ∀ a, Cont fun t => f t a) :
    Cont fun t => vector (xs.map (f t)) := by
  induction xs with
  | nil => exact .cst _
  | cons a _ ih => exact .mk _ (h a) (.abs fun _ => ih)

theorem offers_cont (B : Receiver d) (cat : Catalog d)
    {e : D → Val (d+B.arity)} {X : D → D → D} {i : D → D}
    (he : Vary e) (hX : GraphCode.FamilyCont X) (hi : Cont i) :
    Cont fun t => offers cat B (e t) (X t) (i t) :=
  vector_cont B.methods fun m => offer_cont cat none m.result
    (ext_vary B.index he hi) (carrier_cont _ hX)

end Linea.Core.Mixed.Real
