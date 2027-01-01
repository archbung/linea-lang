import Linea.Core.Mixed.GraphOperations
import Linea.Core.Semantics.Stability

/-! Method observations see the parameter valuation and, when present,
the current index. A family with no index has one distinguished fiber. -/
namespace Linea.Core.Mixed.Real
open Semantics Domain Operations
variable {d k : Nat}

def carrier (b : Bool) (X : D → D) : D :=
  if b then lam X else X (atom .refl)

def atArg (b : Bool) (S i : D) : D :=
  if b then app S i else S

def ext : (a : Option (Term (d+k))) → Val (d+k) → D → Val (d+depth k a.isSome)
  | none, e, _ => e
  | some _, e, i => push e i

def valid : Option (Term (d+k)) → Val (d+k) → D → Prop
  | none, _, i => i = atom .refl
  | some A, e, i => H i (den A e)

theorem carrier_cont (b : Bool) {X : D → D → D} (hc : GraphCode.FamilyCont X) :
    Cont fun t => carrier b (X t) := by
  cases b
  · exact hc (.cst _)
  · exact .abs fun _ => hc (.cst _)

theorem at_carrier {X : D → D} {a : Option (Term (d+k))} {e : Val (d+k)} {i : D}
    (hc : Cont X) (hi : valid a e i) :
    atArg a.isSome (carrier a.isSome X) i = X i := by
  cases a with
  | none => exact congrArg X (Eq.symm hi)
  | some => exact beta hc i

theorem ext_vary (a : Option (Term (d+k))) {e : D → Val (d+k)} {i : D → D}
    (he : Vary e) (hi : Cont i) : Vary fun t => ext a (e t) (i t) := by
  cases a
  · exact he
  · exact he.more hi

theorem earlier_scope {j : Fin d} {a : Term (d+k)}
    (h : Literal.inScope (earlier j) a = true) :
    Within (allowed (fun i => i.val < j.val)) a := by
  have eq : (fun i => earlier (k := k) j i = true) =
      allowed (n := k) (fun i => i.val < j.val) := by
    funext i
    cases i using Slot.cases (d := d) (n := k) with
    | l i => simp only [earlier,allowed,Slot.split_loc,eq_self]
    | g i => simp only [earlier,allowed,Slot.split_decl,decide_eq_true_eq]
  rw [← eq]
  exact Within.scope h

end Linea.Core.Mixed.Real
