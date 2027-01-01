import Linea.Core.Mixed.RealDeclarations
import Linea.Core.Mixed.RealMeaning
import Linea.Core.Mixed.RealOps
import Linea.Core.Mixed.RealOrder

/-! Admission fixes the interpretation of every mixed declaration.
The codes are computed in declaration order. The raw operations use
the same simultaneous fixed point as the conversion equations. -/
namespace Linea.Core.Mixed.Real
open Semantics GraphBase Operations
open Domain (D Val H atom node enter)
variable {d n : Nat} {ds : Library d}

/-- Every generated slot inhabits its declared type under this valuation. -/
theorem real (ok : admit ds = true) : Operations.Real (types ds) (vals ds) := by
  apply allReal (loaded ok)
  intro b hb k T row p s
  cases b with
  | data a =>
    have mem : a ∈ catalog ds := List.mem_filterMap.mpr ⟨_,hb,rfl⟩
    exact dataReal ok mem (dataCodes ok) row p s
  | codata B =>
    exact codataReal ok hb (dataCodes ok) (stable ok hb) row p s

/-- Extend the fixed declaration valuation only by inhabitants of the
successive local annotations, including erased ones. -/
inductive Local (ds : Library d) : {n : Nat} → Locals d n → Val (d+n) → Prop where
  | empty : Local ds .empty (vals ds)
  | push {n : Nat} {l : Locals d n} {e : Val (d+n)} {a : Term (d+n)} {x : D} :
      Local ds l e → H x (den a e) → Local ds (l.push a) (Domain.push e x)

theorem Local.realized (ok : admit ds = true) {l : Locals d n} {e : Val (d+n)}
    (h : Local ds l e) :
    Graph.Pinned ds (codes ds) e ∧ Operations.Real (l.context (signature ds)) e := by
  induction h with
  | empty => exact ⟨pinned,real ok⟩
  | push _ hx ih => exact ⟨ih.1.push _,ih.2.push hx⟩

theorem sound (ok : admit ds = true) {l : Locals d n} {e : Val (d+n)}
    {t a : Term (d+n)} (h : Mixed.Typed ds (l.context (signature ds)) t a)
    (localEnv : Local ds l e) : H (den t e) (den a e) :=
  (localEnv.realized ok).elim (fundamental (loaded ok) h)

theorem closed (ok : admit ds = true) {t a : Term d}
    (h : Mixed.Typed ds (n := 0) (types ds) t a) :
    H (den t (vals ds)) (den a (vals ds)) :=
  sound ok (l := .empty) h .empty

/-- No closed term can inhabit every type at a fixed level. The argument
uses equality of two distinct literal tokens as an empty code. -/
theorem noBottom (ok : admit ds = true) (i : Nat) (q : Grade) (t : Term d) :
    ¬ Mixed.Typed ds (n := 0) (types ds) t (.pi q (.univ i) (.var 0)) := by
  intro poly
  let emptyEquality := node .eq (atom (.lit false)) (atom (.lit true))
  have inUniverse : H emptyEquality (atom (.u i)) := enter (.eqty rfl)
  have inhabitant := piApply (closed ok poly) inUniverse
  have endpointsEqual := (Domain.pathH.mp (show H _ emptyEquality from inhabitant)).1
  simp [atom, Domain.node_eq] at endpointsEqual

end Linea.Core.Mixed.Real
