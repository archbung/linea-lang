import Linea.Core.RuntimeExecution
import Linea.Core.RuntimeJoin

/-! Combine the source, graph and runtime guarantees at one scoped
judgment. Source steps in annotations can disappear under erasure. -/
namespace Linea.Core

/-- Finite paths indexed by the exact number of contractions. -/
inductive Counted {α : Type} (R : α → α → Prop) : Nat → α → α → Prop where
  | nil : Counted R 0 x x
  | snoc : Counted R k x y → R y z → Counted R (k+1) x z

variable {α : Type} {R : α → α → Prop} {x y : α} {k : Nat}

theorem Counted.path (h : Counted R k x y) : Path R x y := by
  induction h with
  | nil => exact .nil
  | snoc _ r ih => exact .snoc ih r

theorem Path.counted (h : Path R x y) : ∃ j, Counted R j x y := by
  induction h with
  | nil => exact ⟨0,.nil⟩
  | snoc _ r ih =>
    obtain ⟨j,p⟩ := ih
    exact ⟨j+1,.snoc p r⟩

open Checker Linea.Core.Runtime Semantics
variable {d n : Nat} {ds : Library d} {l : Locals d n}
  {t a v : Term (d+n)} {u : Budget n}

/-- Each step either vanishes or gives one runtime contraction.
Payment at the intermediate source term funds the next step. -/
theorem Runtime.simulateCounted (ok : ds.admit = true) (pay : Usage.Demand ds.signature t u)
    (p : Counted (Step ds) k t v) :
    ∃ j ≤ k, Counted (Move ds) j (erase t) (erase v) := by
  induction p with
  | nil => exact ⟨0,Nat.le_refl _,.nil⟩
  | snoc p r ih =>
    obtain ⟨j,le,h⟩ := ih pay
    rcases forward ok r (funded (pay.steps (Library.loaded ok) p.path)) with e|step
    · exact ⟨j,Nat.le.step le,e ▸ h⟩
    · exact ⟨j+1,Nat.succ_le_succ le,.snoc h step⟩

/-- The graph fixes the declarations and quantifies over realizing
locals. No realization or closing store is needed to retain payment.
The two selective weak strategies account for reads plus residual work. -/
structure Joint (ds : Library d) (l : Locals d n) (t a : Term (d+n)) (u : Budget n) : Prop where
  original : Judgment ds l t a u
  accepted : verdict (some (check ds l t a u)) = .accepted
  certificate : ∃ r p, Certificate.verify ds l t a u r p = true
  sem : ∀ {e}, GraphReal.Loc ds l e → Domain.H (Operations.den t e) (Operations.den a e)
  residual : ∀ {v}, Steps ds t v → Judgment ds l v a u ∧
    ∀ {e}, GraphReal.Loc ds l e → Domain.H (Operations.den v e) (Operations.den a e)
  terminates : StronglyNormalizing ds t
  evaluates : runTotal ds l t a u = some (evaluateTotal original)
  unique : ∀ {v}, Steps ds t v → Normal ds v → v = (evaluateTotal original).value
  residualUsage : ∀ {v}, Moves ds (erase t) v → Usage.Demand ds.signature v u
  simulate : ∀ {k v}, Counted (Step ds) k t v →
    ∃ j ≤ k, Counted (Move ds) j (erase t) (erase v)
  join : ∀ {x y}, Moves ds (erase t) x → Moves ds (erase t) y →
    ∃ z, Moves ds x z ∧ Moves ds y z
  observe : ∀ {ρ s} (c : Closing ds l u ρ), s ≠ Strategy.eagerArms →
    Outcome original c s (observeTotal s original c).1 (observeTotal s original c).2

namespace Joint

/-- Admission, context validity, typing and demand suffice, even for
open terms. Both decisions and evaluation use the same inputs. -/
theorem checked (h : Judgment ds l t a u) : Joint ds l t a u where
  original := h
  accepted := (check_accepted ..).mpr h
  certificate := (certificate_iff ..).mpr h
  sem r := GraphReal.typing h.admitted h.checks.typed r
  residual p :=
    let preserved := h.checks.preserve (Library.loaded h.admitted) p
    ⟨⟨h.admitted, preserved⟩,fun r => GraphReal.typing h.admitted preserved.typed r⟩
  terminates := Library.typedSN h.admitted h.checks.valid h.checks.typed
  evaluates := runTotal_eq_some h
  unique p nf := (evaluateTotal h).uniqueValue p nf
  residualUsage p := Runtime.residual (Library.loaded h.admitted) ((demand _).mpr h.checks.usage) p
  simulate p := simulateCounted h.admitted h.checks.usage p
  join p q := Runtime.confluence h.admitted p q
  observe c safe := observeTotal_sound h c safe

/-- Recheck and evaluate any finite source reduct at the original type
and allowance. -/
theorem preserve (h : Joint ds l t a u) (p : Steps ds t v) : Joint ds l v a u :=
  checked (h.residual p).1

/-- Transfer the entire result through one typed substitution, charging
only live images and accumulating their allowances via the matrix. -/
theorem subst {m} {r : Locals d m} {s : Subst (d+n) (d+m)} {M : Matrix n m}
    (h : Joint ds l t a u) (valid : Valid ds r) (fixed : Fixed s)
    (typed : Images ds (l.context ds.signature) (r.context ds.signature) s)
    (paid : Usage.Rows ds.signature s M u) : Joint ds r (t.subst s) (a.subst s) (M.act u) :=
  checked ⟨h.original.1,h.original.2.subst valid fixed typed paid⟩

end Joint

end Linea.Core
