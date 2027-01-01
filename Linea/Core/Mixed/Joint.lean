import Linea.Core.Mixed.Real
import Linea.Core.Mixed.RuntimeExecution
import Linea.Core.Mixed.ErasedJoin
import Linea.Core.Mixed.ErasedPathsCounted

/-! One declaration library gives all guarantees at one scoped judgment.
Source steps in annotations can disappear under erasure. -/
namespace Linea.Core.Mixed
open Mixed.Checker Mixed.Runtime Semantics
open Linea.Core.Runtime (erase demand)
variable {d n : Nat} {ds : Library d} {l : Locals d n}
  {t a v : Term (d+n)} {u : Budget n}

/-- The erasure of an evaluated value is reachable. Even paths which
take other steps retain the supplied allowance. -/
theorem Runtime.result (h : Judgment ds l t a u) (r : Evaluation ds l t a u) :
    Moves ds (erase t) (erase r.value) ∧
    ∀ x, Moves ds (erase t) x → Usage.Demand (signature ds) x u :=
  ⟨simulate h.admitted h.checks.usage r.path,
    fun _ p => residual (loaded h.admitted) ((demand _).mpr h.checks.usage) p⟩

/-- The graph fixes the declarations and quantifies over realizing
locals. No realization or closing store is needed to retain payment.
The two selective weak strategies account for reads plus residual work. -/
structure Joint (ds : Library d) (l : Locals d n) (t a : Term (d+n)) (u : Budget n) : Prop where
  original : Judgment ds l t a u
  accepted : verdict (some (check ds l t a u)) = .accepted
  certificate : ∃ r p, Certificate.verify ds l t a u r p = true
  sem : ∀ {e}, Real.Local ds l e → Domain.H (Operations.den t e) (Operations.den a e)
  residual : ∀ {v}, Steps (program ds) t v → Judgment ds l v a u ∧
    ∀ {e}, Real.Local ds l e → Domain.H (Operations.den v e) (Operations.den a e)
  terminates : Marked.StronglyNormalizing (program ds) t
  evaluates : runTotal ds l t a u = some (evaluateTotal original)
  unique : ∀ {v}, Steps (program ds) t v → Marked.Normal (program ds) v →
    v = (evaluateTotal original).value
  residualUsage : ∀ {v}, Moves ds (erase t) v → Usage.Demand (signature ds) v u
  simulate : ∀ {k v}, Counted (Step (program ds)) k t v →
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
  sem r := Real.sound h.admitted h.checks.typed r
  residual p :=
    let preserved := Checked.preserve (loaded h.admitted) h.checks p
    ⟨⟨h.admitted, preserved⟩,fun r => Real.sound h.admitted preserved.typed r⟩
  terminates := typedSN h.admitted h.checks.valid h.checks.typed
  evaluates := runTotal_eq_some h
  unique p nf := (evaluateTotal h).uniqueValue p nf
  residualUsage p := Runtime.residual (loaded h.admitted) ((demand _).mpr h.checks.usage) p
  simulate p := simulateCounted h.admitted h.checks.usage p
  join p q := Runtime.confluence h.admitted p q
  observe c safe := observeTotal_sound h c safe

/-- Recheck and evaluate any finite source reduct at the original type
and allowance. -/
theorem preserve (h : Joint ds l t a u) (p : Steps (program ds) t v) : Joint ds l v a u :=
  checked (h.residual p).1

/-- Transfer the entire result through one typed substitution, charging
only live images and accumulating their allowances via the matrix. -/
theorem subst {m} {r : Locals d m} {s : Subst (d+n) (d+m)} {M : Matrix n m}
    (h : Joint ds l t a u) (valid : Valid ds r) (fixed : Fixed s)
    (typed : Images ds (l.context (signature ds)) (r.context (signature ds)) s)
    (paid : Usage.Rows (signature ds) s M u) : Joint ds r (t.subst s) (a.subst s) (M.act u) :=
  checked ⟨h.original.admitted,Checked.subst h.original.checks valid fixed typed paid⟩

end Joint

end Linea.Core.Mixed
