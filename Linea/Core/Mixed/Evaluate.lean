import Linea.Core.Mixed.Checker
import Linea.Core.Mixed.Resources

/-! Bounded evaluation starts from a full judgment. Every successful
search preserves the caller's type and budget, even for erased steps. -/
namespace Linea.Core.Mixed.Checker

variable {d n : Nat} {ds : Library d} {l : Locals d n} {t a : Term (d+n)} {u : Budget n}

structure Evaluation (ds : Library d) (l : Locals d n) (t a : Term (d+n)) (u : Budget n) where
  value : Term (d+n)
  path : Steps (program ds) t value
  normal : Marked.Normal (program ds) value
  checked : Judgment ds l value a u

def Evaluation.ofResult (ok : Judgment ds l t a u) (r : Result ds t) : Evaluation ds l t a u :=
  ⟨r.val, r.property.1, r.property.2, ok.admitted,
    Checked.preserve (loaded ok.admitted) ok.checks r.property.1⟩

/-- A missing answer means the normalizer ran out of probes. -/
def evaluate (fuel : Nat) (ok : Judgment ds l t a u) : Option (Evaluation ds l t a u) :=
  (search ds t fuel).map (Evaluation.ofResult ok)

/-- Any normal form reached by any compatible path is the same answer. -/
theorem Evaluation.uniqueValue (r : Evaluation ds l t a u) {y : Term (d+n)}
    (path : Steps (program ds) t y) (nf : Marked.Normal (program ds) y) : y = r.value :=
  Checker.unique (loaded r.checked.admitted) nf r.normal (path.conv.symm.trans r.path.conv)

theorem Evaluation.unique (r s : Evaluation ds l t a u) : r = s := by
  have eq := s.uniqueValue r.path r.normal
  cases r
  cases s
  cases eq
  rfl

end Linea.Core.Mixed.Checker
