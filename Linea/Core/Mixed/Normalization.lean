import Linea.Core.Mixed.NormDeclarations

/-! Strong normalization for mixed tables. The declaration order proof
supplies every slot to the fundamental theorem for open terms. -/
namespace Linea.Core.Mixed
variable {d n : Nat} {ds : Library d}

/-- Every compatible reduction path terminates for a statically typed
term and its given type in a valid telescope. This includes reductions
under binders and in erased arguments, independently of payment. -/
theorem normalizeBoth (ok : admit ds = true) {l : Locals d n} {t a : Term (d+n)}
    (v : l.Valid (signature ds) (Conv (program ds)))
    (h : Typed ds (l.context (signature ds)) t a) :
    Marked.StronglyNormalizing (program ds) t ∧ Marked.StronglyNormalizing (program ds) a :=
  Marked.normalizeBoth (Marked.allSlots ok) v h

end Linea.Core.Mixed
