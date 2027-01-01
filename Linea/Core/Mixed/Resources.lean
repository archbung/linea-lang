import Linea.Core.Mixed.Preservation
import Linea.Core.Mixed.Charge

/-! Static and quantitative transport use the same mixed signature.
The matrix adds the costs of images that share a local. -/
namespace Linea.Core.Mixed
variable {d n m : Nat} {ds : Library d} {l : Locals d n} {r : Locals d m}
  {x y A : Term (d+n)} {u : Budget n}

abbrev Checked (ds : Library d) (l : Locals d n) (x A : Term (d+n)) (u : Budget n) :=
  Checks (signature ds) (Conv (program ds)) l x A u

/-- Every image has its substituted type, including the images of
erased locals. Only live rows must pay. The transported allowance can
exceed the least allowance for the substituted term. -/
theorem Checked.subst {s : Subst (d+n) (d+m)} {M : Matrix n m}
    (h : Checked ds l x A u) (v : r.Valid (signature ds) (Conv (program ds)))
    (p : Fixed s) (k : Images ds (l.context (signature ds)) (r.context (signature ds)) s)
    (pay : Usage.Rows (signature ds) s M u) :
    Checked ds r (x.subst s) (A.subst s) (M.act u) :=
  ⟨v, Typed.subst h.typed p k, h.usage.subst p pay⟩

/-- Every finite compatible path preserves the original type and
the caller's allowance, including steps under unfinished choices. -/
theorem Checked.preserve (ok : load ds = true) (h : Checked ds l x A u)
    (e : Steps (program ds) x y) : Checked ds l y A u :=
  ⟨h.valid, Mixed.preserve ok h.valid h.typed e, demand_steps ok h.usage e⟩

end Linea.Core.Mixed
