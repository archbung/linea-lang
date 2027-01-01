import Linea.Core.Mixed.LibraryFacts

/-! Installation packages the one library and its admission witness.
Checking, substitution and reduction all use this same declaration order. -/
namespace Linea.Core
variable {d n : Nat} {l : Locals d n} {x y A : Term (d+n)} {u : Budget n}

structure Program (d : Nat) where
  library : Library d
  admitted : library.admit = true

def Library.install (ds : Library d) : Option (Program d) :=
  if h : ds.admit = true then some ⟨ds,h⟩ else none

def Program.signature (p : Program d) := p.library.signature

theorem Program.formed (p : Program d) (C : Conversion d) (i : Fin d) :
    ∃ j, HasType d C (n := 0) p.signature.types (p.signature.types i) (.univ j) :=
  Library.formed (Library.loaded p.admitted) C i

theorem Program.preserve (p : Program d) (h : Mixed.Checked p.library l x A u)
    (e : Mixed.Steps p.library.program x y) : Mixed.Checked p.library l y A u :=
  Mixed.Checked.preserve (Library.loaded p.admitted) h e

namespace Program
variable {d n m : Nat}

def step (p : Program d) (t : Term (d+n)) := Mixed.step p.library.program t

theorem step_subst (p : Program d) {s : Subst (d+n) (d+m)} {t u : Term (d+n)}
    (hs : Subst.Preserves (Nat.le_refl d) s) (h : p.step t = some u) :
    p.step (t.subst s) = some (u.subst s) := Mixed.step_subst hs h

end Program

namespace Mixed
/-- Two reductions after the same typed substitution join with the
transported budget, even when several images mention the same slot. -/
theorem Checked.join {ds : Library d} {m} {r : Locals d m} {s : Subst (d+n) (d+m)}
    {M : Matrix n m} {a b : Term (d+m)} (ok : load ds = true) (h : Checked ds l x A u)
    (v : Checker.Valid ds r) (p : Fixed s)
    (k : Images ds (l.context ds.signature) (r.context ds.signature) s)
    (pay : Usage.Rows ds.signature s M u) (left : Steps (program ds) (x.subst s) a)
    (right : Steps (program ds) (x.subst s) b) :
    ∃ t, Steps (program ds) a t ∧ Steps (program ds) b t ∧ Checked ds r t (A.subst s) (M.act u) := by
  obtain ⟨t,g,f⟩ := confluence (disjoint ok) left right
  exact ⟨t,g,f,Checked.preserve ok (Checked.subst h v p k pay) (left.trans g)⟩

end Mixed
end Linea.Core
