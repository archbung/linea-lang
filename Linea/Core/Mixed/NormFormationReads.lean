import Linea.Core.Mixed.NormFormationParams
import Linea.Core.Mixed.NormData
import Linea.Core.Mixed.NormDispatch

/-! Interpret data at the given parameters and index. During elimination
a child may use a convertible index representative. -/
namespace Linea.Core.Mixed.Marked.Application
open Dispatch Indexed

variable {d n : Nat} {ds : Library d} (M : Atoms ds)

theorem compatible : Interpretation ds (interpret (n := n) M) where
  conv := by
    intro A B e
    funext t
    exact propext ⟨fun h => Comp.conv h e, fun h => Comp.conv h e.symm⟩
  app := fun h a => Comp.apply h a

end Linea.Core.Mixed.Marked.Application

namespace Linea.Core.Mixed.Marked
variable {d n : Nat} {ds : Library d}
open Indexed Dispatch

def Reads (M : Atoms ds) (D : Family d) :=
  ∀ {n} (s : Subst (d+D.arity) (d+n)), Fixed s → ParamComp M D.params s →
    ∀ i x, Comp M x (indexed (HeadAt D s) i) ↔ Data ds D (Application.interpret M) (HeadAt D s) i x

def GoodRep (M : Atoms ds) (D : Family d) (s : Subst (d+D.arity) (d+n))
    (i : Index d D.index.isSome n) :=
  IndexSN ds i ∧ ∃ j, GoodIndex M D s j ∧
    ∀ P : Term (d+n), Conv (program ds) (indexed P i) (indexed P j)

def Exposes (M : Atoms ds) (D : Family d) :=
  ∀ {n} (s : Subst (d+D.arity) (d+n)), Fixed s → ParamComp M D.params s →
    ∀ i x, Comp M x (indexed (HeadAt D s) i) ↔
      Members ds D (Application.interpret M) (HeadAt D s) (GoodRep M D s) i x

def DataIndices (M : Atoms ds) (D : Family d) :=
  ∀ {n} (s : Subst (d+D.arity) (d+n)), Fixed s → ParamComp M D.params s →
    ∀ (c : D.Ctor), c ∈ D.ctors → ∀ {xs : Args (d+n)} {F Y : Term (d+n)},
      Plain ds (Application.interpret M) F Y s c.fields xs →
      ∀ i x, Child i x s c.fields xs → GoodIndex M D s i

end Linea.Core.Mixed.Marked
