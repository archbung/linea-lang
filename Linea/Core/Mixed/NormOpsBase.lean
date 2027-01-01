import Linea.Core.Mixed.NormFormationParams
import Linea.Core.Mixed.ObserveTypedTransition

/-! The full applications that suffice for computability of each generated slot. -/
namespace Linea.Core.Mixed.Marked
open Dispatch
structure ReceiverBodies {d : Nat} {ds : Library d} (M : Atoms ds) (B : Receiver d) : Prop where
  observe : ∀ {n} (s : Subst (d+B.arity) (d+n)), Fixed s → ParamComp M B.params s →
    ∀ i : Index d B.index.isSome n, GoodAt M s B.index i →
    ∀ m ∈ B.methods, ∀ x, Comp M x (applyArgs (B.head.subst s) (suffix i)) →
    Comp M (.app m.grade (applyArgs m.key.term (uniform .zero (B.params.values s) ++ suffix i)) x)
      (resultType (catalog ds) none (B.head.subst s) (Observation.extend s i) m.result)
  roll : ∀ {n} (s : Subst (d+B.arity) (d+n)), Fixed s → ParamComp M B.params s →
    ∀ i : Index d B.index.isSome n, GoodAt M s B.index i →
    ∀ fs : Args (d+n), fs.map Prod.fst = List.replicate B.methods.length .one →
    (∀ m j, B.methods[j]? = some m → Comp M (arg fs j)
      (resultType (catalog ds) none (B.head.subst s) (Observation.extend s i) m.result)) →
    Comp M (applyArgs B.roll.term (uniform .zero (B.params.values s) ++ suffix i ++ fs))
      (applyArgs (B.head.subst s) (suffix i))
  intro : ∀ {n} (s : Subst (d+B.arity) (d+n)), Fixed s → ParamComp M B.params s →
    ∀ I ∈ B.intros, ∀ S, Comp M S (seedTy B.index.isSome ((B.index.getD (.univ 0)).subst s) I.level) →
    ∀ fs : Args (d+n), fs.map Prod.fst = List.replicate B.methods.length .many →
    (∀ m j, B.methods[j]? = some m → Comp M (arg fs j)
      ((Observation.transition (k := B.arity) (catalog ds) I.level B.index m).subst (Slot.cons S s))) →
    ∀ i : Index d B.index.isSome n, GoodAt M s B.index i → ∀ x, Comp M x (applyArgs S (suffix i)) →
    Comp M (.app .one (applyArgs I.key.term (uniform .zero (B.params.values s) ++ [(.zero,S)] ++ fs ++ suffix i)) x)
      (applyArgs (B.head.subst s) (suffix i))

def ReceiverGraph {d : Nat} {ds : Library d} (M : Atoms ds) (B : Receiver d) :=
  ∀ {n} (s : Subst (d+B.arity) (d+n)), Fixed s → ParamComp M B.params s →
    ∀ i : Index d B.index.isSome n, GoodAt M s B.index i →
    ∃ P, G M (· < B.level) (applyArgs (B.head.subst s) (suffix i)) P

end Linea.Core.Mixed.Marked
