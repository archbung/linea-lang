import Linea.Core.Mixed.ObserveTypedObserver

namespace Linea.Core.Mixed
open Dispatch Observation
variable {d n : Nat} {ds : Library d} {Γ : Context (d+n)} {B : Receiver d}
  {p : Method d B.index.isSome (depth B.arity B.index.isSome) × Nat}
  {A : Term (d+n)} {xs ys : Args (d+n)}

/-- The roll supplies the alternative itself. Its type is recovered
before transport along the receiver's parameter and index equalities. -/
theorem Ready.rollTyped (w : Ready ds Γ) (hb : Block.codata B ∈ ds)
    (hp : p ∈ B.methods.zipIdx)
    (hx : xs.map Prod.fst = observerGrades B) (hy : ys.map Prod.fst = rollGrades B)
    (h : Typed ds Γ (.app p.1.grade (applyArgs p.1.key.term xs) (applyArgs B.roll.term ys)) A) :
    Typed ds Γ (arg ys ((observerGrades B).length+p.2)) A := by
  obtain ⟨ps,ms,len,rfl,grades⟩ := splitGrades hy
  have mem : (B.roll,rollType (catalog ds) B) ∈ entries ds := List.mem_flatMap.mpr
    ⟨_,hb,List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)⟩
  rw [rollEq] at mem
  rw [Dispatch.append] at h
  obtain ⟨_,_,_,typed,_⟩ := h.app_inv
  have prod : Has ds Γ (applyArgs (many .zero B.roll.term ps) ms) := ⟨_,typed⟩
  have start := Parameters.principal w _ (env_fixed ps) mem
    (by rw [Core.Parameters.back _ ps len]; exact prod.head)
  rw [Core.Parameters.back _ ps len] at start
  obtain ⟨pr,alts⟩ := methodSpine w .one (answer (catalog ds) B) (domain B) start grades prod
  have l : (observerGrades B).length = (uniform .zero ps).length := by
    simp [observerGrades,uniform,len]
  rw [l,arg_after]
  exact reconcile w hb (List.fst_mem_of_mem_zipIdx hp) hx h (env_fixed ps) pr
    (alts (Observation.selected hp))

end Linea.Core.Mixed
