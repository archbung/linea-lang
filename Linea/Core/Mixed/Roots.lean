import Linea.Core.Mixed.Reach

/-! Recover a generated redex from executable lookup and establish
rigidity of family and receiver heads. -/
namespace Linea.Core.Mixed
open Dispatch (Args arg applyArgs contract elimGrades ctorGrades)
variable {d n : Nat} {ds : Library d}

theorem rigid (ok : load ds = true) {k : Key d} {r : Role}
    (mem : (k,r) ∈ roles ds) (inactive : r.active = false) :
    lookup (program ds) k.level = none := by
  apply List.find?_eq_none.mpr
  intro c hc eq
  obtain ⟨l,a,ha,e,active⟩ := code_active (generated ok) hc
  have key := e.trans (Fin.ext (Nat.eq_of_beq_eq_true eq))
  rw [unique_role (ordered ok) ha mem key, inactive] at active
  contradiction

theorem family_rigid (ok : load ds = true) {a : Instance d} (ha : Block.data a ∈ ds) :
    lookup (program ds) a.family.key.level = none :=
  rigid ok (r := .family a.id) (List.mem_flatMap.mpr ⟨_,ha,List.mem_cons_self⟩) rfl

theorem receiver_rigid (ok : load ds = true) {B : Receiver d} (hb : Block.codata B ∈ ds) :
    lookup (program ds) B.key.level = none :=
  rigid ok (r := .receiver B.id) (List.mem_flatMap.mpr ⟨_,hb,List.mem_cons_self⟩) rfl

end Linea.Core.Mixed
