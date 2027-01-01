import Linea.Core.Mixed.SpecPlan
import Linea.Core.Mixed.SpecReduction

/-! Read through either binding of a shared operation. The selected
arm includes the actual mapper body. Erased dispatch uses that same
body on masked arguments. -/
namespace Linea.Core.Mixed.Spec.Layout.Certified
open Scheme (Val assign)
open Core.Runtime (erase)
variable {p n : Nat} {b : Layout p} {ρ : Val p}
  {x y : Binding p b.size}

theorem alias (h : b.Certified ρ) (hx : x ∈ b.bindings) (hy : y ∈ b.bindings)
    (same : x.key ρ = y.key ρ) :
    let f := assign b.labels ρ
    let ds := table f b.ds
    types ds y.slot.rev = (types b.ds x.slot.rev).levels f ∧
    choice ds y.slot = choice b.ds x.slot ∧
    lookup (program ds) y.slot = (lookup (program b.ds) x.slot).map (code f) ∧
    ∀ r, select (code f r) y.slot = (select r x.slot).map (arm f) := by
  have eq := (h.bindings.alias_iff x hx y hy).mpr same
  obtain ⟨_,compiled,_⟩ := h.compiled
  dsimp only
  rw [← eq, h.types_eq, choice_map, program_map h.stable compiled, lookup_map]
  exact ⟨rfl,rfl,rfl,fun r => select_map _ r _⟩

/-- Both successful source dispatch and its erased image follow from
the selected layout. The caller need not recheck its specialization. -/
theorem roots (h : b.Certified ρ) {t a : Term (b.size+n)}
    (hit : step (program b.ds) t = some a) :
    let f := assign b.labels ρ
    step (program (table f b.ds)) (t.levels f) = some (a.levels f) ∧
    Runtime.root (table f b.ds) (erase t) = some (erase a) := by
  obtain ⟨_,compiled,_⟩ := h.compiled
  exact ⟨root_map h.stable compiled hit, erased_root h.stable compiled h.valid.1 hit⟩

end Linea.Core.Mixed.Spec.Layout.Certified
