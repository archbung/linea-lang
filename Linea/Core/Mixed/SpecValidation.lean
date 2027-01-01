import Linea.Core.Mixed.SpecSig
import Linea.Core.Mixed.SpecSigLayout
import Linea.Core.Mixed.SpecAdmit
import Linea.Core.Mixed.SpecDeps
import Linea.Core.Mixed.SpecDistinct
import Linea.Core.Mixed.SpecLookup

/-! Validate one resolved layout before choosing concrete levels.
Label zero stands for the constant zero used by generated terms.
Numeric labels are names, so literal sorting happens symbolically. -/
namespace Linea.Core.Mixed.Spec
open Scheme (Labels Val assign Apart Equalities Valid)
variable {d p : Nat}

def validate (L : Labels p) (xs : Apart p) (es : Equalities p) (ds : Library d) : Bool :=
  (L 0).equal .zero && allocated ds && distinct L xs ds &&
  ((catalog ds).map Instance.family).all (Scheme.modes L xs) &&
  ds.all (fun b => match b with
    | .data _ => true
    | .codata B => receiverOK (catalog ds) B) &&
  sortedSmall L es ds && (compile (catalog ds) ds).isSome

theorem validate_sound {L : Labels p} {xs : Apart p} {es : Equalities p}
    {ρ : Val p} {ds : Library d} (facts : es.Hold ρ) (apartOK : Valid xs ρ)
    (ok : validate L xs es ds = true) :
    admit (table (assign L ρ) ds) = true ∧ Stable (assign L ρ) (catalog ds) ∧
    types (table (assign L ρ) ds) = (fun i => (types ds i).levels (assign L ρ)) ∧
    (compile (catalog ds) ds).isSome = true := by
  simp only [validate, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨zero,alloc⟩,diff⟩,modes⟩,checked⟩,sizes⟩,comp⟩ := ok
  obtain ⟨ids,seeds⟩ := distinct_sound apartOK diff
  have md : ∀ D ∈ (catalog ds).map Instance.family,
      (Specialize.family (assign L ρ) D).modesOK = true :=
    fun D m => Scheme.modes_sound apartOK (List.all_eq_true.mp modes D m)
  have stable := lookup_stable ((Level.equal_iff _ _).mp zero ρ) ids md
  have typesEq := types_map stable checked
  obtain ⟨sorted,small,admissible⟩ := sortedSmall_sound facts stable md typesEq sizes
  refine ⟨?_,stable,typesEq,comp⟩
  rw [admit, load, allocated_map, alloc, admissible, decide_eq_true sorted]
  simp only [Bool.true_and, Bool.and_true, List.all_eq_true]
  intro b hb
  obtain ⟨b,mem,rfl⟩ := List.mem_map.mp hb
  cases b with
  | data => rfl
  | codata B =>
    have recv : receiverOK (catalog ds) B = true := List.all_eq_true.mp checked _ mem
    simp only [block, formed, Bool.and_eq_true]
    refine ⟨⟨decide_eq_true ids,?_⟩,small B mem⟩
    rw [catalog_table]
    exact receiverOK_map stable (seeds B mem) md recv

end Linea.Core.Mixed.Spec
