import Linea.Core.Decision
import Linea.Core.Evaluate
import Linea.Core.Semantics.Soundness

/-! Total source evaluation. Check the source before reducing it, even if
a β step could discard a bad argument. Bounded evaluation uses the same
step selector and eventually returns the same answer. -/
namespace Linea.Core
variable {d n : Nat} {ds : Library d}

open Semantics

namespace Checker
variable {l : Locals d n} {t a : Term (d+n)} {u : Budget n}

/-- Normalize an accepted term. Preservation keeps the original type
and budget, even if the normal form needs fewer resources. -/
def evaluateTotal (ok : Judgment ds l t a u) : Evaluation ds l t a u :=
  let r := normalize ds t (Library.typedSN ok.1 ok.2.1 ok.2.2.1)
  ⟨r.val, r.property.1, r.property.2, ok.1,
    ok.2.preserve (Library.loaded ok.1) r.property.1⟩

/-- Check and evaluate an arbitrary scoped request. Here `none` means
rejection. Only the bounded `evaluate` can exhaust its fuel. -/
def runTotal (ds : Library d) (l : Locals d n) (t a : Term (d+n)) (u : Budget n) :
    Option (Evaluation ds l t a u) :=
  match check ds l t a u with
  | .isFalse _ => none
  | .isTrue ok => some (evaluateTotal ok)

theorem runTotal_eq_some (ok : Judgment ds l t a u) :
    runTotal ds l t a u = some (evaluateTotal ok) := by
  unfold runTotal
  split
  · exact absurd ok ‹¬ Judgment ds l t a u›
  · rfl

theorem runTotal_none_iff :
    runTotal ds l t a u = none ↔ ¬ Judgment ds l t a u := by
  unfold runTotal
  split <;> simp_all

theorem runTotal_some_iff :
    (∃ r, runTotal ds l t a u = some r) ↔ Judgment ds l t a u := by
  refine ⟨?_, fun ok => ⟨_, runTotal_eq_some ok⟩⟩
  unfold runTotal
  split <;> simp_all

/-- All reduction paths reaching a normal form agree with the evaluator. -/
theorem Evaluation.uniqueValue (r : Evaluation ds l t a u) {y : Term (d+n)}
    (path : Steps ds t y) (nf : Normal ds y) : y = r.value :=
  Checker.unique (Library.loaded r.checked.1) nf r.normal (path.conv.symm.trans r.path.conv)

theorem Evaluation.unique (r s : Evaluation ds l t a u) : r = s := by
  have eq := s.uniqueValue r.path r.normal
  cases r
  cases s
  cases eq
  rfl

private theorem search_eventually (sn : StronglyNormalizing ds t) :
    ∃ bound, ∀ fuel ≥ bound, ∃ r, search ds t fuel = some r := by
  induction sn with
  | intro t _ ih =>
    cases e : pick ds t with
    | done nf =>
      refine ⟨1, ?_⟩
      rintro (_|fuel) h
      · contradiction
      · rw [search, e]
        exact ⟨_, rfl⟩
    | next y step =>
      obtain ⟨bound, enough⟩ := ih y step
      refine ⟨bound+1, ?_⟩
      rintro (_|fuel) h
      · contradiction
      · obtain ⟨r,hr⟩ := enough fuel (Nat.le_of_succ_le_succ h)
        simp only [search, e, hr, Option.map_some]
        exact ⟨_, rfl⟩

/-- The bound depends on the program and includes the final normality
probe. Zero fuel returns `none` even on a normal input. -/
theorem evaluate_eventually (ok : Judgment ds l t a u) :
    ∃ bound, ∀ fuel ≥ bound, evaluate fuel ok = some (evaluateTotal ok) := by
  obtain ⟨bound, enough⟩ := search_eventually (Library.typedSN ok.1 ok.2.1 ok.2.2.1)
  refine ⟨bound, fun fuel h => ?_⟩
  obtain ⟨r,hr⟩ := enough fuel h
  rw [evaluate, hr, Option.map_some]
  exact congrArg some (Evaluation.unique _ _)

/-- Evaluation preserves denotation for every assignment of local
values. This equation needs no realization of the open telescope. -/
theorem Evaluation.denotation (r : Evaluation ds l t a u) (locals : Domain.Val n) :
    let e := Slot.split locals (Operations.globals ds (GraphStable.codes ds))
    Operations.den t e = Operations.den r.value e :=
  GraphReal.raw r.checked.1 r.path.conv locals

end Checker

variable {F : Family d} {x : Term d} {xs : Dispatch.Args d}

/-- Every closed term statically typed at an admitted family reduces to
a unique normal form. It is a fully applied constructor with the same
denotation. Admission supplies both the model and normalization, without
requiring a usage derivation or a precomputed index. -/
theorem Library.closedData (ok : ds.admit = true) (mem : F ∈ ds)
    (typed : Typed ds (n := 0) ds.types x
      (Dispatch.applyArgs (Dispatch.head (n := 0) F.key.level) xs)) :
    ∃ y, Steps ds (n := 0) x y ∧ Normal ds (n := 0) y ∧ Value F (n := 0) y ∧
      Operations.den x (GraphReal.vals ds) = Operations.den y (GraphReal.vals ds) ∧
      ∀ z, Steps ds (n := 0) x z → Normal ds (n := 0) z → z = y := by
  obtain ⟨y,path,nf,val,eq⟩ :=
    GraphReal.canonicalData ok mem typed (Library.typedSN ok (l := .empty) trivial typed)
  exact ⟨y,path,nf,val,eq,fun _ p n =>
    Checker.unique (Library.loaded ok) n nf (p.conv.symm.trans path.conv)⟩

/-- The constructor guarantee applies to the actual answer from either
evaluator. The path preserves meaning and the checked result supplies
the static typing needed for canonicity. -/
theorem Checker.Evaluation.canonicalData {u : Budget 0}
    (r : Checker.Evaluation ds .empty x
      (Dispatch.applyArgs (Dispatch.head (n := 0) F.key.level) xs) u) (mem : F ∈ ds) :
    Value F (n := 0) r.value ∧
    Operations.den x (GraphReal.vals ds) = Operations.den r.value (GraphReal.vals ds) := by
  obtain ⟨y,path,_,val,_⟩ := Library.closedData r.checked.1 mem r.checked.2.2.1
  refine ⟨?_, Operations.conversion (Library.loaded r.checked.1) GraphReal.pinned r.path.conv⟩
  rw [r.normal.stop path]
  exact val

end Linea.Core
