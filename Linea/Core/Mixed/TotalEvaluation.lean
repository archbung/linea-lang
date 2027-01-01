import Linea.Core.Mixed.Canonical
import Linea.Core.Mixed.Decision
import Linea.Core.Mixed.Evaluate
import Linea.Core.Mixed.RealOrder

/-! Total evaluation and its agreement with bounded evaluation.
Closed canonicity also covers statically typed terms without payment. -/
namespace Linea.Core.Mixed
open Semantics
variable {d n : Nat} {ds : Library d}

namespace Checker
variable {l : Locals d n} {t a : Term (d+n)} {u : Budget n}

def evaluateTotal (ok : Judgment ds l t a u) : Evaluation ds l t a u :=
  Evaluation.ofResult ok
    (normalize ds t (typedSN ok.admitted ok.checks.valid ok.checks.typed))

/-- Check the entire source, even arguments that a step would discard.
Here a missing answer means rejection. -/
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

private theorem search_eventually (sn : Marked.StronglyNormalizing (program ds) t) :
    ∃ bound, ∀ fuel ≥ bound, ∃ r, search ds t fuel = some r := by
  induction sn with
  | intro t _ ih =>
    cases e : Marked.reductionCase (program ds) t with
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

/-- The bound includes the final probe for normality. -/
theorem evaluate_eventually (ok : Judgment ds l t a u) :
    ∃ bound, ∀ fuel ≥ bound, evaluate fuel ok = some (evaluateTotal ok) := by
  obtain ⟨bound, enough⟩ := search_eventually (typedSN ok.admitted ok.checks.valid ok.checks.typed)
  refine ⟨bound, fun fuel h => ?_⟩
  obtain ⟨r,hr⟩ := enough fuel h
  rw [evaluate, hr, Option.map_some]
  exact congrArg some (Evaluation.unique _ _)

/-- Arbitrary local values suffice, even if they do not inhabit their
annotations. The declaration prefix has its fixed graph interpretation. -/
theorem Evaluation.denotation (r : Evaluation ds l t a u) (locals : Domain.Val n) :
    let e := Slot.split locals (Graph.globals ds (Real.codes ds))
    Operations.den t e = Operations.den r.value e :=
  Graph.all_locals (loaded r.checked.admitted) r.path.conv (Real.codes ds) locals

end Checker

open Dispatch (Args applyArgs)
variable {a : Instance d} {B : Receiver d} {x A : Term d} {us : Args d}

private theorem closedForm (ok : admit ds = true)
    (typed : Typed ds (n := 0) (types ds) x A) (form : Term d → Prop)
    (canonical : ∀ {y}, Typed ds (n := 0) (types ds) y A →
      Marked.Normal (program ds) (n := 0) y → form y) :
    ∃ y, Steps (program ds) (n := 0) x y ∧ Marked.Normal (program ds) (n := 0) y ∧ form y ∧
      Operations.den x (Real.vals ds) = Operations.den y (Real.vals ds) ∧
      ∀ z, Steps (program ds) (n := 0) x z → Marked.Normal (program ds) (n := 0) z → z = y := by
  obtain ⟨y,path,nf⟩ := Checker.normalize (n := 0) ds x (typedSN ok (l := .empty) trivial typed)
  have ty := preserve (loaded ok) (l := .empty) trivial typed path
  exact ⟨y,path,nf,canonical ty nf,Graph.conversion (loaded ok) Real.pinned path.conv,
    fun _ p n => Checker.unique (loaded ok) n nf (p.conv.symm.trans path.conv)⟩

/-- Static typing at a data family suffices to expose a complete
constructor. Normalization and preservation require no usage premise. -/
theorem closedData (ok : admit ds = true) (hd : Block.data a ∈ ds)
    (typed : Typed ds (n := 0) (types ds) x (applyArgs a.family.key.term us)) :
    ∃ y, Steps (program ds) (n := 0) x y ∧ Marked.Normal (program ds) (n := 0) y ∧
      Value a.family (n := 0) y ∧ Operations.den x (Real.vals ds) = Operations.den y (Real.vals ds) ∧
      ∀ z, Steps (program ds) (n := 0) x z → Marked.Normal (program ds) (n := 0) z → z = y :=
  closedForm ok typed _ (fun ty nf => canonicalData (loaded ok) hd ty nf)

/-- Either a complete roll or a complete declared introduction. -/
theorem closedReceiver (ok : admit ds = true) (hb : Block.codata B ∈ ds)
    (typed : Typed ds (n := 0) (types ds) x (applyArgs B.key.term us)) :
    ∃ y, Steps (program ds) (n := 0) x y ∧ Marked.Normal (program ds) (n := 0) y ∧
      Producer B (n := 0) y ∧ Operations.den x (Real.vals ds) = Operations.den y (Real.vals ds) ∧
      ∀ z, Steps (program ds) (n := 0) x z → Marked.Normal (program ds) (n := 0) z → z = y :=
  closedForm ok typed _ (fun ty nf => canonicalReceiver (loaded ok) hb ty nf)

theorem Checker.Evaluation.canonicalData {u : Budget 0}
    (r : Checker.Evaluation ds .empty x (applyArgs a.family.key.term us) u)
    (hd : Block.data a ∈ ds) :
    Value a.family (n := 0) r.value ∧
      Operations.den x (Real.vals ds) = Operations.den r.value (Real.vals ds) :=
  ⟨Mixed.canonicalData (loaded r.checked.admitted) hd r.checked.checks.typed r.normal,
    r.denotation Fin.elim0⟩

theorem Checker.Evaluation.canonicalReceiver {u : Budget 0}
    (r : Checker.Evaluation ds .empty x (applyArgs B.key.term us) u)
    (hb : Block.codata B ∈ ds) :
    Producer B (n := 0) r.value ∧
      Operations.den x (Real.vals ds) = Operations.den r.value (Real.vals ds) :=
  ⟨Mixed.canonicalReceiver (loaded r.checked.admitted) hb r.checked.checks.typed r.normal,
    r.denotation Fin.elim0⟩

private theorem observerInput {xs : Args d}
    {p : Method d B.index.isSome (depth B.arity B.index.isSome) × Nat}
    (ok : load ds = true) (hb : Block.codata B ∈ ds) (hp : p ∈ B.methods.zipIdx)
    (hx : xs.map Prod.fst = observerGrades B)
    (h : Typed ds (n := 0) (types ds) (.app p.1.grade (applyArgs p.1.key.term xs) x) A) :
    ∃ ys : Args d, Typed ds (n := 0) (types ds) x (applyArgs B.key.term ys) := by
  have w := Ready.ofValid (ds := ds) (l := .empty) trivial ok
  have whole : Has ds (n := 0) (types ds) (.app p.1.grade (applyArgs p.1.key.term xs) x) := ⟨_,h⟩
  have entry := Observation.observerEntry hb (List.fst_mem_of_mem_zipIdx hp)
  have pr := Observation.prefixTyped w _ entry hx whole.fn
  rw [Term.subst] at pr
  have input := (pr.advance w whole).1
  rw [Observation.domainApply (B := B) (n := 0) (Observation.fixed (n := 0) xs)] at input
  exact ⟨_,input⟩

/-- A closed observation can normalize its receiver first and take the
generated step. Its answer reaches the same normal form as any path
from the original call, even for a function-valued method. -/
theorem closedObservation {xs : Args d} {A : Term d}
    {p : Method d B.index.isSome (depth B.arity B.index.isSome) × Nat}
    (ok : admit ds = true) (hb : Block.codata B ∈ ds) (hp : p ∈ B.methods.zipIdx)
    (hx : xs.map Prod.fst = observerGrades B)
    (h : Typed ds (n := 0) (types ds) (.app p.1.grade (applyArgs p.1.key.term xs) x) A) :
    let observe := Term.app p.1.grade (applyArgs (p.1.key.term (n := 0)) xs)
    ∃ producer answer value : Term d,
      Steps (program ds) (n := 0) x producer ∧ Producer B (n := 0) producer ∧
      step (program ds) (n := 0) (observe producer) = some answer ∧
      Steps (program ds) (n := 0) answer value ∧
      Marked.Normal (program ds) (n := 0) value ∧ Typed ds (n := 0) (types ds) value A ∧
      ∀ z, Steps (program ds) (n := 0) (observe x) z →
        Marked.Normal (program ds) (n := 0) z → z = value := by
  intro observe
  obtain ⟨_,input⟩ := observerInput (loaded ok) hb hp hx h
  obtain ⟨producer,path,_,form,_⟩ := closedReceiver ok hb input
  obtain ⟨answer,hit⟩ := form.observe (loaded ok) hb hp hx
  have prefixPath : Steps (program ds) (n := 0) (observe x) answer :=
    .snoc (path.map observe Step.appR) (.root hit)
  have ty := preserve (loaded ok) (l := .empty) trivial h prefixPath
  obtain ⟨value,rest,nf⟩ := Checker.normalize (n := 0) ds answer
    (typedSN ok (l := .empty) trivial ty)
  exact ⟨producer,answer,value,path,form,hit,rest,nf,
    preserve (loaded ok) (l := .empty) trivial ty rest,
    fun _ p n => Checker.unique (loaded ok) n nf (p.conv.symm.trans (prefixPath.conv.trans rest.conv))⟩

end Linea.Core.Mixed
