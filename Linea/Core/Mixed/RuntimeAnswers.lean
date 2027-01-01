import Linea.Core.Mixed.RuntimeNumerals
import Linea.Core.Mixed.RuntimeExecution

/-! Recover producer heads and literal or deferred data answers from one actual weak stop. -/
namespace Linea.Core.Mixed.Runtime.Outcome
open Mixed.Checker Usage
open Dispatch (Args applyArgs ctorGrades head)

variable {d n : Nat} {ds : Library d} {l : Locals d n} {u : Budget n}
  {ρ : Store d n} {x y a : Term (d+n)} {s : Strategy} {log : List (Fin n)}
  {ok : Judgment ds l x a u} {c : Closing ds l u ρ} {D : Family d} {xs : Args d}

/-- The actual stop exposes the same roll or introduction as the source
normal form. Their payloads can differ, but every argument grade agrees. -/
theorem receiver {B : Receiver d} (out : Outcome ok c s y log) (mem : Block.codata B ∈ ds)
    (ty : a.subst (close ρ) = applyArgs (B.key.term (n := 0)) xs) :
    Producer B y ∧ Producer B (n := 0) (evaluateTotal (c.check ok)).value ∧
    ∃ (k : Fin d) (ts : Args (d+n)) (ys : Args d),
      y = applyArgs (head k) ts ∧
      (evaluateTotal (c.check ok)).value = applyArgs (head (n := 0) k) ys ∧
      ts.map Prod.fst = ys.map Prod.fst := by
  obtain ⟨z,_,checked,proj,path⟩ := out.source
  rw [ty] at checked
  exact stoppedProducerAgreement ok.admitted mem checked.checks.typed out.erased proj out.stopped path

/-- Data answers agree on the constructor and the full sequence of
argument grades. Fields may retain delayed work in the actual stop. -/
theorem data (out : Outcome ok c s y log) (mem : Marked.Declared ds D)
    (ty : a.subst (close ρ) = applyArgs (head (n := 0) D.key.level) xs) :
    ∃ k ∈ D.ctors, ∃ (ts : Args (d+n)) (ys : Args d),
      y = applyArgs (head k.key.level) ts ∧
      (evaluateTotal (c.check ok)).value = applyArgs (head (n := 0) k.key.level) ys ∧
      ts.map Prod.fst = ctorGrades D k ∧ ys.map Prod.fst = ctorGrades D k := by
  obtain ⟨z,_,checked,proj,path⟩ := out.source
  rw [ty] at checked
  exact stoppedAgreement ok.admitted mem checked.checks.typed out.erased proj out.stopped path

/-- For a family of nullary constructors, a weak stop is a literal
answer and there can be no deferred external reads. -/
theorem nullary (out : Outcome ok c s y log) (mem : Marked.Declared ds D)
    (ty : a.subst (close ρ) = applyArgs (head (n := 0) D.key.level) xs)
    (flat : ∀ k ∈ D.ctors, ctorGrades D k = []) :
    (∃ k ∈ D.ctors, y = head k.key.level ∧
      (evaluateTotal (c.check ok)).value = head (n := 0) k.key.level) ∧
    honors u log = true := by
  obtain ⟨k,hk,ts,ys,et,ey,gt,gy⟩ := out.data mem ty
  rw [flat k hk,List.map_eq_nil_iff] at gt gy
  subst ts ys
  refine ⟨⟨k,hk,et,ey⟩,out.complete ?_⟩
  obtain ⟨i, hi, rfl⟩ := mem
  have rigid := choice_ctor (ordered (loaded ok.admitted)) hi hk
  rw [et]
  change Usage.Demand (signature ds) (head k.key.level) (Budget.empty : Budget n)
  rw [head,Usage.Demand,scan,Slot.split_decl,start]
  rw [rigid]
  exact Paid.decl _

/-- Selective strict evaluation forces each predecessor. This identifies
the literal stopped numeral, the source decoder's answer and its log
obligation on the same input, even when the constructor slots are shifted. -/
theorem natural (out : Outcome ok c .strict y log) (N : NatShape d)
    (mem : Marked.Declared ds N.family) (ty : a.subst (close ρ) = N.typeTerm) :
    ∃ k, N.run ds (x.subst (close ρ)) = some k ∧
      (evaluateTotal (c.check ok)).value = numeral N.z N.s k ∧
      y = numeral (Slot.decl N.zero.level) (Slot.decl N.succ.level) k ∧
      honors u log = true := by
  obtain ⟨z,_,checked,proj,path⟩ := out.source
  rw [ty] at checked
  obtain ⟨⟨k,eq,stop⟩,done⟩ :=
    stoppedNat N ok.admitted mem checked.checks.typed out.erased proj out.stopped path
  refine ⟨k,?_,eq,stop,out.complete done⟩
  have closed := c.check ok
  rw [ty] at closed
  exact (N.run_iff ds k).mpr ⟨closed,eq ▸ (evaluateTotal (c.check ok)).path,
    eq ▸ (evaluateTotal (c.check ok)).normal⟩

end Linea.Core.Mixed.Runtime.Outcome
