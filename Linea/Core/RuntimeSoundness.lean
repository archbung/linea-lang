import Linea.Core.RuntimeTermination
import Linea.Core.RuntimeNumerals
import Linea.Core.RuntimeCost

/-! Compare the actual weak stop with normalization of the closed source.
Closing is a proof operation. It never generates a machine lookup. -/
namespace Linea.Core.Runtime
open Checker Dispatch Usage

variable {d n : Nat} {ds : Library d} {l : Locals d n} {u : Budget n}
  {ρ : Store d n} {x y a : Term (d+n)} {s : Strategy} {fuel : Nat} {log : List (Fin n)}

/-- Every image has its substituted type, including those used only in
types. Live images must additionally be paid. In particular, a bare
declaration awaiting a shared method group need not be a paid image. -/
structure Closing (ds : Library d) (l : Locals d n) (u : Budget n) (ρ : Store d n) : Prop where
  typed : Images ds (m := 0) (l.context ds.signature) ds.types (close ρ)
  paid : ∀ i, u i ≠ .zero → Demand ds.signature (close ρ (Slot.loc i)) (Budget.empty : Budget 0)

private theorem closedDecl {σ : Subst (d+n) (d+0)} (fixed : Fixed σ) (k : Fin d) :
    ((l.context ds.signature) (Slot.decl k)).subst σ = ds.types (Slot.decl (n := 0) k) := by
  induction l with
  | empty =>
    have eq : σ = Term.var := by
      funext i
      cases i using Slot.cases (d := d) (n := 0) with
      | l j => exact Fin.elim0 j
      | g c => exact fixed c
    rw [eq,Term.subst_var]
    rfl
  | push l a ih =>
    rw [Slot.decl_succ,Locals.context,Context.push,Slot.cons_succ,Term.weaken,Term.subst_rename]
    apply ih
    intro c
    simpa only [Slot.decl_succ] using fixed c

/-- It suffices to check the original external slots. Declaration
images have the required types because closing fixes the prefix. -/
theorem Closing.ofLocals
    (types : ∀ i, Typed ds (n := 0) ds.types (head (ρ i))
      ((l.context ds.signature (Slot.loc i)).subst (close ρ)))
    (pay : ∀ i, u i ≠ .zero → ds.signature.choice (ρ i) = none) :
    Closing ds l u ρ := by
  constructor
  · intro j
    cases j using Slot.cases (d := d) (n := n) with
    | l i =>
      rw [close,Subst.ofLocals_loc]
      exact types i
    | g c =>
      have fixed : Fixed (close ρ) := Subst.preserves_ofLocals _ _
      rw [closedDecl fixed, fixed c, Fin.castLE_refl]
      exact .var
  · intro i nz
    rw [close,Subst.ofLocals_loc,head,Demand,scan,Slot.split_decl,start,pay i nz]
    exact Paid.decl _

/-- Closing sends every local budget to the unique budget on zero slots. -/
def closingMatrix (n : Nat) : Matrix n 0 where
  act _ := Budget.empty
  nil := rfl
  sum _ _ := rfl
  mul _ _ := funext fun i => Fin.elim0 i
  mono _ i := Fin.elim0 i

theorem Closing.check (c : Closing ds l u ρ) (ok : Judgment ds l x a u) :
    Judgment ds .empty (x.subst (close ρ)) (a.subst (close ρ)) Budget.empty :=
  ⟨ok.1, ok.2.subst (ds := ds) (r := .empty) (M := closingMatrix n) trivial
    (Subst.preserves_ofLocals _ _) c.typed c.paid⟩

/-- The final stopping probe is part of the fuel cost. Any further
fuel gives the very same trace, including the order of internal events. -/
theorem run_stable {r : Trace ds ρ x} (h : run ds s ρ x fuel = some r)
    {k : Nat} (le : fuel ≤ k) : run ds s ρ x k = some r := by
  induction fuel generalizing x k with
  | zero => contradiction
  | succ fuel ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      rw [run] at h ⊢
      cases e : tick ds s ρ x with
      | none => rw [e] at h; exact h
      | some step =>
        rw [e] at h
        obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [ih ht (Nat.le_of_succ_le_succ le), Option.map_some]

theorem observe_stable (h : observe ds s ρ x fuel = some (y,log))
    {k : Nat} (le : fuel ≤ k) : observe ds s ρ x k = some (y,log) := by
  obtain ⟨_,p,eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  rw [observe,run_stable p le]
  rfl

theorem observe_unique {z : Term (d+n)} {other : List (Fin n)} {k : Nat}
    (h : observe ds s ρ x fuel = some (y,log))
    (p : observe ds s ρ x k = some (z,other)) : (y,log) = (z,other) := by
  have l := observe_stable h (Nat.le_max_left fuel k)
  have r := observe_stable p (Nat.le_max_right fuel k)
  exact Option.some.inj (l.symm.trans r)

private theorem run_preserves {r : Trace ds ρ x} (h : run ds s ρ x fuel = some r)
    (P : Term (d+n) → Prop) (init : P x)
    (step : ∀ {v w e}, Transition ds ρ v e w → P v → P w) :
    P r.stop ∧ tick ds s ρ r.stop = none := by
  induction fuel generalizing x r with
  | zero => contradiction
  | succ fuel ih =>
    rw [run] at h
    cases e : tick ds s ρ x with
    | none =>
      rw [e] at h
      cases h
      exact ⟨init,e⟩
    | some t =>
      rw [e] at h
      obtain ⟨u,ht,rfl⟩ := Option.map_eq_some_iff.mp h
      exact ih (x := t.next) (r := u) ht (step t.valid init)

theorem step_erased {e} (p : Transition ds ρ x e y) (h : erase x = x) :
    erase y = y := by
  induction p with
  | read => rfl
  | rule eq =>
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp eq
    apply again
  | beta =>
    rw [erase,erase] at h
    obtain ⟨hb,hx⟩ := (Term.app.inj h).2
    rw [Term.instantiate,subst,(Term.lam.inj hb).2.2]
    congr 1
    funext i
    cases i using Fin.cases with
    | zero =>
      simp only [mask,Fin.cases_zero]
      split
      · rfl
      · rename_i nz
        rwa [ite_eq_right nz] at hx
    | succ => rfl
  | left _ ih =>
    rw [erase] at h ⊢
    rw [ih (Term.app.inj h).2.1,(Term.app.inj h).2.2]
  | right nz _ ih =>
    simp only [erase,ite_eq_right nz] at h ⊢
    rw [(Term.app.inj h).2.1,ih (Term.app.inj h).2.2]

theorem observe_erased (h : observe ds s ρ x fuel = some (y,log)) :
    erase y = y ∧ tick ds s ρ y = none := by
  obtain ⟨_,p,eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  exact run_preserves p (fun t => erase t = t) (again _) step_erased

/-- A weak run on the open term has a closed, typed source representative.
Normalize that representative to recover the answer, even when the machine
returned a closure or left some constructor fields unevaluated. -/
theorem observe_source {A : Term d} {U : Budget 0}
    (closed : Judgment ds .empty (x.subst (close ρ)) A U)
    (h : observe ds s ρ x fuel = some (y,log)) :
    ∃ z, Steps ds (n := 0) (x.subst (close ρ)) z ∧ Judgment ds .empty z A U ∧
      project ρ y = erase z ∧ Steps ds (n := 0) z (evaluateTotal closed).value := by
  obtain ⟨r,p,eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  let P (v : Term (d+n)) := ∃ z, Steps ds (n := 0) (x.subst (close ρ)) z ∧
    Judgment ds .empty z A U ∧ project ρ v = erase z
  have init : P (erase x) := ⟨_,.nil,closed,projectErase ρ x⟩
  have ok := Library.loaded closed.1
  have step : ∀ {v w e}, Transition ds ρ v e w → P v → P w := by
    rintro v w e tr ⟨z,path,typed,proj⟩
    obtain ⟨z',tail,q⟩ := tr.lift typed proj
    exact ⟨z',path.trans tail,⟨closed.1,typed.2.preserve ok tail⟩,q⟩
  obtain ⟨z,path,typed,proj⟩ := (run_preserves p P init step).1
  obtain ⟨_,tail,q⟩ := confluence ok path (evaluateTotal closed).path
  rw [← (evaluateTotal closed).normal.stop q] at tail
  exact ⟨z,path,typed,proj,tail⟩

theorem observe_agrees {A : Term d} {U : Budget 0}
    (closed : Judgment ds .empty (x.subst (close ρ)) A U)
    (h : observe ds s ρ x fuel = some (y,log)) :
    Moves ds (n := 0) (project ρ y) (erase (evaluateTotal closed).value) := by
  obtain ⟨_,_,ok,proj,path⟩ := observe_source closed h
  rw [proj]
  exact simulate closed.1 ok.2.2.2 path

/-- No caller-provided bound is needed. Both the actual stop and the
external read sequence stabilize, with no restriction on the result type. -/
theorem observe_eventually (ok : Judgment ds l x a u) (c : Closing ds l u ρ) (s : Strategy) :
    ∃ y log bound, ∀ k ≥ bound, observe ds s ρ x k = some (y,log) := by
  obtain ⟨r,b,h⟩ := run_eventually (c.check ok) s
  refine ⟨r.stop,reads r.events,b,fun k le => ?_⟩
  rw [observe,h k le]
  rfl

/-- One stop and one lookup sequence witness all guarantees. Readback
can continue reducing inside the stop. Only the actual term is used
to decide whether external obligations have been discharged. -/
structure Outcome (ok : Judgment ds l x a u) (c : Closing ds l u ρ) (s : Strategy)
    (y : Term (d+n)) (log : List (Fin n)) : Prop where
  stable : ∃ bound, ∀ k ≥ bound, observe ds s ρ x k = some (y,log)
  stopped : tick ds s ρ y = none
  agrees : Moves ds (n := 0) (project ρ y) (erase (evaluateTotal (c.check ok)).value)
  budget : ∃ v, Demand ds.signature y v ∧ Budget.Fits (Budget.add (readBudget log) v) u
  complete : Demand ds.signature y Budget.empty → honors u log = true

/-- Any successful observation already gives the stable result.
Forcing all arms is excluded because it may spend a shared slot twice. -/
theorem observe_result (ok : Judgment ds l x a u) (c : Closing ds l u ρ)
    (safe : s ≠ .eagerArms) (h : observe ds s ρ x fuel = some (y,log)) :
    Outcome ok c s y log := by
  have load := Library.loaded ok.1
  exact ⟨⟨fuel,fun _ le => observe_stable h le⟩,(observe_erased h).2,
    observe_agrees (c.check ok) h,
    observe_budget load safe c.paid ok.2.2.2 h,
    observe_honors load safe c.paid ok.2.2.2 h⟩

theorem observe_sound (ok : Judgment ds l x a u) (c : Closing ds l u ρ)
    (safe : s ≠ .eagerArms) : ∃ y log, Outcome ok c s y log := by
  obtain ⟨_,_,b,h⟩ := observe_eventually ok c s
  exact ⟨_,_,observe_result ok c safe (h b (Nat.le_refl _))⟩

/-- The allowance for substitution is the action of the supplied usage
matrix. If two local images share a slot, their sequential charges add. -/
theorem observe_subst {m : Nat} {r : Locals d m} {σ : Subst (d+n) (d+m)}
    {M : Matrix n m} {store : Store d m} (ok : Judgment ds l x a u)
    (valid : Valid ds r) (fixed : Fixed σ)
    (typed : Images ds (l.context ds.signature) (r.context ds.signature) σ)
    (rows : Rows ds.signature σ M u) (c : Closing ds r (M.act u) store)
    (safe : s ≠ .eagerArms) :
    ∃ h : Judgment ds r (x.subst σ) (a.subst σ) (M.act u), ∃ y log, Outcome h c s y log :=
  let h : Judgment ds r (x.subst σ) (a.subst σ) (M.act u) :=
    ⟨ok.1,ok.2.subst (ds := ds) valid fixed typed rows⟩
  ⟨h,observe_sound h c safe⟩

namespace Outcome
variable {ok : Judgment ds l x a u} {c : Closing ds l u ρ} {D : Family d} {xs : Args d}

/-- Data answers agree on the constructor and the full sequence of
argument grades. Fields may retain delayed work in the actual stop. -/
theorem data (out : Outcome ok c s y log) (mem : D ∈ ds)
    (ty : a.subst (close ρ) = applyArgs (head (n := 0) D.key.level) xs) :
    ∃ k ∈ D.ctors, ∃ (ts : Args (d+n)) (ys : Args d),
      y = applyArgs (head k.key.level) ts ∧
      (evaluateTotal (c.check ok)).value = applyArgs (head (n := 0) k.key.level) ys ∧
      ts.map Prod.fst = ctorGrades D k ∧ ys.map Prod.fst = ctorGrades D k := by
  obtain ⟨b,h⟩ := out.stable
  have r := h b (Nat.le_refl _)
  obtain ⟨z,_,checked,proj,path⟩ := observe_source (c.check ok) r
  rw [ty] at checked
  exact stoppedAgreement ok.1 mem checked.2.2.1 (observe_erased r).1 proj out.stopped path

/-- For a family of nullary constructors, a weak stop is a literal
answer and there can be no deferred external reads. -/
theorem nullary (out : Outcome ok c s y log) (mem : D ∈ ds)
    (ty : a.subst (close ρ) = applyArgs (head (n := 0) D.key.level) xs)
    (flat : ∀ k ∈ D.ctors, ctorGrades D k = []) :
    (∃ k ∈ D.ctors, y = head k.key.level ∧
      (evaluateTotal (c.check ok)).value = head (n := 0) k.key.level) ∧
    honors u log = true := by
  obtain ⟨k,hk,ts,ys,et,ey,gt,gy⟩ := out.data mem ty
  rw [flat k hk,List.map_eq_nil_iff] at gt gy
  subst ts ys
  refine ⟨⟨k,hk,et,ey⟩,out.complete ?_⟩
  have rigid := disjoint (Library.loaded ok.1) mem (j := k.key.level)
    (.tail _ (List.mem_map_of_mem (f := fun k => k.key.level) hk))
  rw [et]
  change Demand ds.signature (head k.key.level) (Budget.empty : Budget n)
  rw [head,Demand,scan,Slot.split_decl,start]
  simp only [Library.signature,rigid,Option.bind_none]
  exact Paid.decl _

/-- Selective strict evaluation forces each predecessor. This identifies
the literal stopped numeral, the source decoder's answer and its log
obligation on the same input, even when the constructor slots are shifted. -/
theorem natural (out : Outcome ok c .strict y log) (N : NatShape d)
    (mem : N.family ∈ ds) (ty : a.subst (close ρ) = N.typeTerm) :
    ∃ k, N.run ds (x.subst (close ρ)) = some k ∧
      (evaluateTotal (c.check ok)).value = numeral N.z N.s k ∧
      y = numeral (Slot.decl N.zero.level) (Slot.decl N.succ.level) k ∧
      honors u log = true := by
  obtain ⟨b,h⟩ := out.stable
  have r := h b (Nat.le_refl _)
  obtain ⟨z,_,checked,proj,path⟩ := observe_source (c.check ok) r
  rw [ty] at checked
  obtain ⟨⟨k,eq,stop⟩,done⟩ :=
    stoppedNat N ok.1 mem checked.2.2.1 (observe_erased r).1 proj out.stopped path
  refine ⟨k,?_,eq,stop,out.complete done⟩
  have closed := c.check ok
  rw [ty] at closed
  exact (N.run_iff ds k).mpr ⟨closed,eq ▸ (evaluateTotal (c.check ok)).path,
    eq ▸ (evaluateTotal (c.check ok)).normal⟩

end Outcome

end Linea.Core.Runtime
