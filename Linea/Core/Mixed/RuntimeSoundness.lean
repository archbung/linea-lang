import Linea.Core.Mixed.RuntimeTermination
import Linea.Core.Mixed.RuntimeCost

/-! Compare the actual weak stop with normalization of the closed source.
Closing is a proof operation. It never generates a machine lookup. -/
namespace Linea.Core.Mixed.Runtime
open Mixed.Checker Usage
open Dispatch (head)
open Linea.Core.Runtime (erase again mask subst)

variable {d n : Nat} {ds : Library d} {l : Locals d n} {u : Budget n}
  {ρ : Store d n} {x y a : Term (d+n)} {s : Strategy} {fuel : Nat} {log : List (Fin n)}

/-- Every image has its substituted type, including those used only in
types. Live images must additionally be paid. In particular, a bare
declaration awaiting a shared method group need not be a paid image. -/
structure Closing (ds : Library d) (l : Locals d n) (u : Budget n) (ρ : Store d n) : Prop where
  typed : Images ds (m := 0) (l.context (signature ds)) (types ds) (close ρ)
  paid : ∀ i, u i ≠ .zero → Usage.Demand (signature ds) (close ρ (Slot.loc i)) (Budget.empty : Budget 0)

private theorem closedDecl {σ : Subst (d+n) (d+0)} (fixed : Fixed σ) (k : Fin d) :
    (l.context (signature ds) (Slot.decl k)).subst σ = types ds (Slot.decl (n := 0) k) := by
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
    (types : ∀ i, Typed ds (n := 0) (types ds) (head (ρ i))
      ((l.context (signature ds) (Slot.loc i)).subst (close ρ)))
    (pay : ∀ i, u i ≠ .zero → (signature ds).choice (ρ i) = none) :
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
    rw [close,Subst.ofLocals_loc,head,Usage.Demand,scan,Slot.split_decl,start,pay i nz]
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
  ⟨ok.admitted, Checked.subst (ds := ds) ok.checks (r := .empty) (M := closingMatrix n) trivial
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
    ∃ z, Steps (program ds) (n := 0) (x.subst (close ρ)) z ∧ Judgment ds .empty z A U ∧
      project ρ y = erase z ∧ Steps (program ds) (n := 0) z (evaluateTotal closed).value := by
  obtain ⟨r,p,eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  let P (v : Term (d+n)) := ∃ z, Steps (program ds) (n := 0) (x.subst (close ρ)) z ∧
    Judgment ds .empty z A U ∧ project ρ v = erase z
  have init : P (erase x) := ⟨_,.nil,closed,projectErase ρ x⟩
  have ok := loaded closed.admitted
  have step : ∀ {v w e}, Transition ds ρ v e w → P v → P w := by
    rintro v w e tr ⟨z,path,typed,proj⟩
    obtain ⟨z',tail,q⟩ := tr.lift typed proj
    exact ⟨z',path.trans tail,⟨closed.admitted,Checked.preserve ok typed.checks tail⟩,q⟩
  obtain ⟨z,path,typed,proj⟩ := (run_preserves p P init step).1
  obtain ⟨_,tail,q⟩ := Mixed.confluence (disjoint ok) path (evaluateTotal closed).path
  rw [← (evaluateTotal closed).normal.stop q] at tail
  exact ⟨z,path,typed,proj,tail⟩

theorem observe_agrees {A : Term d} {U : Budget 0}
    (closed : Judgment ds .empty (x.subst (close ρ)) A U)
    (h : observe ds s ρ x fuel = some (y,log)) :
    Moves ds (n := 0) (project ρ y) (erase (evaluateTotal closed).value) := by
  obtain ⟨_,_,ok,proj,path⟩ := observe_source closed h
  rw [proj]
  exact simulate closed.admitted ok.checks.usage path

/-- No caller-provided bound is needed. Both the actual stop and the
external read sequence stabilize, with no restriction on the result type. -/
theorem observe_eventually (ok : Judgment ds l x a u) (c : Closing ds l u ρ) (s : Strategy) :
    ∃ y log bound, ∀ k ≥ bound, observe ds s ρ x k = some (y,log) := by
  obtain ⟨r,b,h⟩ := run_eventually (c.check ok) s
  refine ⟨r.stop,reads r.events,b,fun k le => ?_⟩
  rw [observe,h k le]
  rfl

/-- The stop and log belong to one run. For reply-dependent protocols,
`source` retains a checked representative even if erasure hides its index.
Readback closes any deferred slots without charging a lookup. The budget
therefore counts residual demand on the actual stop before closing. -/
structure Outcome (ok : Judgment ds l x a u) (c : Closing ds l u ρ) (s : Strategy)
    (y : Term (d+n)) (log : List (Fin n)) : Prop where
  stable : ∃ bound, ∀ k ≥ bound, observe ds s ρ x k = some (y,log)
  erased : erase y = y
  source : ∃ z, Steps (program ds) (n := 0) (x.subst (close ρ)) z ∧
    Judgment ds .empty z (a.subst (close ρ)) Budget.empty ∧ project ρ y = erase z ∧
    Steps (program ds) (n := 0) z (evaluateTotal (c.check ok)).value
  stopped : tick ds s ρ y = none
  agrees : Moves ds (n := 0) (project ρ y) (erase (evaluateTotal (c.check ok)).value)
  budget : ∃ v, Usage.Demand (signature ds) y v ∧ Budget.Fits (Budget.add (readBudget log) v) u
  complete : Usage.Demand (signature ds) y Budget.empty → honors u log = true

/-- Any successful observation already gives the stable result.
Forcing all arms is excluded because it may spend a shared slot twice. -/
theorem observe_result (ok : Judgment ds l x a u) (c : Closing ds l u ρ)
    (safe : s ≠ .eagerArms) (h : observe ds s ρ x fuel = some (y,log)) :
    Outcome ok c s y log := by
  have load := loaded ok.admitted
  obtain ⟨erased,stopped⟩ := observe_erased h
  exact {
    stable := ⟨fuel,fun _ le => observe_stable h le⟩
    erased := erased
    source := observe_source (c.check ok) h
    stopped := stopped
    agrees := observe_agrees (c.check ok) h
    budget := observe_budget load safe c.paid ok.checks.usage h
    complete := observe_honors load safe c.paid ok.checks.usage h
  }

theorem observe_sound (ok : Judgment ds l x a u) (c : Closing ds l u ρ)
    (safe : s ≠ .eagerArms) : ∃ y log, Outcome ok c s y log := by
  obtain ⟨_,_,b,h⟩ := observe_eventually ok c s
  exact ⟨_,_,observe_result ok c safe (h b (Nat.le_refl _))⟩

/-- The allowance for substitution is the action of the supplied usage
matrix. If two local images share a slot, their sequential charges add. -/
theorem observe_subst {m : Nat} {r : Locals d m} {σ : Subst (d+n) (d+m)}
    {M : Matrix n m} {store : Store d m} (ok : Judgment ds l x a u)
    (valid : Valid ds r) (fixed : Fixed σ)
    (typed : Images ds (l.context (signature ds)) (r.context (signature ds)) σ)
    (rows : Rows (signature ds) σ M u) (c : Closing ds r (M.act u) store)
    (safe : s ≠ .eagerArms) :
    ∃ h : Judgment ds r (x.subst σ) (a.subst σ) (M.act u), ∃ y log, Outcome h c s y log :=
  let h : Judgment ds r (x.subst σ) (a.subst σ) (M.act u) :=
    ⟨ok.admitted,Checked.subst (ds := ds) ok.checks valid fixed typed rows⟩
  ⟨h,observe_sound h c safe⟩

end Linea.Core.Mixed.Runtime
