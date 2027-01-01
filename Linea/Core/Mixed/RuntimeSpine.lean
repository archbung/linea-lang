import Linea.Core.Mixed.RuntimeAnswers
import Linea.Core.Mixed.RuntimeSpineCost

/-! Optional observation of a complete unary numeral. Use the ordinary
name strategy until it stops, then continue only inside an exposed
successor. The ordinary weak observations remain unchanged. -/
namespace Linea.Core.Mixed.Runtime
open Mixed.Checker Usage Budget
open Dispatch (head)
open Linea.Core.Runtime (erase again demand subst agree funded)

variable {d n : Nat} {ds : Library d} {ρ : Store d n} {x y : Term (d+n)}
  {z : Term d} (N : NatShape d)

/-- A successful name tick takes priority. The only extra evaluation
context is the child of this family's literal successor. -/
def spineTick (ds : Library d) (ρ : Store d n) (t : Term (d+n)) :
    Option (Tick ds ρ t) :=
  match tick ds .name ρ t with
  | some k => some k
  | none =>
    match t with
    | .app .one f a =>
      if f = head N.succ.level then
        (spineTick ds ρ a).map fun k =>
          ⟨k.event,.app .one f k.next,.right (by decide) k.valid⟩
      else none
    | _ => none
termination_by sizeOf t

private theorem weakStop (h : spineTick N ds ρ x = none) : tick ds .name ρ x = none := by
  rw [spineTick.eq_def] at h
  split at h
  · contradiction
  · assumption

private theorem childStop
    (h : spineTick N ds ρ (.app .one (head N.succ.level) x) = none) :
    spineTick N ds ρ x = none := by
  have w := weakStop N h
  rw [spineTick,w] at h
  simpa only [↓reduceIte,Option.map_eq_none_iff] using h

/-- Every typed Nat stop passes the strict stopping test. Intermediate
work and lookup order can still differ from strict evaluation. -/
theorem spineStopped (ok : admit ds = true) (mem : Marked.Declared ds N.family)
    (typed : Typed ds (n := 0) (types ds) z N.typeTerm) (er : erase x = x)
    (proj : project ρ x = erase z) (stop : spineTick N ds ρ x = none) :
    tick ds .strict ρ x = none := by
  generalize size : sizeOf x = m
  induction m using Nat.strongRecOn generalizing x z with
  | ind m ih =>
    have weak := weakStop N stop
    obtain ⟨c,hc,ts,us,rfl,rfl,gt,gu⟩ :=
      stoppedAgreement (xs := []) ok mem typed er proj weak .nil
    rcases List.mem_cons.mp hc with rfl | hc
    · change ts.map Prod.fst = [] at gt
      cases List.map_eq_nil_iff.mp gt
      change tick ds .strict ρ (.var _) = none
      change tick ds .name ρ (.var _) = none at weak
      rw [tick] at weak ⊢
      exact weak
    · cases List.mem_singleton.mp hc
      change ts.map Prod.fst = [.one] at gt
      change us.map Prod.fst = [.one] at gu
      rcases ts with _ | ⟨⟨q,t⟩,_|_⟩ <;> simp at gt
      rcases us with _ | ⟨⟨w,a⟩,_|_⟩ <;> simp at gu
      subst q w
      change tick ds .name ρ (.app .one (head N.succ.level) t) = none at weak
      have sub := N.predecessor (loaded ok) mem (t := a) typed
      have ex : erase t = t := (Term.app.inj er).2.2
      have px : project ρ t = erase a := (Term.app.inj proj).2.2
      change sizeOf (Term.app .one (head N.succ.level) t) = m at size
      have sm : sizeOf t < m := by rw [← size]; simp; omega
      have st := ih _ sm sub ex px (childStop N stop) rfl
      obtain ⟨f,k,_⟩ := stoppedApp weak
      have fn : tick ds .strict ρ (head N.succ.level) = none := by
        rw [head,tick] at f ⊢
        exact f
      change tick ds .strict ρ (.app .one (head N.succ.level) t) = none
      rw [tick,fn]
      simp only [st,k]
      split <;> rfl

private theorem spineBudget {u : Budget n} {k : Tick ds ρ x}
    (ok : load ds = true) (mem : Marked.Declared ds N.family)
    (store : ∀ i, u i ≠ .zero →
      Usage.Demand (signature ds) (close ρ (Slot.loc i)) (empty : Budget 0))
    (pay : Usage.Demand (signature ds) x u) (step : spineTick N ds ρ x = some k) :
    ∃ v, Usage.Demand (signature ds) k.next v ∧ Fits (add (charge k.event) v) u := by
  generalize size : sizeOf x = m
  induction m using Nat.strongRecOn generalizing x u with
  | ind m ih =>
    rw [spineTick.eq_def] at step
    split at step
    · rename_i t h
      cases step
      exact tick_budget ok (by decide : Strategy.name ≠ .eagerArms) store pay h
    split at step
    · rename_i f a _ _
      split at step
      · rename_i eq
        subst f
        obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp step
        have sm : sizeOf a < m := by rw [← size]; simp; omega
        exact spineSucc_budget (x := a) (y := t.next) (e := t.event) N ok mem
          (fun st p => ih _ sm st p ht rfl) store pay
      · contradiction
    · contradiction

variable {u : Budget n} {A : Term d} {U : Budget 0}

/-- Run without fuel, using a checked closing instance to justify
termination. The store is consulted only by machine transitions. -/
def spineRun (closed : Judgment ds .empty (x.subst (close ρ)) A U) :
    Term (d+n) × List (Fin n) :=
  drive (spineTick N ds ρ) (erase x) (accessible closed (projectErase ρ x))

private theorem spineEnd (h : Acc (Next ds ρ) x)
    (checked : Judgment ds .empty z A U) (er : erase x = x)
    (proj : project ρ x = erase z) (mem : Marked.Declared ds N.family)
    (store : ∀ i, u i ≠ .zero →
      Usage.Demand (signature ds) (close ρ (Slot.loc i)) (empty : Budget 0))
    (pay : Usage.Demand (signature ds) x u) :
    let r := drive (spineTick N ds ρ) x h
    spineTick N ds ρ r.1 = none ∧ erase r.1 = r.1 ∧
    (∃ w, Steps (program ds) (n := 0) z w ∧ Judgment ds .empty w A U ∧ project ρ r.1 = erase w) ∧
    ∃ v, Usage.Demand (signature ds) r.1 v ∧ Fits (add (readBudget r.2) v) u := by
  induction h generalizing u z with
  | intro t h ih =>
    rw [drive]
    cases step : spineTick N ds ρ t with
    | none =>
      exact ⟨step,er,⟨_,.nil,checked,proj⟩,u,pay,fits_self⟩
    | some k =>
      obtain ⟨a,p,f⟩ := spineBudget N (loaded checked.admitted) mem store pay step
      obtain ⟨b,q,g⟩ := k.valid.lift checked proj
      have cb : Judgment ds .empty b A U :=
        ⟨checked.admitted,Checked.preserve (loaded checked.admitted) checked.checks q⟩
      obtain ⟨stop,eq,⟨w,path,hw,pr⟩,v,hv,bill⟩ :=
        ih k.next ⟨_,k.valid⟩ cb (step_erased k.valid er) g
          (fun i nz => store i (supported_tail f i nz)) p
      refine ⟨stop,eq,⟨w,q.trans path,hw,pr⟩,v,hv,?_⟩
      simp only [spineReadBudget,add_assoc]
      exact (fits_self.add bill).trans f

/-- The source decoder, the literal machine numeral and the lookup
guarantee refer to the same execution. The final term also passes the
strict stopping test, without asserting equal logs for the strategies. -/
def SpineResult (ds : Library d) (ρ : Store d n) (x : Term (d+n))
    (u : Budget n) (r : Term (d+n) × List (Fin n)) : Prop :=
  spineTick N ds ρ r.1 = none ∧ tick ds .strict ρ r.1 = none ∧
  (∃ k, N.run ds (x.subst (close ρ)) = some k ∧
    r.1 = numeral (Slot.decl N.zero.level) (Slot.decl N.succ.level) k) ∧
  honors u r.2 = true

theorem spineRun_sound (closed : Judgment ds .empty (x.subst (close ρ)) A U)
    (mem : Marked.Declared ds N.family) (ty : A = N.typeTerm)
    (store : ∀ i, u i ≠ .zero →
      Usage.Demand (signature ds) (close ρ (Slot.loc i)) (empty : Budget 0))
    (pay : Usage.Demand (signature ds) x u) :
    SpineResult N ds ρ x u (spineRun N closed) := by
  subst A
  have noLocals : U = empty := funext fun i => Fin.elim0 i
  subst U
  have acc := accessible closed (projectErase ρ x)
  obtain ⟨stop,er,⟨w,path,ok,proj⟩,v,hv,bill⟩ :=
    spineEnd N acc closed (again _) (projectErase ρ x) mem store ((demand _).mpr pay)
  have strict := spineStopped N closed.admitted mem ok.checks.typed er proj stop
  let normal := evaluateTotal ok
  obtain ⟨⟨k,eq,literal⟩,done⟩ :=
    stoppedNat N closed.admitted mem ok.checks.typed er proj strict normal.path
  refine ⟨stop,strict,⟨k,?_,literal⟩,honors_iff.mpr ?_⟩
  · exact (N.run_iff ds k).mpr ⟨closed,eq ▸ path.trans normal.path,eq ▸ normal.normal⟩
  · have cost := (fits_self.add (empty_fits hv done)).trans bill
    rw [add_empty] at cost
    exact cost

variable {a : Term (d+n)} {l : Locals d n}

/-- Observe a complete natural number with name evaluation of its
producer and of every demanded predecessor. -/
def observeSpine (ok : Judgment ds l x a u) (c : Closing ds l u ρ) :
    Term (d+n) × List (Fin n) :=
  spineRun N (c.check ok)

theorem observeSpine_sound (ok : Judgment ds l x a u) (c : Closing ds l u ρ)
    (mem : Marked.Declared ds N.family) (ty : a.subst (close ρ) = N.typeTerm) :
    SpineResult N ds ρ x u (observeSpine N ok c) :=
  spineRun_sound N (c.check ok) mem ty c.paid ok.checks.usage

/-- After substituting arbitrary typed code, the erased environment
need agree only on declarations and live locals. Substitution happens
before this closed run, so it makes no claim about lookup counts for
the original locals. Only the resulting closed context needs to be
valid. The open premises are typing and payment in the given context. -/
theorem closeNat (N : NatShape d) (mem : Marked.Declared ds N.family)
    (admitted : admit ds = true) {Γ : Context (d+n)}
    (typing : Typed ds (n := n) Γ x a) (paid : Usage.Demand (signature ds) x u)
    {σ τ : Subst (d+n) (d+0)} (fixed : Fixed σ)
    (typed : Images ds (m := 0) Γ (types ds) σ)
    (pay : ∀ i, u i ≠ .zero → Usage.Demand (signature ds) (σ (Slot.loc i)) (Budget.empty : Budget 0))
    (ty : a.subst σ = N.typeTerm)
    (agreeEnv : ∀ i, allowance (d := d) u i ≠ .zero → erase (σ i) = τ i) :
    ∃ k b, N.run ds (x.subst σ) = some k ∧
      (∃ h : Acc (Next ds (n := 0) Fin.elim0) ((erase x).subst τ),
        (drive (spineTick N ds Fin.elim0) ((erase x).subst τ) h).1 = numeral N.z N.s k) ∧
      ∀ fuel ≥ b,
      (run ds .strict (n := 0) Fin.elim0 ((erase x).subst τ) fuel).map Trace.stop =
        some (numeral N.z N.s k) := by
  have h : Judgment ds .empty (x.subst σ) (a.subst σ) Budget.empty :=
    ⟨admitted,trivial,Typed.subst typing fixed typed,paid.subst (M := closingMatrix n) fixed pay⟩
  have c : Closing ds (.empty : Locals d 0) Budget.empty Fin.elim0 :=
    Closing.ofLocals (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  have idclose : close (d := d) (n := 0) Fin.elim0 = Term.var := by
    funext i
    cases i using Slot.cases (d := d) (n := 0) with
    | l j => exact Fin.elim0 j
    | g j => exact (Subst.preserves_ofLocals _ _ j)
  have ts : (a.subst σ).subst (close (n := 0) Fin.elim0) = N.typeTerm := by
    rw [idclose,Term.subst_var,ty]
  obtain ⟨y,log,out⟩ := observe_sound (s := .strict) h c (by decide)
  obtain ⟨k,answer,_,rfl,_⟩ := out.natural N mem ts
  rw [idclose,Term.subst_var] at answer
  obtain ⟨b,stable⟩ := out.stable
  have same : erase (x.subst σ) = (erase x).subst τ := by
    rw [subst]
    exact agree x (funded paid) _ _ agreeEnv
  refine ⟨k,b,answer,?_,fun fuel le => ?_⟩
  · rw [← same]
    obtain ⟨_,_,⟨j,eq,stop⟩,_⟩ := observeSpine_sound N h c mem ts
    rw [idclose,Term.subst_var] at eq
    cases Option.some.inj (eq.symm.trans answer)
    exact ⟨accessible (c.check h) (projectErase Fin.elim0 _),stop⟩
  rw [← same]
  obtain ⟨r,e,eq⟩ := Option.map_eq_some_iff.mp (stable fuel le)
  rw [e]
  exact congrArg some (congrArg Prod.fst eq)

end Linea.Core.Mixed.Runtime
