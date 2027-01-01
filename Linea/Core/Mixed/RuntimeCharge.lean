import Linea.Core.Mixed.RuntimeForce

/-! External reads spend one unit from the original slot. The successor
retains the rest of the payment, including any deferred methods. -/
namespace Linea.Core.Mixed.Runtime
open Usage Budget
open Dispatch (head)
open Linea.Core.Runtime (Funded funded dummy mask scanErase demand)

variable {d n : Nat} {ds : Library d} {ρ : Store d n} {x y f : Term (d+n)}
  {e : Event n} {q : Grade} {u v : Budget n}

/-- Internal substitutions and rule selections do not consult the store. -/
def charge : Event n → Budget n
  | .read i => single i
  | _ => empty

-- A tick in a paid function prefix cannot originate in a partial group.
-- Its full application therefore admits a sequential split.
private structure Account (ds : Library d) (ρ : Store d n) (x : Term (d+n))
    (e : Event n) (y : Term (d+n)) : Prop where
  ready : ∀ {u}, Funded u (scan (signature ds) x) → Running (signature ds) x
  spend : ∀ {u},
    (∀ i, u i ≠ .zero → Usage.Demand (signature ds) (close ρ (Slot.loc i)) (empty : Budget 0)) →
    Usage.Demand (signature ds) x u →
    ∃ v, Usage.Demand (signature ds) y v ∧ Fits (add (charge e) v) u

private theorem readCharge (i : Fin n) :
    Account ds ρ (.var (Slot.loc i)) (.read i) (head (ρ i)) := by
  constructor
  · intro _ _
    unfold Running
    rw [scan,Slot.split_loc]
    rfl
  intro u store pay
  unfold Usage.Demand at pay
  rw [scan,Slot.split_loc] at pay
  have bound := Paid.var_bound i pay
  have h := store i (Supported.ofFits bound i (by simp [single]))
  refine ⟨empty,?_,by rwa [add_empty]⟩
  simp only [close,Subst.ofLocals,Slot.split_loc,head,Usage.Demand,scan,Slot.split_decl,start] at h ⊢
  cases eq : (signature ds).choice (ρ i) with
  | some => rw [eq] at h; exact (Cost.invalid_rejected _ h).elim
  | none => exact Paid.decl _

private theorem betaCharge {b : Term (d+(n+1))} :
    Account ds ρ (.app q (.lam q dummy b) x) .beta (b.instantiate (mask q x)) := by
  constructor
  · intro _ _; rw [Running,scan,scan]; rfl
  intro u _ pay
  refine ⟨u,Usage.Demand.beta (a := dummy) (q := q) ?_,fits_self⟩
  cases q <;> simpa only [Usage.Demand,scan,State.advance,mask,↓reduceIte,reduceCtorEq] using pay

private theorem ruleCharge (ok : load ds = true) (h : root ds x = some y) :
    Account ds ρ x .rule y := by
  obtain ⟨t,r,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨run,keep⟩ := Mixed.charge ok r
  have same : scan (signature ds) (patch ds x) = scan (signature ds) x := by
    rw [← scanErase,patch_same,scanErase]
  constructor
  · intro _ _
    unfold Running at *
    rwa [same] at run
  intro u _ pay
  refine ⟨u,(demand _).mpr (keep ?_),fits_self⟩
  unfold Usage.Demand
  rwa [same]

private theorem contractCharge {k : Tick ds ρ (.app q f x)}
    (ok : load ds = true) (h : contract ds ρ q f x = some k) :
    Account ds ρ (.app q f x) k.event k.next := by
  unfold contract at h
  split at h
  · rename_i r
    cases h
    exact ruleCharge ok r
  · cases f <;> try contradiction
    rename_i p A b _
    by_cases s : q = p ∧ A = dummy
    · obtain ⟨rfl,rfl⟩ := s
      simp at h
      cases h
      exact betaCharge
    · simp [s] at h

-- A funded application funds the prefix even when its scanner is
-- collecting alternatives. The ready premise rules that case out.
private theorem prefixReady
    (ready : ∀ {v}, Funded v (scan (signature ds) f) → Running (signature ds) f)
    (pay : Funded u (scan (signature ds) (.app q f x))) : Running (signature ds) f := by
  rw [scan] at pay
  obtain ⟨_,_,hf,_,_⟩ := Core.Runtime.split pay
  exact ready hf

private theorem Account.left (a : Account ds ρ f e y) :
    Account ds ρ (.app q f x) e (.app q y x) := by
  constructor
  · intro _ pay; exact (prefixReady a.ready pay).app _ _
  intro u store pay
  obtain ⟨c,b,hf,hx,fit⟩ := (prefixReady a.ready (funded pay)).split pay
  have live : Supported c u := by
    intro i nz
    apply Supported.ofFits fit
    simp only [add,scale]
    revert nz
    cases c i <;> cases q <;> cases b i <;> decide
  obtain ⟨v,hv,cost⟩ := a.spend (fun i nz => store i (live i nz)) hf
  refine ⟨_,hv.app hx,?_⟩
  rw [← add_assoc]
  exact (cost.add fits_self).trans fit

-- Under an unrestricted argument a lookup is counted once, while the
-- remaining argument is still paid at the original multiplicity.
private theorem spendRight {b c : Budget n} (nz : q ≠ .zero) (cost : Fits (add u v) b) :
    Fits (add u (add c (scale q v))) (add c (scale q b)) := by
  intro i
  apply Grade.trans _ ((fits_self (a := c)).add (cost.scale q) i)
  simp only [add,scale]
  revert nz
  cases q <;> cases u i <;> cases v i <;> cases c i <;> decide

private theorem Account.right (a : Account ds ρ x e y) (nz : q ≠ .zero)
    (ready : ∀ {u}, Funded u (scan (signature ds) f) → Running (signature ds) f) :
    Account ds ρ (.app q f x) e (.app q f y) := by
  constructor
  · intro _ pay; exact (prefixReady ready pay).app _ _
  intro u store pay
  obtain ⟨c,b,hf,hx,fit⟩ := (prefixReady ready (funded pay)).split pay
  have live : Supported b u := by
    intro i p
    apply Supported.ofFits fit
    simp only [add,scale]
    revert p nz
    cases c i <;> cases q <;> cases b i <;> decide
  obtain ⟨v,hv,cost⟩ := a.spend (fun i p => store i (live i p)) (hx nz)
  exact ⟨_,hf.app (fun _ => hv),(spendRight nz cost).trans fit⟩

private theorem forced {s : Strategy} (ok : load ds = true) (safe : s ≠ .eagerArms)
    (test : force ds s f = true) (h : Funded u (scan (signature ds) f)) : Running (signature ds) f := by
  cases s with
  | eagerArms => contradiction
  | name => exact force_name_running ok test
  | strict =>
    simp only [force] at test
    unfold Running
    cases eq : scan (signature ds) f <;> rw [eq] at h test <;> first | contradiction | rfl

private theorem account {x : Term (d+n)} {s : Strategy} {k : Tick ds ρ x}
    (ok : load ds = true) (safe : s ≠ .eagerArms) (step : tick ds s ρ x = some k) :
    Account ds ρ x k.event k.next := by
  cases x with
  | var i =>
    rw [tick] at step
    split at step
    · rename_i hi
      cases step
      exact readCharge ⟨i.val,hi⟩
    · contradiction
  | app q f x =>
    rw [tick] at step
    split at step
    · rename_i kf st
      cases step
      exact (account ok safe st).left
    · split at step
      · rename_i live
        split at step
        · rename_i kx st
          cases step
          exact (account ok safe st).right live.1 (forced ok safe live.2)
        · exact contractCharge ok step
      · exact contractCharge ok step
  | _ => simp [tick] at step
termination_by sizeOf x

/-- For each actual strict or name tick, the lookup and successor fit
the incoming budget. Only live store rows need payment. -/
theorem tick_budget {s : Strategy} {k : Tick ds ρ x}
    (ok : load ds = true) (safe : s ≠ .eagerArms)
    (store : ∀ i, u i ≠ .zero →
      Usage.Demand (signature ds) (close ρ (Slot.loc i)) (empty : Budget 0))
    (pay : Usage.Demand (signature ds) x u) (step : tick ds s ρ x = some k) :
    ∃ v, Usage.Demand (signature ds) k.next v ∧ Fits (add (charge k.event) v) u :=
  (account ok safe step).spend store pay

end Linea.Core.Mixed.Runtime
