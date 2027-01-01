import Linea.Core.Mixed.ChargeData
import Linea.Core.Mixed.ChoiceContract

/-! `charge` pays every successful mixed root without typing premises.
`demand_steps` extends this result to finite compatible paths by
simulating the scanner even inside unfinished choice groups. -/
namespace Linea.Core.Mixed
open Budget Dispatch Usage

variable {d n : Nat} {ds : Library d} {x y : Term (d+n)} {a : Budget n}

-- The observer prefix is erased. Loading excludes grade zero on the
-- receiver, so its incoming payment also pays the unscaled producer.
private theorem observer {B : Receiver d}
    {m : Method d B.index.isSome (depth B.arity B.index.isSome)}
    {xs : Args (d+n)} (ok : load ds = true) (hb : Block.codata B ∈ ds)
    (hm : m ∈ B.methods) (hx : xs.map Prod.fst = observerGrades B)
    (pay : Usage.Demand (signature ds) (.app m.grade (applyArgs m.key.term xs) x) a) :
    Usage.Demand (signature ds) x a := by
  have formed := (receiver_formed ok hb).1
  simp only [receiverOK,Bool.and_eq_true,List.all_eq_true] at formed
  have live : m.grade ≠ .zero := by
    have h := (formed.2 m hm).1
    intro eq
    rw [eq] at h
    contradiction
  obtain ⟨run,law⟩ := observer_payment (ordered ok) hb hm hx
  obtain ⟨u,v,hu,hv,fit⟩ := run.split pay
  have le : Fits v (scale m.grade v) := by
    intro i
    change v i ≤ m.grade.times (v i)
    revert live
    cases m.grade <;> cases v i <;> decide
  exact Paid.widen (hv live) ((((law u).mp hu).add le).trans fit)

/-- The source scanner has finished its method group at every successful
root. Each incoming budget pays the actual selected contractum. -/
theorem charge (ok : load ds = true) (e : step (program ds) x = some y) :
    Running (signature ds) x ∧ ∀ {a}, Usage.Demand (signature ds) x a →
      Usage.Demand (signature ds) y a := by
  obtain ⟨r,c,xs,ys,m,rfl,rfl⟩ := parts e
  obtain ⟨b,hb,rs,hr,mem⟩ := compiled_from (generated ok) (List.mem_of_find?_eq_some m.elim)
  cases b with
  | data a =>
    rw [compileBlock] at hr
    cases hr
    obtain ⟨rule,hu,rfl⟩ := List.mem_map.mp mem
    have arm : c ∈ rule.owner.ctors.map (dataArm rule) := List.mem_of_find?_eq_some m.ctor
    obtain ⟨ctor,hc,rfl⟩ := List.mem_map.mp arm
    rw [run_dataArm rule ctor xs ys m.methods m.fields]
    exact chargeData ok hb (dataMatch ok hb hu hc m.methods m.fields).step
  | codata B =>
    rw [compileBlock] at hr
    have hit := List.mem_map_of_mem (f := some) mem
    rw [mapM_keys _ some (fun _ _ eq => eq.symm) hr] at hit
    obtain ⟨p,hp,compiled⟩ := List.mem_map.mp hit
    have props : r.key = p.1.key.level ∧ r.grade = p.1.grade ∧ r.grades = observerGrades B := by
      unfold compileMethod at compiled
      obtain ⟨arms,_,eq⟩ := Option.bind_eq_some_iff.mp compiled
      cases eq
      exact ⟨rfl,rfl,rfl⟩
    have hx := m.methods.trans props.2.2
    have hm := List.fst_mem_of_mem_zipIdx hp
    rw [call,props.1,props.2.1]
    refine ⟨(observer_payment (ordered ok) hb hm hx).1.app _ _,?_⟩
    intro a pay
    have producer := observer ok hb hm hx pay
    rcases observe_method compiled m with ⟨rfl,_⟩ | ⟨i,t,hi,ht,rfl,_⟩
    · rw [run_rollArm B p.2 xs ys hx m.fields]
      exact ((roll_payment ok hb m.fields).2 a).mp producer _ (List.snd_lt_of_mem_zipIdx hp)
    · rw [run_introArm B p.2 i t xs ys hx m.fields]
      exact introContract_demand ok hb hp hi ht m.fields producer

/-- Pending groups keep their arity. A collecting group also retains
payment of its alternatives until the surrounding spine completes it. -/
theorem simulate_step (ok : load ds = true) (e : Step (program ds) x y) (a : Budget n) :
    Sim Matrix.identity a (scan (signature ds) x) (scan (signature ds) y) := by
  induction e with
  | root h =>
    obtain ⟨r,k⟩ := charge ok h
    rw [r]
    exact fun _ pay => k pay
  | @beta q k A t z =>
    rw [scan, scan]
    intro b _ pay
    apply Usage.Demand.beta (a := A)
    unfold Usage.Demand
    rw [scan, scan]
    exact pay
  | piL | piR | lamL => rw [scan,scan]; exact fun _ h => h
  | lamR _ ih =>
    rw [scan,scan]
    intro b _ pay
    exact Paid.bind ((ih (extend _ b)).out (.refl _) (Paid.unbind pay))
  | appL _ ih => rw [scan,scan]; exact (ih a).advance (Sim.same _).out
  | appR _ ih => rw [scan,scan]; exact (Sim.same _).advance (ih a).out

theorem demand_steps (ok : load ds = true) (h : Usage.Demand (signature ds) x a)
    (e : Steps (program ds) x y) : Usage.Demand (signature ds) y a := by
  induction e with
  | nil => exact h
  | snoc _ r ih => exact (simulate_step ok r a).out (.refl _) ih

end Linea.Core.Mixed
