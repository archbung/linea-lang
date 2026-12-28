import Linea.Core.Payment
import Linea.Core.Transport

/-! A simulation of the scanner while methods are still being supplied.
A variable can be replaced by a pending group only where no live use
is required. The simulation records this condition on each incoming budget. -/
namespace Linea.Core.Usage
open Budget
variable {d n m : Nat} {S : Signature d} {M : Matrix n m} {a b : Budget n}
  {s : State (d+n)} {t : State (d+m)} {u : Cost (d+n)} {v : Cost (d+m)}

def Supported (b a : Budget n) := ∀ i, b i ≠ .zero → a i ≠ .zero

theorem Supported.refl (a : Budget n) : Supported a a := fun _ k => k

theorem Supported.ofFits (h : Fits b a) : Supported b a := by
  intro i k
  rcases h i with e|e
  · rwa [← e]
  · rw [e]; decide

def Safe (M : Matrix n m) (a : Budget n) (u : Cost (d+n)) (v : Cost (d+m)) :=
  ∀ {b}, Supported b a → Paid u b → Paid v (M.act b)

/-- Pending and collecting states must retain their remaining arities.
A failed source puts no obligation on its replacement. -/
def Sim (M : Matrix n m) (a : Budget n) (s : State (d+n)) (t : State (d+m)) :=
  match s with
  | .run u => Safe M a u t.out
  | .pending k l => t = State.pending k l
  | .collecting l u => ∃ v, t = State.collecting l v ∧ Safe M a u v
  | .failed => True

theorem Sim.out (h : Sim M a s t) : Safe M a s.out t.out := by
  intro b k p
  cases s with
  | run => exact h k p
  | _ => exact (Cost.invalid_rejected _ p).elim

theorem Sim.advance {q} (h : Sim M a s t) (p : Safe M a u v) :
    Sim M a (s.advance q u) (t.advance q v) := by
  cases s with
  | failed => trivial
  | pending k l =>
    change t = _ at h
    subst t
    cases k <;> cases q <;> simp [State.advance, Sim, p]
  | collecting l w =>
    obtain ⟨z,rfl,r⟩ := h
    have alt : Safe M a (.alt w u) (.alt z v) :=
      fun k pay => .alt (r k (Paid.arms pay).1) (p k (Paid.arms pay).2)
    cases l <;> cases q <;> simp [State.advance, Sim, State.out, alt]
  | run w =>
    intro b k pay
    obtain ⟨c,e,hw,he,le⟩ := Paid.split pay
    obtain ⟨g,hg,lg⟩ := Paid.unpay he
    have bound := (fits_self.add lg).trans le
    have sub : Supported (add c (scale q g)) a :=
      fun i nz => k i (Supported.ofFits bound i nz)
    have left : Supported c a := by
      intro i nz
      apply sub
      simp only [add]
      generalize scale q g i = y
      revert nz
      cases c i <;> cases y <;> decide
    have fw := h left hw
    have arg : Paid (.pay q (if q = .zero then .atom else v)) (M.act (scale q g)) := by
      rw [M.mul]
      by_cases eq : q = .zero
      · subst q; exact Paid.erase
      have right : Supported g a := by
        intro i nz
        apply sub
        simp only [add, scale]
        revert nz eq
        cases c i <;> cases g i <;> cases q <;> decide
      rw [ite_eq_right eq]
      exact Paid.pay (p right (by simpa only [ite_eq_right eq] using hg eq)) q
    rw [State.ready fw]
    exact Paid.widen (Paid.seq fw arg) (by rw [← M.sum]; exact M.mono bound)

theorem Sim.same (s : State (d+n)) : Sim Matrix.identity a s s := by
  cases s with
  | failed => trivial
  | run => exact fun _ h => h
  | collecting _ u => exact ⟨u,rfl,fun _ h => h⟩
  | pending => rfl

theorem Sim.bind {q} {s : State (d+(n+1))} {t : State (d+(m+1))}
    (h : Sim M.lift (extend .many a) s t) :
    Sim M a (.run (.bind q s.out)) (.run (.bind q t.out)) := by
  intro b k p
  apply Paid.bind
  rw [← Matrix.lift_act]
  apply h.out _ (Paid.unbind p)
  intro i
  cases i using Fin.cases
  · exact fun _ => by simp [extend]
  · exact k _

variable {σ : Subst (d+n) (d+m)}

def Rows (S : Signature d) (σ : Subst (d+n) (d+m)) (M : Matrix n m) (a : Budget n) :=
  ∀ i, a i ≠ .zero → Demand S (σ (Slot.loc i)) (M.act (single i))

private theorem simulate (P : ∀ {n m}, Subst (d+n) (d+m) → Matrix n m → Budget n → Prop)
    (up : ∀ {n m} {σ : Subst (d+n) (d+m)} {M : Matrix n m} {a}, P σ M a →
      P (n := n+1) (m := m+1) (Subst.lift σ) M.lift (extend .many a))
    (rows : ∀ {n m} {σ : Subst (d+n) (d+m)} {M : Matrix n m} {a}, P σ M a → Rows S σ M a)
    {n m : Nat} {σ : Subst (d+n) (d+m)} {M : Matrix n m} {a : Budget n}
    (x : Term (d+n)) (fixed : Fixed σ) (h : P σ M a) :
    Sim M a (scan S x) (scan S (x.subst σ)) := by
  cases x with
  | var i =>
    cases i using Slot.cases (d := d) (n := n) with
    | l i =>
      rw [scan, Slot.split_loc, Term.subst]
      intro b k pay
      have bound := Paid.var_bound i pay
      have nz := k i (Supported.ofFits bound i (by simp [single]))
      exact Paid.widen (rows h i nz) (M.mono bound)
    | g c =>
      simp only [Term.subst, fixed c, Fin.castLE_refl, scan, Slot.split_decl, start]
      split
      · rfl
      · intro b _ pay
        exact Paid.widen (Paid.decl c) (by rw [← M.nil]; exact M.mono (Paid.global_bound c pay))
  | univ | pi =>
    rw [Term.subst, scan, scan]
    intro b _ pay
    exact Paid.widen Paid.atom (by rw [← M.nil]; exact M.mono (Paid.atom_bound pay))
  | lam q _ u =>
    rw [Term.subst, scan, scan]
    exact Sim.bind (q := q) (simulate (n := n+1) (m := m+1) P up rows u fixed.lift (up h))
  | app q f x =>
    rw [Term.subst, scan, scan]
    exact Sim.advance (q := q) (simulate P up rows f fixed h) (simulate P up rows x fixed h).out
termination_by sizeOf x

/-- A renaming can identify two locals. Charge each through its matrix row. -/
def VariableRows (σ : Subst (d+n) (d+m)) (M : Matrix n m) (_ : Budget n) :=
  ∀ i : Fin n, ∃ j : Fin m, σ (Slot.loc i) = .var (Slot.loc j) ∧ M.act (single i) = single j

theorem Demand.variables {x : Term (d+n)} (h : Demand S x a) (fixed : Fixed σ)
    (v : VariableRows σ M a) : Demand S (x.subst σ) (M.act a) := by
  refine (simulate (@VariableRows d) ?_ ?_ x fixed v).out (.refl _) h
  · intro n m s K a hs i
    cases i using Fin.cases with
    | zero => exact ⟨0,rfl,by rw [single_zero, Matrix.lift_act, K.nil, single_zero]⟩
    | succ i =>
      obtain ⟨j,e,k⟩ := hs i
      refine ⟨j.succ,?_,by rw [single_succ, Matrix.lift_act, k, single_succ]⟩
      change (s (Slot.loc i)).weaken = _
      rw [e]
      rfl
  · intro n m s K a hs i _
    obtain ⟨j,e,k⟩ := hs i
    rw [e,k]
    unfold Demand
    rw [scan, Slot.split_loc]
    exact Paid.localVar j

theorem Demand.weaken {x : Term (d+n)} (h : Demand S x a) :
    Demand S (n := n+1) x.weaken (extend .zero a) := by
  rw [Term.weaken, Term.rename_eq_subst]
  exact h.variables (M := Matrix.shift) Ren.fixed_succ.images
    (fun i => ⟨i.succ,rfl,(single_succ i).symm⟩)

/-- Only rows with a nonzero allowance require a usage derivation. -/
theorem Demand.subst {x : Term (d+n)} (h : Demand S x a) (fixed : Fixed σ)
    (p : Rows S σ M a) : Demand S (x.subst σ) (M.act a) := by
  refine (simulate (fun {_ _} => Rows S) ?_ (fun e => e) x fixed p).out (.refl _) h
  intro n m s K a hs i nz
  cases i using Fin.cases with
  | zero =>
    rw [single_zero, Matrix.lift_act, K.nil, ← single_zero]
    change Demand S (n := m+1) (.var (Slot.loc 0)) _
    unfold Demand
    rw [scan, Slot.split_loc]
    exact Paid.localVar _
  | succ i =>
    rw [single_succ, Matrix.lift_act]
    exact (hs i nz).weaken

end Linea.Core.Usage
