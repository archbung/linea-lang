import Linea.Core.UsagePreservation

/-! Erase annotations, types and grade-zero arguments, keeping a dummy
slot for each. A method group in progress may still be used as a
function prefix even though it cannot leave the scanner on its own. -/
namespace Linea.Core.Runtime
open Usage Budget

variable {k m n d : Nat} {S : Signature d} {a : Budget n}

def dummy : Term k := .univ 0

def mask (q : Grade) (x : Term k) : Term k := if q = .zero then dummy else x

def erase {k : Nat} : Term k → Term k
  | .var i => .var i
  | .univ _ | .pi .. => dummy
  | .lam q _ b => .lam q dummy (erase b)
  | .app q f x => .app q (erase f) (if q = .zero then dummy else erase x)

@[simp] theorem erase_dummy : erase (dummy : Term k) = dummy := rfl

@[simp] theorem again (t : Term k) : erase (erase t) = erase t := by
  induction t with
  | app q f x hf hx => cases q <;> simp [erase,hf,hx]
  | _ => simp_all [erase]

theorem rename (t : Term k) (r : Ren k m) :
    erase (t.rename r) = (erase t).rename r := by
  induction t generalizing m with
  | app q f x hf hx => cases q <;> simp [erase,Term.rename,hf,hx,dummy]
  | _ => simp_all [erase,Term.rename,dummy]

private theorem lift (s : Subst k m) :
    (fun i => erase (Subst.lift s i)) = Subst.lift (fun i => erase (s i)) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact rename (s i) Fin.succ

theorem subst (t : Term k) (s : Subst k m) :
    erase (t.subst s) = (erase t).subst (fun i => erase (s i)) := by
  induction t generalizing m with
  | app q f x hf hx => cases q <;> simp [erase,Term.subst,hf,hx,dummy]
  | _ => simp_all [erase,Term.subst,dummy,lift]

theorem scanErase {n : Nat} (S : Signature d) (t : Term (d+n)) : scan S (erase t) = scan S t := by
  cases t with
  | var | univ | pi => simp [erase,scan,dummy]
  | lam q A b => rw [erase,scan,scan,scanErase (n := n+1) S b]
  | app q f x =>
    rw [erase,scan,scan,scanErase S f]
    cases q with
    | zero =>
      cases scan S f <;> simp [State.advance] <;> split <;> rfl
    | _ => simp [scanErase S x]
termination_by sizeOf t

theorem demand (t : Term (d+n)) : Demand S (erase t) a ↔ Demand S t a := by
  unfold Demand
  rw [scanErase]

def Funded (a : Budget n) : State (d+n) → Prop
  | .run c | .collecting _ c => Paid c a
  | .pending .. => True
  | .failed => False

theorem funded {s : State (d+n)} (h : Paid s.out a) : Funded a s := by
  rw [State.ready h]
  exact h

theorem split {s : State (d+n)} {q : Grade} {c : Cost (d+n)}
    (p : Funded a (s.advance q c)) :
    ∃ u v, Funded u s ∧ Supported u a ∧ (q ≠ .zero → Paid c v ∧ Supported v a) := by
  cases s with
  | failed => contradiction
  | run f =>
    obtain ⟨u,b,hf,hb,l⟩ := Paid.split p
    obtain ⟨v,hv,k⟩ := Paid.unpay hb
    have both := Supported.ofFits ((fits_self.add k).trans l)
    refine ⟨u,v,hf,?_,fun z => ⟨by simpa only [ite_eq_right z] using hv z,?_⟩⟩
    · intro i nz
      apply both
      simp only [add,scale]
      revert nz
      cases u i <;> cases q <;> cases v i <;> decide
    · intro i nz
      apply both
      simp only [add,scale]
      revert nz z
      cases u i <;> cases q <;> cases v i <;> decide
  | pending k l =>
    cases k <;> cases q <;> try contradiction
    all_goals first | exact ⟨a,a,trivial,.refl _,fun _ => ⟨p,.refl _⟩⟩ | exact ⟨a,a,trivial,.refl _,by simp⟩
  | collecting k arms =>
    cases k <;> cases q <;> try contradiction
    all_goals
      obtain ⟨l,r⟩ := Paid.arms p
      exact ⟨a,a,l,.refl _,fun _ => ⟨r,.refl _⟩⟩

/-- Two substitutions agreeing on declarations and paid locals agree
on the erased term. Includes partly collected alternatives. -/
theorem agree {n m : Nat} {a : Budget n} (t : Term (d+n)) (h : Funded a (scan S t)) (s r : Subst (d+n) m)
    (same : ∀ i, allowance (d := d) a i ≠ .zero → s i = r i) :
    (erase t).subst s = (erase t).subst r := by
  cases t with
  | var i =>
    apply same
    cases i using Slot.cases (d := d) (n := n) with
    | g j => simp [allowance,Slot.split_decl]
    | l j =>
      rw [scan,Slot.split_loc] at h
      rw [allowance,Slot.split_loc]
      have k := Paid.var_bound j h j
      simp [single] at k
      intro e
      rw [e] at k
      exact (by decide : ¬ Grade.one ≤ Grade.zero) k
  | univ | pi => rfl
  | lam q A b =>
    rw [scan] at h
    rw [erase,Term.subst,Term.subst]
    congr 1
    apply agree (n := n+1) b (funded (Paid.unbind h))
    rw [allowance_extend]
    intro i
    cases i using Fin.cases with
    | zero => exact fun _ => rfl
    | succ j => exact fun nz => congrArg Term.weaken (same j nz)
  | app q f x =>
    rw [scan] at h
    obtain ⟨u,v,hf,fu,hx⟩ := split h
    have restrict : ∀ {b}, Supported b a →
        ∀ i, allowance (d := d) b i ≠ .zero → s i = r i := by
      intro b p i nz
      apply same
      cases i using Slot.cases (d := d) (n := n) with
      | g j => simp [allowance,Slot.split_decl]
      | l j => rw [allowance,Slot.split_loc] at nz ⊢; exact p j nz
    rw [erase,Term.subst,Term.subst,agree f hf s r (restrict fu)]
    split
    · rfl
    · rename_i live
      rw [agree x (funded (hx live).1) s r (restrict (hx live).2)]
termination_by sizeOf t

theorem instantiate {q : Grade} {b : Term (d+(n+1))}
    (h : Demand S b (extend q a)) (x : Term (d+n)) :
    erase (b.instantiate x) = (erase b).instantiate (mask q (erase x)) := by
  rw [Term.instantiate,subst,Term.instantiate]
  apply agree (n := n+1) b (funded h)
  rw [allowance_extend]
  intro i
  cases i using Fin.cases with
  | zero =>
    change q ≠ .zero → erase x = mask q (erase x)
    intro z
    simp [mask,z]
  | succ => intro; rfl

end Linea.Core.Runtime
