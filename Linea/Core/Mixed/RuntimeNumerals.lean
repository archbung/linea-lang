import Linea.Core.Mixed.Numerals
import Linea.Core.Mixed.RuntimeState

/-! Strict evaluation demands the child of each successor. This permits
literal numeral observations in the original scope, before readback. -/
namespace Linea.Core.Mixed.Runtime
open Dispatch (head)
open Linea.Core.Mixed.Checker Usage
open Linea.Core.Runtime (erase)

variable {d n : Nat} {ds : Library d} {ρ : Store d n}
  {t : Term (d+n)} {s y : Term d} (N : NatShape d)

private theorem rigidSucc (load : load ds = true) (mem : Marked.Declared ds N.family) :
    lookup (program ds) N.succ.level = none :=
  mem.ctor load (a := ⟨N.succ, .child .one .none (.result .none)⟩) (.tail _ (.head _))

private theorem normalNumeral (load : load ds = true) (mem : Marked.Declared ds N.family) (k : Nat) :
    Marked.Normal (program ds) (n := 0) (numeral N.z N.s k) := by
  induction k with
  | zero =>
    intro y h
    cases h with | root e => contradiction
  | succ k ih =>
    intro y h
    cases h with
    | root e =>
      obtain ⟨_,sel,_⟩ := step_head (n := 0) (j := N.succ.level)
        (xs := [(.one,numeral N.z N.s k)]) e
      rw [rigidSucc N load mem] at sel
      contradiction
    | appL h => cases h with | root e => contradiction
    | appR h => exact ih h

private theorem paidNumeral (load : load ds = true) (mem : Marked.Declared ds N.family) (k : Nat) :
    Usage.Demand (signature ds) (n := n)
      (numeral (Slot.decl N.zero.level) (Slot.decl N.succ.level) k) Budget.empty := by
  induction k with
  | zero =>
    have sel := N.zeroChoice load mem
    simp only [Usage.Demand,numeral,scan,Slot.split_decl,start,sel,State.out]
    exact Paid.decl _
  | succ k ih =>
    have sel := N.succChoice load mem
    simp only [Usage.Demand,numeral,scan,Slot.split_decl,start,sel,State.advance,State.out]
    exact Paid.seq (Paid.decl _) (Paid.pay ih .one)

/-- The actual strict stop and its closed source representative are both
literal numerals. Name evaluation can instead leave an unread child. -/
theorem stoppedNumeral (ok : admit ds = true) (mem : Marked.Declared ds N.family)
    (typed : Typed ds (n := 0) (types ds) s N.typeTerm)
    (er : erase t = t) (proj : project ρ t = erase s) (stop : tick ds .strict ρ t = none) :
    ∃ k, s = numeral N.z N.s k ∧
      t = numeral (Slot.decl N.zero.level) (Slot.decl N.succ.level) k := by
  generalize size : sizeOf t = m
  induction m using Nat.strongRecOn generalizing s t with
  | ind m ih =>
    obtain ⟨c,hc,ts,us,rfl,rfl,gt,gu⟩ :=
      stoppedAgreement (xs := []) ok mem typed er proj stop .nil
    rcases List.mem_cons.mp hc with rfl | hc
    · change ts.map Prod.fst = [] at gt
      change us.map Prod.fst = [] at gu
      cases List.map_eq_nil_iff.mp gt
      cases List.map_eq_nil_iff.mp gu
      exact ⟨0,rfl,rfl⟩
    · cases List.mem_singleton.mp hc
      change ts.map Prod.fst = [.one] at gt
      change us.map Prod.fst = [.one] at gu
      rcases ts with _ | ⟨⟨q,x⟩,_|_⟩ <;> simp at gt
      rcases us with _ | ⟨⟨w,a⟩,_|_⟩ <;> simp at gu
      subst q w
      change tick ds .strict ρ (.app .one (head N.succ.level) x) = none at stop
      have load := loaded ok
      have later := (stoppedApp stop).2.2 (by decide) (by
        simp [force,head,scan,Slot.split_decl,start,N.succChoice load mem])
      have sub := N.predecessor load mem (t := a) typed
      have ex : erase x = x := (Term.app.inj er).2.2
      have px : project ρ x = erase a := (Term.app.inj proj).2.2
      change sizeOf (Term.app .one (head N.succ.level) x) = m at size
      have smaller : sizeOf x < m := by rw [← size]; simp; omega
      obtain ⟨k,ha,hx⟩ := ih _ smaller sub ex px later rfl
      subst a x
      exact ⟨k+1,rfl,rfl⟩

/-- Every source reduct from a strict Nat stop agrees with its literal
observation. No external demand remains at that observation. -/
theorem stoppedNat (ok : admit ds = true) (mem : Marked.Declared ds N.family)
    (typed : Typed ds (n := 0) (types ds) s N.typeTerm)
    (er : erase t = t) (proj : project ρ t = erase s) (stop : tick ds .strict ρ t = none)
    (path : Steps (program ds) (n := 0) s y) :
    (∃ k, y = numeral N.z N.s k ∧ t = numeral (Slot.decl N.zero.level) (Slot.decl N.succ.level) k) ∧
      Usage.Demand (signature ds) t Budget.empty := by
  obtain ⟨k,rfl,rfl⟩ := stoppedNumeral N ok mem typed er proj stop
  have load := loaded ok
  exact ⟨⟨k,((normalNumeral N load mem k).stop path).symm,rfl⟩,paidNumeral N load mem k⟩

end Linea.Core.Mixed.Runtime
