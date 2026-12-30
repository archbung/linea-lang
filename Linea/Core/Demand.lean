import Linea.Core.Grade

/-! A declarative usage relation and its least-budget algorithm.
Sequential composition adds costs. Alternative arms must both admit
the same budget. Erasure discharges even an impossible obligation. -/
namespace Linea.Core

namespace Grade

def plus : Grade → Grade → Grade
  | zero, q | q, zero => q
  | _, _ => many

def times : Grade → Grade → Grade
  | zero, _ | _, zero => zero
  | one, q | q, one => q
  | many, many => many

theorem trans {a b c : Grade} : a ≤ b → b ≤ c → a ≤ c := by
  cases a <;> cases b <;> cases c <;> decide

theorem plus_mono {a b c d : Grade} : a ≤ b → c ≤ d → plus a c ≤ plus b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem times_mono (q : Grade) {a b : Grade} : a ≤ b → times q a ≤ times q b := by
  cases a <;> cases b <;> cases q <;> decide

end Grade

abbrev Budget (n : Nat) := Fin n → Grade

namespace Budget
variable {n : Nat}
def empty : Budget n := fun _ => .zero
def single (i : Fin n) : Budget n := fun j => if j = i then .one else .zero
def add (a b : Budget n) : Budget n := fun i => (a i).plus (b i)
def share (a b : Budget n) : Budget n := fun i => (a i).join (b i)
def scale (q : Grade) (a : Budget n) : Budget n := fun i => q.times (a i)
def extend (q : Grade) (a : Budget n) : Budget (n+1) := Fin.cases q a
def tail (a : Budget (n+1)) : Budget n := fun i => a i.succ
def Fits (a b : Budget n) : Prop := ∀ i, a i ≤ b i
instance (a b : Budget n) : Decidable (Fits a b) := inferInstanceAs (Decidable (∀ i, a i ≤ b i))

theorem fits_self {a : Budget n} : Fits a a := fun _ => .inl rfl

theorem covers (a b : Budget n) : Fits a (share a b) ∧ Fits b (share a b) := by
  have h := fun i => (Grade.join_le_iff (a i) (b i) _).mp (fits_self (a := share a b) i)
  exact ⟨fun i => (h i).1, fun i => (h i).2⟩
end Budget

inductive Cost : Nat → Type where
  | var : Fin n → Cost n
  | atom : Cost n
  | seq : Cost n → Cost n → Cost n
  | alt : Cost n → Cost n → Cost n
  | pay : Grade → Cost n → Cost n
  | bind : Grade → Cost (n+1) → Cost n

open Budget

inductive Use : {n : Nat} → Cost n → Budget n → Prop where
  | var (i : Fin n) : Use (.var i) (single i)
  | atom : Use (n := n) .atom empty
  | seq : Use (n := n) s a → Use t b → Use (.seq s t) (add a b)
  -- The same allowance must work whichever arm runs. Use widen on
  -- each arm separately before joining them at a common allowance.
  | alt : Use (n := n) s a → Use t a → Use (.alt s t) a
  | pay (q) : Use (n := n) t a → Use (.pay q t) (scale q a)
  | erase : Use (n := n) (.pay .zero t) empty
  | bind : Use (n := n+1) t (extend q a) → Use (.bind q t) a
  | widen : Use (n := n) t a → Fits a b → Use t b

def Cost.infer {n : Nat} : Cost n → Option (Budget n)
  | .atom => some empty
  | .var i => some (single i)
  | .seq s t => s.infer.bind fun a => add a <$> t.infer
  | .alt s t => s.infer.bind fun a => share a <$> t.infer
  | .pay q t => if q = .zero then some empty else scale q <$> t.infer
  | .bind q t => t.infer.bind fun b => if b 0 ≤ q then some (tail b) else none

variable {n : Nat} {t : Cost n} {a : Budget n}

/-- Every derivation covers the computed cost. The binder case checks
the new slot before forgetting it. -/
theorem Use.principal (h : Use t a) : ∃ b, t.infer = some b ∧ Fits b a := by
  induction h with
  | atom | var | erase => exact ⟨_, rfl, fits_self⟩
  | seq _ _ ih jh =>
    obtain ⟨b, hb, fb⟩ := ih
    obtain ⟨c, hc, fc⟩ := jh
    exact ⟨add b c, by simp [Cost.infer, hb, hc], fun i => Grade.plus_mono (fb i) (fc i)⟩
  | alt _ _ ih jh =>
    obtain ⟨b, hb, fb⟩ := ih
    obtain ⟨c, hc, fc⟩ := jh
    exact ⟨share b c, by simp [Cost.infer, hb, hc],
      fun i => (Grade.join_le_iff _ _ _).mpr ⟨fb i, fc i⟩⟩
  | pay q _ ih =>
    obtain ⟨b, hb, fb⟩ := ih
    exact ⟨scale q b, by cases q <;> simp [Cost.infer, hb] <;> rfl,
      fun i => Grade.times_mono q (fb i)⟩
  | bind _ ih =>
    obtain ⟨b, hb, fb⟩ := ih
    have head := fb 0
    simp [extend] at head
    exact ⟨tail b, by simp [Cost.infer, hb, head],
      fun i => by simpa [extend, tail] using fb i.succ⟩
  | widen _ f ih =>
    obtain ⟨b, hb, fb⟩ := ih
    exact ⟨b, hb, fun i => Grade.trans (fb i) (f i)⟩

/-- The computed cost is itself attainable, including the join of alternatives. -/
theorem Cost.sound (h : t.infer = some a) : Use t a := by
  induction t with
  | atom | var =>
    simp only [infer, Option.some.injEq] at h
    subst a
    constructor!
  | seq s t ih jh =>
    cases hs : s.infer <;> cases ht : t.infer <;> simp [infer, hs, ht] at h
    subst a
    exact .seq (ih hs) (jh ht)
  | alt s t ih jh =>
    cases hs : s.infer <;> cases ht : t.infer <;> simp [infer, hs, ht] at h
    subst a
    exact .alt ((ih hs).widen (covers _ _).1) ((jh ht).widen (covers _ _).2)
  | pay q t ih =>
    by_cases e : q = .zero
    · subst q
      simp [infer] at h
      subst a
      exact .erase
    cases ht : t.infer <;> simp [infer, e, ht] at h
    subst a
    exact .pay q (ih ht)
  | bind q t ih =>
    cases ht : t.infer with
    | none => simp [infer, ht] at h
    | some b =>
      by_cases e : b 0 ≤ q <;> simp [infer, ht, e] at h
      subst a
      apply Use.bind
      apply (ih ht).widen
      intro i
      cases i using Fin.cases
      · exact e
      · simp [extend, tail]
        exact .inl rfl

def Cost.check (c : Cost n) (limit : Budget n) : Bool :=
  match c.infer with
  | some b => decide (Fits b limit)
  | none => false

theorem Cost.check_iff : t.check a = true ↔ Use t a := by
  constructor
  · unfold check
    split
    · rename_i b h
      exact fun ok => (sound h).widen (of_decide_eq_true ok)
    · simp
  · intro h
    obtain ⟨b, hb, fb⟩ := h.principal
    simp [check, hb, fb]

/-- A fresh linear binder that is never used fails under every outer budget. -/
def Cost.invalid : Cost n := .bind .one .atom

theorem Cost.invalid_rejected (a : Budget n) : ¬ Use invalid a := by
  rw [← check_iff]
  exact Bool.false_ne_true

end Linea.Core
