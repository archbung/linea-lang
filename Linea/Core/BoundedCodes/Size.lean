import Linea.Core.Admission

/-!
A model of finite data using size guards. The first universe in this
fragment ranges over predicates on naturals. It suffices for an erased
type field followed by a value of that type. There are no function
codes, denotations of general terms, or continuity assumptions here.
-/
namespace Linea.Core.BoundedCodes

inductive Value where
  | num (n : Nat)
  | type (A : Nat → Prop)
  | star
  | pair (x y : Value)
  | left (x : Value)
  | right (y : Value)

def Value.number : Value → Nat
  | .num n => n
  | _ => 0

def Value.count : Value → Nat
  | .pair (.num n) _ => n
  | _ => 0

/-- Store the size witness and the unique guard witness alongside the payload. -/
def box (k : Nat) (p : Value) := Value.pair (.num k) (.pair .star p)

/-- Only the type field costs level one. A guard stores the unique
witness `star` precisely when its condition holds. -/
inductive Code where
  | invalid
  | numbers
  | types
  | elements (a : Value)
  | guardCode (p : Prop)
  | sum (a b : Code)
  | sigma (a : Code) (b : Value → Code)

def Holds : Code → Value → Prop
  | .invalid, _ => False
  | .numbers, w => ∃ n, w = .num n
  | .types, w => ∃ A, w = .type A
  | .elements a, w => ∃ A n, a = .type A ∧ w = .num n ∧ A n
  | .guardCode p, w => p ∧ w = .star
  | .sum a b, w => (∃ x, Holds a x ∧ w = .left x) ∨ (∃ y, Holds b y ∧ w = .right y)
  | .sigma a b, w => ∃ x y, Holds a x ∧ Holds (b x) y ∧ w = .pair x y

/-- A dependent pair needs a small fiber only for actual members of its domain. -/
def Small (level : Nat) : Code → Prop
  | .invalid => False
  | .types => 1 ≤ level
  | .elements a => Holds .types a
  | .numbers | .guardCode _ => 0 ≤ level
  | .sum a b => Small level a ∧ Small level b
  | .sigma a b => Small level a ∧ ∀ x, Holds a x → Small level (b x)

open Code (numbers guardCode)

def guarded (p : Nat → Prop) (f : Nat → Code) :=
  Code.sigma numbers fun x => .sigma (guardCode (p x.number)) fun _ => f x.number

theorem guarded_small {l : Nat} {p : Nat → Prop} {f : Nat → Code}
    (h : ∀ m, p m → Small l (f m)) : Small l (guarded p f) := by
  refine ⟨Nat.zero_le _, fun x _ => ⟨Nat.zero_le _, fun _ hp => h _ hp.1⟩⟩

theorem guarded_iff (p : Nat → Prop) (f : Nat → Code) (w : Value) :
    Holds (guarded p f) w ↔ ∃ m y, p m ∧ Holds (f m) y ∧ w = box m y := by
  constructor
  · rintro ⟨_, _, ⟨m, rfl⟩, ⟨_, y, ⟨h, rfl⟩, hy, rfl⟩, rfl⟩
    exact ⟨m, y, h, hy, rfl⟩
  · rintro ⟨m, y, h, hy, rfl⟩
    exact ⟨_, _, ⟨m, rfl⟩, ⟨_, y, ⟨h, rfl⟩, hy, rfl⟩, rfl⟩

/-- One constructor layer at a proposed size and result index, given
a code for children at each index. -/
abbrev Layer := Nat → Nat → (Nat → Code) → Code

/-- Outside the strict size bound the recursive code is deliberately
ill-formed. No inhabitant of the guard can force such a fiber. -/
def payload (L : Layer) (k i : Nat) : Code :=
  L k i fun j => guarded (· < k) fun m =>
    if _h : m < k then payload L m j else .invalid
termination_by k

def children (L : Layer) (k j : Nat) :=
  guarded (· < k) fun m => if m < k then payload L m j else .invalid

def full (L : Layer) (i : Nat) :=
  guarded (fun _ => True) fun k => payload L k i

theorem full_iff (L : Layer) (i : Nat) (w : Value) :
    Holds (full L i) w ↔ ∃ k y, Holds (payload L k i) y ∧ w = box k y := by
  simp only [full, guarded_iff, true_and]

theorem payload_eq (L : Layer) (k i : Nat) :
    payload L k i = L k i (children L k) := by
  rw [payload]
  simp only [dite_eq_ite]
  rfl

/-- The child has exactly the same representation in the full family.
In particular, a later dependent field can use it unchanged. -/
theorem children_iff (L : Layer) (k j : Nat) (x : Value) :
    Holds (children L k j) x ↔ x.count < k ∧ Holds (full L j) x := by
  unfold children full
  rw [guarded_iff, guarded_iff]
  constructor
  · rintro ⟨m, y, h, hy, rfl⟩
    rw [ite_eq_left h] at hy
    exact ⟨h, m, y, trivial, hy, rfl⟩
  · rintro ⟨h, m, y, _, hy, rfl⟩
    refine ⟨m, y, h, ?_, rfl⟩
    rw [ite_eq_left (show m < k from h)]
    exact hy

def PreservesSmall (l : Nat) (L : Layer) :=
  ∀ k i C, (∀ j, Small l (C j)) → Small l (L k i C)

/-- The only premise concerns one nonrecursive layer. -/
theorem payload_small {l : Nat} {L : Layer} (h : PreservesSmall l L) (k i : Nat) :
    Small l (payload L k i) := by
  induction k using Nat.strongRecOn generalizing i with
  | ind k ih =>
    rw [payload_eq]
    apply h
    intro j
    apply guarded_small
    intro m hm
    rw [ite_eq_left hm]
    exact ih m hm j

theorem full_small {l : Nat} {L : Layer} (h : PreservesSmall l L) (i : Nat) :
    Small l (full L i) :=
  guarded_small fun k _ => payload_small h k i

end Linea.Core.BoundedCodes
