import Linea.Core.BoundedCodes.Fields

/-! An indexed family in U₁ with a direct child and an ordinary field
whose type comes from before that child. Admission checks the actual
generated table. The code interpretation below covers this family's data,
without interpreting its eliminator or arbitrary Core terms. -/
namespace Linea.Core.BoundedCodes.Tower

private def nat : Family 8 where
  key := ⟨0, 0⟩
  arity := 0
  params := .nil
  index := none
  universeLevel := 0
  ctors := [⟨⟨1, 1⟩, .result .none⟩, ⟨⟨2, 2⟩, .child .one .none (.result .none)⟩]
  elim := ⟨3, 3⟩

/-- Leaf has index zero. Step takes n, A : U₀, a child at n and x : A.
Its result index is Succ n. -/
def family (l : Nat) : Family 8 where
  key := ⟨4, 4⟩
  arity := 0
  params := .nil
  index := some (.var (Slot.decl (n := 0) 0))
  universeLevel := l
  ctors := [
    ⟨⟨5, 5⟩, .result (.atTerm (.var (Slot.decl (n := 0) 1)))⟩,
    ⟨⟨6, 6⟩, .field .zero (.var (Slot.decl (n := 0) 0))
      (.field .zero (.univ 0)
        (.child .one (.atTerm (.var 1))
          (.field .one (.var 1)
            (.result (.atTerm (.app .one (.var (Slot.decl (n := 4) 2)) (.var 3)))))))⟩]
  elim := ⟨7, 7⟩

def table (l : Nat) : Families 8 := [nat, family l]

theorem admitted : (table 1).admit = true := by decide +kernel

/-- Lowering the family level still loads, but the erased A field is too large. -/
theorem too_low : (table 0).load = true ∧ (family 0).small (table 0).types = false ∧
    (table 0).admit = false := by decide +kernel

open Code (types elements numbers)

/-- Read the annotations used in this table. Level 0 names Nat,
1 names Zero and 2 names Succ. Other index expressions default to
zero and have no interpretation theorem. -/
def reader : Reader 8 where
  domain {_} t e :=
    match t with
    | .univ 0 => types
    | .var i => Slot.split (fun j => elements (e j))
        (fun c : Fin 8 => if c.val = 0 then numbers else .invalid) i
    | _ => .invalid
  index {n} j e :=
    match j with
    | .atTerm (.var i) => Slot.split (fun j => (e j).number) (fun _ : Fin 8 => 0) i
    | .atTerm (.app .one (.var f) (.var i)) =>
      if f = Slot.decl (n := n) (2 : Fin 8) then
        Slot.split (fun j => (e j).number + 1) (fun _ : Fin 8 => 0) i
      else 0
    | _ => 0

def layer : Layer := constructors reader Fin.elim0 (family 1).ctors
def code := full layer

theorem small (i : Nat) : Small 1 (code i) := by
  apply full_small
  apply constructors_small
  intro C _ c hc
  simp only [family, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact True.intro
  · exact ⟨Nat.zero_le _, fun _ _ => ⟨Nat.le_refl _, fun _ ha _ _ =>
      ⟨ha, fun _ _ => True.intro⟩⟩⟩

theorem not_small_zero (i : Nat) : ¬ Small 0 (code i) := by
  intro h
  have p : Small 0 (payload layer 1 i) :=
    (h.2 (.num 1) ⟨1, rfl⟩).2 .star ⟨trivial, rfl⟩
  rw [payload_eq] at p
  have bad : 1 ≤ 0 := (p.2.1.2 (.num 0) ⟨0, rfl⟩).1
  exact Nat.not_succ_le_zero 0 bad

def leaf := box 1 (.left .star)

def branch (n : Nat) (A : Nat → Prop) (t : Value) (x : Nat) :=
  Value.right (.left (.pair (.num n) (.pair (.type A) (.pair t (.pair (.num x) .star)))))

def step (n : Nat) (A : Nat → Prop) (t : Value) (x : Nat) :=
  box (1 + t.count) (branch n A t x)

/-- Independent description of the intended values, with explicit type
membership for x. It makes no reference to code membership or size bounds. -/
inductive Member : Nat → Value → Prop where
  | leaf : Member 0 leaf
  | step {n : Nat} {A : Nat → Prop} {t : Value} {x : Nat} :
      Member n t → A x → Member (n+1) (step n A t x)

private theorem read_payload (k i : Nat) (w : Value) :
    Holds (payload layer k i) w ↔
      (i = 0 ∧ k = 1 ∧ w = .left .star) ∨
      ∃ n A t x, i = n+1 ∧ k = 1 + t.count ∧ Holds (code n) t ∧ A x ∧
        w = branch n A t x := by
  rw [payload_eq]
  constructor
  · rintro (⟨_, ⟨⟨hi, hk⟩, rfl⟩, rfl⟩ | ⟨_, h, rfl⟩)
    · exact .inl ⟨hi, hk, rfl⟩
    rcases h with ⟨_, h, rfl⟩ | ⟨_, ⟨h, _⟩, _⟩
    · rcases h with ⟨_, _, ⟨n, rfl⟩, h, rfl⟩
      rcases h with ⟨_, _, ⟨A, rfl⟩, h, rfl⟩
      rcases h with ⟨t, _, ht, h, rfl⟩
      rcases h with ⟨_, _, ⟨_, x, ha, rfl, hx⟩, ⟨⟨hi, hk⟩, rfl⟩, rfl⟩
      change Value.type A = _ at ha
      cases ha
      exact .inr ⟨n, A, t, x, hi, hk, ((children_iff layer k n t).mp ht).2, hx, rfl⟩
    · exact False.elim h
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨n, A, t, x, rfl, rfl, ht, hx, rfl⟩)
    · exact .inl ⟨_, ⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
    have child := (children_iff layer (1 + t.count) n t).mpr ⟨by omega, ht⟩
    exact .inr ⟨_, .inl ⟨_,
      ⟨_, _, ⟨n, rfl⟩, ⟨_, _, ⟨A, rfl⟩, ⟨t, _, child,
        ⟨_, _, ⟨A, x, rfl, rfl, hx⟩, ⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩

/-- Decoding is exact in both directions, including the result index,
all fields, and the stored node count of every subtree. -/
theorem decode (i : Nat) (w : Value) : Holds (code i) w ↔ Member i w := by
  constructor
  · induction i generalizing w with
    | zero =>
      intro h
      obtain ⟨k, p, hp, rfl⟩ := (full_iff layer _ w).mp h
      rcases (read_payload k 0 p).mp hp with ⟨_, rfl, rfl⟩ | ⟨_, _, _, _, h, _⟩
      · exact .leaf
      · contradiction
    | succ i ih =>
      intro h
      obtain ⟨k, p, hp, rfl⟩ := (full_iff layer _ w).mp h
      rcases (read_payload k (i+1) p).mp hp with ⟨h, _⟩ | ⟨n, A, t, x, hi, rfl, ht, hx, rfl⟩
      · contradiction
      · cases hi
        exact .step (ih t ht) hx
  · intro h
    induction h with
    | leaf =>
      exact (full_iff layer 0 leaf).mpr
        ⟨1, .left .star, (read_payload 1 0 _).mpr (.inl ⟨rfl, rfl, rfl⟩), rfl⟩
    | @step n A t x _ hx ih =>
      exact (full_iff layer (n+1) _).mpr ⟨1 + t.count, branch n A t x,
        (read_payload (1 + t.count) (n+1) _).mpr (.inr ⟨n, A, t, x, rfl, rfl, ih, hx, rfl⟩), rfl⟩

/-- Every index admits a value with exactly one more node than its index. -/
theorem inhabited (i : Nat) : ∃ w, Holds (code i) w ∧ w.count = i+1 := by
  induction i with
  | zero => exact ⟨leaf, (decode 0 leaf).mpr .leaf, rfl⟩
  | succ i ih =>
    obtain ⟨t, ht, hc⟩ := ih
    refine ⟨step i (· = i) t i, (decode (i+1) _).mpr (.step ((decode i t).mp ht) rfl), ?_⟩
    change 1 + t.count = i + 1 + 1
    omega

end Linea.Core.BoundedCodes.Tower
