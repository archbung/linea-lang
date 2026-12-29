import Linea.Core

/-! Build a permutation proof for each literal word of keys. Payloads
are distinct variables in the source, even when their keys coincide. -/
namespace Tests.Sorting

abbrev Row := Bool × Nat
abbrev Rows := List Row

def block (b : Bool) (xs : Rows) := xs.filter fun r => r.1 == b
def ordered (xs : Rows) := block false xs ++ block true xs

/-- The four rules the internal proof may use. Both subproofs of a
composition have to meet at precisely the same intermediate list. -/
inductive Route : Rows → Rows → Type where
  | nil : Route [] []
  | keep (x : Row) : Route l r → Route (x::l) (x::r)
  | swap (x y : Row) (t : Rows) : Route (x::y::t) (y::x::t)
  | trans : Route l m → Route m r → Route l r

theorem Route.permutation (p : Route l r) : l.Perm r := by
  induction p with
  | nil => exact .nil
  | keep x _ h => exact .cons x h
  | swap => exact .swap _ _ _
  | trans _ _ h k => exact h.trans k

def identity : (xs : Rows) → Route xs xs
  | [] => .nil
  | y::ys => .keep y (identity ys)

-- Move the leading On just past the Off block, preserving all ties.
def move (x : Row) (r : Rows) : (l : Rows) → Route (x::(l ++ r)) (l ++ x::r)
  | [] => .keep x (identity r)
  | y::ys => .trans (.swap x y (ys ++ r)) (.keep y (move x r ys))

def route : (xs : Rows) → Route xs (ordered xs)
  | [] => .nil
  | (false,x)::xs => .keep (false,x) (route xs)
  | (true,x)::xs => .trans (.keep (true,x) (route xs))
      (move (true,x) (block true xs) (block false xs))

theorem correct (xs : Rows) :
    (ordered xs).Pairwise (fun a b => a.1.toNat ≤ b.1.toNat) ∧
    xs.Perm (ordered xs) ∧ ∀ b, block b (ordered xs) = block b xs := by
  have key (b) (x) (h : x ∈ block b xs) : x.1 = b :=
    beq_iff_eq.mp (List.mem_filter.mp h).2
  have same (b) : (block b xs).Pairwise (fun a b => a.1.toNat ≤ b.1.toNat) := by
    suffices ∀ ys : Rows, (∀ x ∈ ys, x.1 = b) →
        ys.Pairwise (fun a b => a.1.toNat ≤ b.1.toNat) from this _ (key b)
    intro ys
    induction ys with
    | nil => exact fun _ => .nil
    | cons y ys ih =>
      intro k
      refine .cons (fun z hz => ?_) (ih fun z hz => k z (.tail _ hz))
      rw [k y (.head _), k z (.tail _ hz)]
      exact Nat.le_refl _
  refine ⟨List.pairwise_append.mpr ⟨same false,same true,?_⟩, (route xs).permutation, ?_⟩
  · intro x hx y hy
    rw [key false x hx, key true y hy]
    decide
  · intro b
    have filter (c : Bool) : block b (block c xs) = if c = b then block c xs else [] := by
      clear key same
      induction xs with
      | nil => cases c <;> cases b <;> rfl
      | cons x xs ih =>
        obtain ⟨k,i⟩ := x
        unfold block at *
        cases k <;> cases c <;> cases b <;> first | exact ih | exact congrArg (List.cons _) ih
    unfold ordered
    change List.filter _ (_ ++ _) = _
    rw [List.filter_append]
    change block b (block false xs) ++ block b (block true xs) = _
    rw [filter,filter]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, List.append_nil, List.nil_append]

-- Insertion continues with the larger record. Ties keep the left one.
def push (x : Row) : Rows → Rows
  | [] => [x]
  | y :: ys => if x.1 && !y.1 then y :: push x ys else x :: push y ys

private theorem unchanged (x : Row) (ys : Rows)
    (h : (x::ys).Pairwise (fun a b => a.1.toNat ≤ b.1.toNat)) :
    push x ys = x::ys := by
  induction ys generalizing x with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨p,k⟩ := List.pairwise_cons.mp h
    have le := p y (.head _)
    have e : (x.1 && !y.1) = false := by
      cases hx : x.1 <;> cases hy : y.1 <;> try rfl
      rw [hx,hy] at le
      contradiction
    simp only [push,e, Bool.false_eq_true, ↓reduceIte, ih y k]

theorem insertOrdered (x : Row) (xs : Rows) :
    push x (ordered xs) = ordered (x :: xs) := by
  obtain ⟨b,i⟩ := x
  cases b with
  | false =>
    apply unchanged
    exact (correct ((false,i)::xs)).1
  | true =>
    change push (true,i) (block false xs ++ block true xs) =
      block false xs ++ (true,i) :: block true xs
    have sorted := (List.pairwise_append.mp (correct ((true,i)::xs)).1).2.1
    suffices ∀ ys : Rows, (∀ y ∈ ys, y.1 = false) →
        push (true,i) (ys ++ block true xs) = ys ++ (true,i) :: block true xs by
      exact this _ (fun _ h => beq_iff_eq.mp (List.mem_filter.mp h).2)
    intro ys
    induction ys with
    | nil => exact fun _ => unchanged _ _ sorted
    | cons y ys ih =>
      intro h
      simp only [List.cons_append, push, h y (.head _)]
      exact congrArg (List.cons _) (ih fun z hz => h z (.tail _ hz))

end Tests.Sorting
