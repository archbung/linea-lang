import Linea.Core.Mixed.Dependencies
import Linea.Core.Parameters

/-! A common marked header determines the index domain. Instantiating
the two versions changes only the designated parameter, even if its
value happens to coincide with that of another argument. -/
namespace Linea.Core.Mixed.Layer
open Dispatch
variable {d k n a v u : Nat} {b : Bool} {D T : Family d}

private theorem marked_body {p q : Parameters d k} {x y : Term (d+k)} {z : Term d}
    (h : markParameters b a (some v) p x = some z)
    (j : markParameters b a (some u) q y = some z) : x = y := by
  induction p with
  | nil =>
    cases q
    cases h
    cases j
    rfl
  | snoc p A ih =>
    cases q
    rw [markParameters] at h j
    split at h
    · rename_i eq
      rw [ite_eq_left eq] at j
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, j⟩ := Option.bind_eq_some_iff.mp j
      exact (Term.pi.inj (ih h j)).2.2
    · rename_i eq
      rw [ite_eq_right eq] at j
      split at h <;> try contradiction
      split at j <;> try contradiction
      exact (Term.pi.inj (ih h j)).2.2

private theorem same_index {z : Term d} (e : T.arity = D.arity)
    (h : header b a D (some v) = some z) (j : header b a T (some u) = some z) :
    HEq T.index D.index := by
  obtain ⟨_, _, _, idx, _, _, _, _, _⟩ := D
  obtain ⟨_, _, _, jdx, _, _, _, _, _⟩ := T
  simp only at e
  subst_vars
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, j⟩ := Option.bind_eq_some_iff.mp j
  obtain ⟨_, _, j⟩ := Option.bind_eq_some_iff.mp j
  have eq := marked_body h j
  simp only at eq ⊢
  apply heq_of_eq
  cases idx <;> cases jdx <;> cases eq <;> rfl

def shapes (D : Family d) (cs : List D.Ctor) :=
  cs.map fun c => c.fields.ctor (.univ 0)

structure Match (a : Nat) (D T : Family d) : Prop where
  arity : T.arity = D.arity
  index : HEq T.index D.index
  bound : a < D.arity
  fixed : D.index.all (Literal.inScope (fixedSlot a D.arity)) = true
  rows : HEq (shapes D D.ctors) (shapes T T.ctors)

theorem matching (h : aligned b a D T v u = true) : Match a D T := by
  unfold aligned at h
  split at h <;> try contradiction
  rename_i len
  split at h <;> try contradiction
  rename_i x z hd ht
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have hz := h.1.1.1
  subst z
  refine ⟨len, same_index len hd ht, ?_, ?_, ?_⟩
  · unfold header at hd
    apply Decidable.byContradiction
    intro bad
    simp [guard, bad] at hd
    split at hd <;> contradiction
  · unfold header at hd
    apply Decidable.byContradiction
    intro bad
    simp [guard, bad] at hd
    split at hd <;> contradiction
  · cases D
    cases T
    simp only at len
    subst_vars
    exact heq_of_eq h.2

variable {L : Layer d k}

theorem actual_values (p : Parameters d a) (len : L.args.length + 1 = a)
    (s : Subst (d+k) (d+n)) (S : Term (d+n)) :
    uniform .zero (p.values (parameters a (L.actuals s S))) = L.actuals s S := by
  let xs := L.args.map fun x => x.subst s
  let ys := xs.take L.carrier ++ [S] ++ xs.drop L.carrier
  have hy : L.actuals s S = uniform .zero ys := by
    simp only [Layer.actuals, ys, xs, uniform, List.map_append, List.map_cons, List.map_nil,
      List.map_take, List.map_drop, List.map_map, Function.comp_def]
  have he : ys.length = a := by
    simp only [ys, xs, List.length_append, List.length_take, List.length_map, List.length_cons,
      List.length_nil, List.length_drop]
    omega
  rw [hy, ← show env a ys = parameters a (uniform .zero ys) from rfl, p.back _ he]

theorem head_actual (D : Family d) (key : Key d) (len : L.args.length + 1 = D.arity)
    (s : Subst (d+k) (d+n)) (S : Term (d+n)) :
    (D.head key).subst (parameters D.arity (L.actuals s S)) = applyArgs key.term (L.actuals s S) := by
  have h : Fixed (parameters D.arity (L.actuals s S)) := Subst.preserves_ofLocals _ _
  rw [D.head_sub key h, many, actual_values _ len]

theorem actual_pair (len : L.args.length + 1 = a) (bound : L.carrier < a)
    (s : Subst (d+k) (d+n)) (S R : Term (d+n)) :
    let p := parameters a (L.actuals s S)
    let q := parameters a (L.actuals s R)
    (∀ i, fixedSlot L.carrier a i = true → p i = q i) ∧
    (∀ i : Fin (d+a), i.val = a - 1 - L.carrier → p i = S ∧ q i = R) := by
  let xs := L.args.map fun x => (Grade.zero, x.subst s)
  have le : (xs.take L.carrier).length = L.carrier := by
    rw [List.length_take, show xs.length = L.args.length from List.length_map _, Nat.min_eq_left (by omega)]
  have get (x : Term (d+n)) (i : Fin a) (hi : i.val = a - 1 - L.carrier) :
      parameters a (L.actuals s x) (Slot.loc i) = x := by
    simp only [parameters, Subst.ofLocals_loc, arg]
    change (((xs.take L.carrier ++ [(.zero,x)] ++ xs.drop L.carrier)[a - 1 - i.val]?).map _).getD _ = _
    rw [List.append_assoc, List.getElem?_append_right (by omega), show a - 1 - i.val -
      (xs.take L.carrier).length = 0 by omega]
    rfl
  constructor
  · intro i hi
    cases i using Slot.cases (d := d) (n := a) with
    | g j => simp only [parameters, Subst.ofLocals, Slot.split_decl]
    | l j =>
      simp only [parameters, Subst.ofLocals_loc]
      simp only [arg, Layer.actuals, List.append_assoc, List.singleton_append]
      have ne : j.val + L.carrier + 1 ≠ a := by
        intro eq
        change (j.val + L.carrier + 1 != a) = true at hi
        change (!(j.val + L.carrier + 1 == a)) = true at hi
        rw [eq, show (a == a) = true from Nat.beq_refl a] at hi
        contradiction
      rcases Nat.lt_or_ge (a - 1 - j.val) L.carrier with z | z
      · rw [List.getElem?_append_left (by change _ < (xs.take _).length; omega),
          List.getElem?_append_left (by change _ < (xs.take _).length; omega)]
      · rw [List.getElem?_append_right (by change (xs.take _).length ≤ _; omega),
          List.getElem?_append_right (by change (xs.take _).length ≤ _; omega)]
        simp only [List.length_take, List.length_map]
        generalize h : a - 1 - j.val - min L.carrier L.args.length = m
        cases m with
        | zero => exfalso; omega
        | succ m => rfl
  · intro i hi
    cases i using Slot.cases (d := d) (n := a) with
    | g j => simp only [Slot.decl] at hi; exfalso; omega
    | l j => exact ⟨get S j hi, get R j hi⟩

end Linea.Core.Mixed.Layer
