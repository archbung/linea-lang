import Linea.Core.Mixed.Mark
import Linea.Core.Growth

/-! Inserting new declarations ahead of the local telescope preserves
the classification of a response. See `mark_grow_none` and `mark_grow_some`
for the two possible return index shapes. -/
namespace Linea.Core
variable {d e k : Nat} {b r : Bool} (h : d ≤ e)

def Reply.grow {k} : Reply d b k → Reply e b k
  | .direct i => .direct (i.grow h)
  | .bind q a p => .bind q (a.grow h) (grow p)

def ResponseRow.grow {k} : ResponseRow d r b k → ResponseRow e r b k
  | .result i => .result (i.grow h)
  | .field q a xs => .field q (a.grow h) (grow xs)
  | .child q p xs => .child q (p.grow h) (grow xs)

namespace Mixed

private theorem scope_rename {n m} (ρ : Ren n m) {p : Fin n → Bool} {q : Fin m → Bool}
    (same : ∀ i, q (ρ i) = p i) (t : Term n) :
    Literal.inScope q (t.rename ρ) = Literal.inScope p t := by
  induction t generalizing m with
  | var => exact same _
  | univ => rfl
  | app _ _ _ ih jh => simp only [Term.rename, Literal.inScope, ih _ same, jh _ same]
  | pi _ _ _ ih jh | lam _ _ _ ih jh =>
    simp only [Term.rename, Literal.inScope, ih _ same]
    rw [jh _ (p := Slot.cons true p)]
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact same i

private def Agrees (p : Fin (d+k) → Bool) (q : Fin (e+k) → Bool) :=
  ∀ i, q (Ren.extend h i) = p i

private theorem fixed_agrees (carrier k : Nat) :
    Agrees h (k := k) (fixedSlot carrier k) (fixedSlot carrier k) := by
  intro i
  cases i using Slot.cases (d := d) (n := k) with
  | l i => simp only [fixedSlot, Ren.extend, Slot.split_loc]; rfl
  | g c =>
    rw [Ren.extend, Slot.split_decl]
    have newer (n : Nat) : (k + n + carrier + 1 == k) = false := by
      apply Bool.eq_false_iff.mpr
      intro eq
      have contra := Nat.eq_of_beq_eq_true eq
      omega
    simp only [fixedSlot, Slot.decl, bne, newer]

variable {p : Fin (d+k) → Bool} {q : Fin (e+k) → Bool}

private theorem Agrees.cons (same : Agrees h (k := k) p q) (x : Bool) :
    Agrees h (k := k+1) (Slot.cons x p) (Slot.cons x q) := by
  intro i
  rw [← Ren.lift_extend]
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact same i

private theorem Agrees.scope (same : Agrees h (k := k) p q) (t : Term (d+k)) :
    Literal.inScope q (t.grow h) = Literal.inScope p t :=
  scope_rename _ same t

private theorem fixedIndex_grow (same : Agrees h (k := k) p q) (i : Index d r k) :
    fixedIndex q (i.grow h) = fixedIndex p i := by
  cases i with
  | none => rfl
  | atTerm a => exact same.scope h a

private theorem local_val {i : Fin (d+k)} {x : Nat} (hx : x < k) (hi : i.val = x) :
    (Ren.extend (n := k) h i).val = x := by
  have eq : i = Slot.loc (d := d) (⟨x,hx⟩ : Fin k) := Fin.ext hi
  rw [eq, Ren.extend, Slot.split_loc]
  rfl

private theorem position_grow {k : Nat} {p : Fin (d+k) → Bool} {q : Fin (e+k) → Bool}
    {x : Nat} (hx : x < k) (same : Agrees h (k := k) p q) {t : Term (d+k)}
    {z : Reply d b k} (ok : position b x p t = some z) :
    position b x q (t.grow h) = some (z.grow h) := by
  cases t with
  | pi g a body =>
    rw [position] at ok
    split at ok <;> try contradiction
    rename_i fixed
    obtain ⟨tail, good, rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [Term.grow_pi, position, same.scope h, ite_eq_left fixed,
      position_grow (Nat.succ_lt_succ hx) (same.cons h true) good]
    rfl
  | var i =>
    cases b <;> rw [position] at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i hi
    cases ok
    rw [Term.grow, Term.rename, position, local_val h hx (Nat.eq_of_beq_eq_true hi)]
    rw [show (x == x) = true from Nat.beq_refl _]
    rfl
  | app g f a =>
    rw [position.eq_def] at ok
    split at ok <;> try contradiction
    cases b <;> try contradiction
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i eq
    rw [Bool.and_eq_true] at eq
    obtain ⟨hi, ha⟩ := eq
    cases ok
    rename_i shape
    rw [shape, Term.grow_app, Term.grow, Term.rename, position,
      local_val h hx (Nat.eq_of_beq_eq_true hi),
      same.scope h, ha]
    rw [show (x == x) = true from Nat.beq_refl _]
    rfl
  | _ => rw [position] at ok <;> intros <;> contradiction
termination_by sizeOf t

private theorem markFields_grow {x : Nat} (hx : x < k) (same : Agrees h (k := k) p q)
    {xs : Fields d r k} {ys : ResponseRow d r b k}
    (ok : markFields b x p xs = some ys) :
    markFields b x q (xs.grow h) = some (ys.grow h) := by
  induction xs generalizing x with
  | child => contradiction
  | result i =>
    rw [Fields.grow, markFields, fixedIndex_grow h same]
    rw [markFields] at ok
    split at ok <;> try contradiction
    rename_i eq
    cases ok
    rw [ite_eq_left eq]
    rfl
  | field g a rest ih =>
    rw [Fields.grow, markFields, same.scope h]
    rw [markFields] at ok
    split at ok
    · rename_i eq
      obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp ok
      rw [ite_eq_left eq, ih (Nat.succ_lt_succ hx) (same.cons h true) ht]
      rfl
    · rename_i eq
      obtain ⟨z, hz, hrest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨tail, ht, hrow⟩ := Option.bind_eq_some_iff.mp hrest
      cases hrow
      rw [ite_eq_right eq, position_grow h hx same hz,
        ih (Nat.succ_lt_succ hx) (same.cons h false) ht]
      rfl

private theorem carrierSort_grow {a u : Term (d+k)} (ok : carrierSort b none a = some u) :
    carrierSort b none (a.grow h) = some (u.grow h) := by
  unfold carrierSort at ok
  split at ok <;> try contradiction
  · split at ok <;> try contradiction
    rename_i eq
    cases ok
    simp only [Term.grow, Term.rename, carrierSort, ite_eq_left eq]
  · split at ok <;> try contradiction
    rename_i eq
    cases ok
    simp only [Term.grow, Term.rename, carrierSort, ite_eq_left eq]

private theorem markParameters_grow {carrier : Nat} {ps : Parameters d k}
    {body : Term (d+k)} {z : Term d} (ok : markParameters b carrier none ps body = some z) :
    markParameters b carrier none (ps.grow h) (body.grow h) = some (z.grow (n := 0) h) := by
  induction ps generalizing z with
  | nil => cases ok; rfl
  | @snoc k ps a ih =>
    rw [markParameters] at ok
    rw [Parameters.grow, markParameters, (fixed_agrees h carrier k).scope h]
    split at ok
    · rename_i eq
      rw [ite_eq_left eq]
      obtain ⟨domain, hd, tail⟩ := Option.bind_eq_some_iff.mp ok
      have moved := ih tail
      rw [Term.grow_pi] at moved
      exact Option.bind_eq_some_iff.mpr ⟨_, carrierSort_grow h hd, moved⟩
    · rename_i eq
      rw [ite_eq_right eq]
      split at ok <;> try contradiction
      rename_i ha
      rw [ite_eq_left ha]
      have moved := ih (body := .pi .zero a body) ok
      rw [Term.grow_pi] at moved
      exact moved

private theorem header_grow {carrier : Nat} {D : Family d} {z : Term d}
    (ok : header b carrier D none = some z) :
    carrier < D.arity ∧ header b carrier (D.grow h) none = some (z.grow (n := 0) h) := by
  obtain ⟨key, k, ps, idx, u, cs, elim, primary, more⟩ := D
  cases idx <;> simp [header, Family.grow, guard, (fixed_agrees h carrier k).scope h] at ok ⊢
  · split at ok <;> try contradiction
    rename_i hx
    erw [ite_eq_left hx]
    exact ⟨hx, markParameters_grow h (ps := ps) (b := b) (carrier := carrier) (body := .univ 0) ok⟩
  · rename_i i
    split at ok <;> try contradiction
    rename_i hx
    split at ok <;> try contradiction
    rename_i ha
    erw [ite_eq_left hx, ite_eq_left ha]
    have moved := markParameters_grow h (ps := ps) (b := b) (carrier := carrier) (body := .pi .zero i (.univ 0)) ok
    rw [Term.grow_pi] at moved
    exact ⟨hx, moved⟩

theorem mark_grow_none {carrier : Nat} {key : Key d} {ps : Parameters d k}
    {u : Nat} {cs : List (Constructor d false k)} {elim : Key d}
    {primary : ElimMode} {more : List (Key d × ElimMode)}
    {c : Constructor d false k} {row : ResponseRow d false b k}
    (ok : mark b carrier (Family.mk key k ps none u cs elim primary more) c = some row) :
    mark b carrier ((Family.mk key k ps none u cs elim primary more).grow h)
      (c.grow h) = some (row.grow h) := by
  obtain ⟨_, valid, fields⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨lt, moved⟩ := header_grow h valid
  have hx : k - 1 - carrier < k := by
    change carrier < k at lt
    omega
  exact Option.bind_eq_some_iff.mpr
    ⟨_, moved, markFields_grow h hx (fixed_agrees h carrier k) fields⟩

theorem mark_grow_some {carrier : Nat} {key : Key d} {ps : Parameters d k}
    {i : Term (d+k)} {u : Nat} {cs : List (Constructor d true k)} {elim : Key d}
    {primary : ElimMode} {more : List (Key d × ElimMode)}
    {c : Constructor d true k} {row : ResponseRow d true b k}
    (ok : mark b carrier (Family.mk key k ps (some i) u cs elim primary more) c = some row) :
    mark b carrier ((Family.mk key k ps (some i) u cs elim primary more).grow h)
      (c.grow h) = some (row.grow h) := by
  obtain ⟨_, valid, fields⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨lt, moved⟩ := header_grow h valid
  have hx : k - 1 - carrier < k := by
    change carrier < k at lt
    omega
  exact Option.bind_eq_some_iff.mpr
    ⟨_, moved, markFields_grow h hx (fixed_agrees h carrier k) fields⟩

end Mixed
end Linea.Core
