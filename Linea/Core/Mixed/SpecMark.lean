import Linea.Core.Mixed.SpecBase
import Linea.Core.Mixed.LayerTypedAlign

/-! Specializing universe labels preserves response positions and the
comparison of two marked families. `aligned_map` needs no injectivity.
The carrier and forbidden slots are determined by binder positions. -/
namespace Linea.Core.Mixed.Spec
variable {d k : Nat} {b r : Bool} (f : Nat → Nat)

private theorem position_map {k : Nat} {x : Nat} {p : Fin (d+k) → Bool}
    {t : Term (d+k)} {z : Reply d b k} (ok : position b x p t = some z) :
    position b x p (t.levels f) = some (reply f z) := by
  cases t with
  | pi g a body =>
    rw [position] at ok
    split at ok <;> try contradiction
    rename_i fixed
    obtain ⟨tail, good, rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [Term.levels, position, Specialize.scope, ite_eq_left fixed, position_map good]
    rfl
  | var i =>
    cases b <;> rw [position] at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i hi
    cases ok
    rw [Term.levels, position, ite_eq_left hi]
    rfl
  | app g fn a =>
    rw [position.eq_def] at ok
    split at ok <;> try contradiction
    cases b <;> try contradiction
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i eq
    cases ok
    rename_i shape
    rw [shape, Term.levels, Term.levels, position, Specialize.scope, ite_eq_left eq]
    rfl
  | _ => rw [position] at ok <;> intros <;> contradiction
termination_by sizeOf t

private theorem fixedIndex_map (p : Fin (d+k) → Bool) (i : Index d r k) :
    fixedIndex p (Specialize.index f i) = fixedIndex p i := by
  cases i with
  | none => rfl
  | atTerm a => exact Specialize.scope f p a

private theorem markFields_map {x : Nat} {p : Fin (d+k) → Bool}
    {xs : Fields d r k} {ys : ResponseRow d r b k}
    (ok : markFields b x p xs = some ys) :
    markFields b x p (Specialize.fields f xs) = some (row f ys) := by
  induction xs generalizing x with
  | child => contradiction
  | result i =>
    rw [Specialize.fields, markFields, fixedIndex_map]
    rw [markFields] at ok
    split at ok <;> try contradiction
    rename_i eq
    cases ok
    rw [ite_eq_left eq]
    rfl
  | field g a rest ih =>
    rw [Specialize.fields, markFields, Specialize.scope]
    rw [markFields] at ok
    split at ok
    · rename_i eq
      obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp ok
      rw [ite_eq_left eq, ih ht]
      rfl
    · rename_i eq
      obtain ⟨z, hz, hrest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨tail, ht, hrow⟩ := Option.bind_eq_some_iff.mp hrest
      cases hrow
      rw [ite_eq_right eq, position_map f hz, ih ht]
      rfl

variable (zero : f 0 = 0)
include zero

-- Headers use level zero as a common placeholder for the two carrier sorts.
private theorem carrierSort_map {n : Nat} {a u : Term n} {l : Option Nat}
    (ok : carrierSort b l a = some u) :
    carrierSort b (l.map f) (a.levels f) = some (u.levels f) := by
  unfold carrierSort at ok
  split at ok <;> try contradiction
  all_goals
    split at ok <;> try contradiction
    rename_i eq
    cases ok
    cases l <;> simp only [Option.all, Bool.and_eq_true, Option.map_none, Option.map_some,
      Term.levels, carrierSort, zero] at eq ⊢
    · rw [ite_eq_left eq]
    · have same := Nat.eq_of_beq_eq_true eq.2
      rw [same, ite_eq_left ⟨eq.1, Nat.beq_refl _⟩]

private theorem markParameters_map {carrier : Nat} {ps : Parameters d k}
    {body : Term (d+k)} {z : Term d} {l : Option Nat}
    (ok : markParameters b carrier l ps body = some z) :
    markParameters b carrier (l.map f) (Specialize.params f ps) (body.levels f) =
      some (z.levels f) := by
  induction ps generalizing z with
  | nil => cases ok; rfl
  | @snoc k ps a ih =>
    rw [markParameters] at ok
    rw [Specialize.params, markParameters, Specialize.scope]
    split at ok
    · rename_i eq
      rw [ite_eq_left eq]
      obtain ⟨domain, hd, tail⟩ := Option.bind_eq_some_iff.mp ok
      exact Option.bind_eq_some_iff.mpr ⟨_, carrierSort_map f zero hd, ih tail⟩
    · rename_i eq
      rw [ite_eq_right eq]
      split at ok <;> try contradiction
      rename_i ha
      rw [ite_eq_left ha]
      exact ih (body := .pi .zero a body) ok

private theorem header_map {carrier : Nat} {D : Family d} {z : Term d} {l : Option Nat}
    (ok : header b carrier D l = some z) :
    header b carrier (Specialize.family f D) (l.map f) = some (z.levels f) := by
  obtain ⟨key, k, ps, idx, u, cs, elim, primary, more⟩ := D
  cases idx <;> simp [header, Specialize.family, guard, Specialize.scope] at ok ⊢
  · split at ok <;> try contradiction
    rename_i hx
    erw [ite_eq_left hx]
    have h := markParameters_map f zero (ps := ps) (b := b) (carrier := carrier)
      (body := .univ 0) ok
    rw [Term.levels, zero] at h
    exact h
  · rename_i i
    split at ok <;> try contradiction
    rename_i hx
    split at ok <;> try contradiction
    rename_i ha
    erw [ite_eq_left hx, ite_eq_left ha]
    have h := markParameters_map f zero (ps := ps) (b := b) (carrier := carrier)
      (body := .pi .zero i (.univ 0)) ok
    rw [Term.levels, Term.levels, zero] at h
    exact h

theorem mark_none {carrier : Nat} {key : Key d} {ps : Parameters d k}
    {u : Nat} {cs : List (Constructor d false k)} {elim : Key d}
    {primary : ElimMode} {more : List (Key d × ElimMode)}
    {c : Constructor d false k} {ys : ResponseRow d false b k}
    (ok : mark b carrier (Family.mk key k ps none u cs elim primary more) c = some ys) :
    mark b carrier (Specialize.family f (Family.mk key k ps none u cs elim primary more))
      (Specialize.ctor f c) = some (row f ys) := by
  obtain ⟨_, valid, fields⟩ := Option.bind_eq_some_iff.mp ok
  exact Option.bind_eq_some_iff.mpr ⟨_, header_map f zero valid, markFields_map f fields⟩

theorem mark_some {carrier : Nat} {key : Key d} {ps : Parameters d k}
    {i : Term (d+k)} {u : Nat} {cs : List (Constructor d true k)} {elim : Key d}
    {primary : ElimMode} {more : List (Key d × ElimMode)}
    {c : Constructor d true k} {ys : ResponseRow d true b k}
    (ok : mark b carrier (Family.mk key k ps (some i) u cs elim primary more) c = some ys) :
    mark b carrier (Specialize.family f (Family.mk key k ps (some i) u cs elim primary more))
      (Specialize.ctor f c) = some (row f ys) := by
  obtain ⟨_, valid, fields⟩ := Option.bind_eq_some_iff.mp ok
  exact Option.bind_eq_some_iff.mpr ⟨_, header_map f zero valid, markFields_map f fields⟩

private theorem all_marks {carrier : Nat} {D : Family d}
    (ok : ∀ c ∈ D.ctors, (mark b carrier D c).isSome = true) :
    ∀ c ∈ (Specialize.family f D).ctors, (mark b carrier (Specialize.family f D) c).isSome = true := by
  obtain ⟨_, _, _, i, _, _, _, _, _⟩ := D
  cases i <;> intro c hc <;> simp only [Specialize.family] at hc <;>
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc <;>
    obtain ⟨ys, hy⟩ := Option.isSome_iff_exists.mp (ok a ha)
  · exact Option.isSome_iff_exists.mpr ⟨_, mark_none f zero hy⟩
  · exact Option.isSome_iff_exists.mpr ⟨_, mark_some f zero hy⟩

-- The common result head in a row shape is also a level-zero placeholder.
private theorem shapes_map {S T : Family d} (arity : T.arity = S.arity)
    (same : Layer.shapes S S.ctors = (arity ▸ Layer.shapes T T.ctors : List (Term (d+S.arity))))
    (size : (Specialize.family f T).arity = (Specialize.family f S).arity) :
    Layer.shapes (Specialize.family f S) (Specialize.family f S).ctors =
      (size ▸ Layer.shapes (Specialize.family f T) (Specialize.family f T).ctors :
        List (Term (d+(Specialize.family f S).arity))) := by
  obtain ⟨_, _, _, i, _, _, _, _, _⟩ := S
  obtain ⟨_, _, _, j, _, _, _, _, _⟩ := T
  simp only at arity
  subst_vars
  have mapped := congrArg (List.map (Term.levels f)) same
  cases i <;> cases j <;>
    simp only [Layer.shapes, List.map_map, Function.comp_def, Specialize.family, Specialize.ctor,
      Specialize.body, Term.levels, zero] at mapped ⊢ <;> exact mapped

/-- The source and target keep their corresponding headers, marked fields
and ordered row shapes even if two distinct levels become equal. -/
theorem aligned_map {carrier v u : Nat} {S T : Family d}
    (ok : aligned b carrier S T v u = true) :
    aligned b carrier (Specialize.family f S) (Specialize.family f T) (f v) (f u) = true := by
  have arity (D : Family d) : (Specialize.family f D).arity = D.arity := by
    obtain ⟨_, _, _, i, _, _, _, _, _⟩ := D
    cases i <;> rfl
  unfold aligned at ok ⊢
  split at ok <;> try contradiction
  rename_i len
  split at ok <;> try contradiction
  rename_i x z hs ht
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨headers, sourceMarks⟩, targetMarks⟩, shapes⟩ := ok
  have size := (arity T).trans (len.trans (arity S).symm)
  have left := header_map f zero hs
  have right := header_map f zero ht
  rw [Option.map_some] at left right
  rw [dite_eq_left size, left, right]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨⟨congrArg (Term.levels f) headers, all_marks f zero sourceMarks⟩,
    all_marks f zero targetMarks⟩, shapes_map f zero len shapes size⟩

end Linea.Core.Mixed.Spec
