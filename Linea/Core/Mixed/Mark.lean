import Linea.Core.Mixed.Declaration

/-! Recover response positions from the original data parameters.
`mark` classifies a constructor. `aligned` checks the two specializations
before the mapper inserts either carrier. -/
namespace Linea.Core.Mixed

variable {d k : Nat} {r : Bool}

/-- A parameter counts from the left. Its index counts from the right.
Before the parameter enters scope the equality has no solution. -/
def fixedSlot (carrier k : Nat) (i : Fin (d+k)) : Bool :=
  i.val + carrier + 1 != k

def fixedIndex (ok : Fin (d+k) → Bool) : Index d r k → Bool
  | .none => true
  | .atTerm i => Literal.inScope ok i

/-- Every domain and the final index must be fixed. Reply variables
remain available to subsequent domains and the index. -/
def position (b : Bool) {k : Nat} (x : Nat) (ok : Fin (d+k) → Bool)
    (t : Term (d+k)) : Option (Reply d b k) :=
  match t with
  | .pi q a body =>
    if Literal.inScope ok a then
      (position b (k := k+1) (x+1) (Slot.cons true ok) body).map (.bind q a)
    else none
  | .var i =>
    match b with
    | false => if i.val == x then some (.direct .none) else none
    | true => none
  | .app .zero (.var i) j =>
    match b with
    | true => if i.val == x && Literal.inScope ok j then some (.direct (.atTerm j)) else none
    | false => none
  | _ => none
termination_by sizeOf t

/-- A marked field adds one forbidden slot to the suffix, regardless
of its grade or how many replies occur inside it. -/
def markFields (b : Bool) {k : Nat} (x : Nat) (ok : Fin (d+k) → Bool) :
    Fields d r k → Option (ResponseRow d r b k)
  | .child .. => none
  | .result i => if fixedIndex ok i then some (.result i) else none
  | .field q a rest =>
    if Literal.inScope ok a then
      (markFields b (k := k+1) (x+1) (Slot.cons true ok) rest).map (.field q a)
    else do
      let p ← position b x ok a
      let tail ← markFields b (k := k+1) (x+1) (Slot.cons false ok) rest
      return .child q p tail

/-- Validate the carrier sort, retaining the indexed domain verbatim.
Normalize just its universe for the source/target comparison. -/
def carrierSort {n : Nat} (b : Bool) (level : Option Nat) : Term n → Option (Term n)
  | .univ l => if !b && level.all (· == l) then some (.univ 0) else none
  | .pi .zero a (.univ l) =>
    if b && level.all (· == l) then some (.pi .zero a (.univ 0)) else none
  | _ => none

def markParameters (b : Bool) (carrier : Nat) (level : Option Nat) {k : Nat} :
    Parameters d k → Term (d+k) → Option (Term d)
  | .nil, body => some body
  | @Parameters.snoc _ i ps a, body => do
    let domain ← if carrier == i then carrierSort b level a
      else if Literal.inScope (fixedSlot carrier i) a then some a else none
    markParameters b carrier level ps (.pi .zero domain body)

def header (b : Bool) (carrier : Nat) (D : Family d) (level : Option Nat) :
    Option (Term d) := do
  guard (carrier < D.arity)
  guard (D.index.all (Literal.inScope (fixedSlot carrier D.arity)))
  markParameters b carrier level D.params (match D.index with
    | none => .univ 0
    | some a => .pi .zero a (.univ 0))

def mark (b : Bool) (carrier : Nat) (D : Family d) (c : D.Ctor) :
    Option (ResponseRow d D.index.isSome b D.arity) := do
  let _ ← header b carrier D none
  markFields b (D.arity - 1 - carrier) (fixedSlot carrier D.arity) c.fields

/-- For nonrecursive rows, the constructor telescope with a common
result head records every field type and grade, then the result index.
Comparing in list order pairs constructor roles by declaration ordinal.
The caller checks origin and the concrete allocation separately. -/
private def rows (D : Family d) : List (Term (d+D.arity)) :=
  D.ctors.map fun c => c.fields.ctor (.univ 0)

def aligned (b : Bool) (carrier : Nat) (S T : Family d) (v u : Nat) : Bool :=
  if h : T.arity = S.arity then
    match header b carrier S (some v), header b carrier T (some u) with
    | some a, some z =>
      a == z && S.ctors.all (fun c => (mark b carrier S c).isSome) &&
      T.ctors.all (fun c => (mark b carrier T c).isSome) &&
      decide (rows S = (h ▸ rows T : List (Term (d+S.arity))))
    | _, _ => false
  else false

private theorem markFields_grades {b : Bool} {x : Nat} {ok : Fin (d+k) → Bool}
    {xs : Fields d r k} {ys : ResponseRow d r b k}
    (h : markFields b x ok xs = some ys) :
    ys.labels.map Prod.snd = xs.labels.map Prod.snd := by
  induction xs generalizing x with
  | child => contradiction
  | result =>
    rw [markFields] at h
    split at h <;> cases h
    rfl
  | field q a rest ih =>
    rw [markFields] at h
    split at h
    · obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [Row.labels, List.map_cons, ih ht]
    · obtain ⟨p, _, hp⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tail, ht, hrow⟩ := Option.bind_eq_some_iff.mp hp
      cases hrow
      simp only [Row.labels, List.map_cons, ih ht]

/-- Marking preserves the outer grades in order, including erased fields.
Grades inside a delayed position stay in its own reply telescope. -/
theorem mark_grades {b : Bool} {carrier : Nat} {D : Family d} {c : D.Ctor}
    {ys : ResponseRow d D.index.isSome b D.arity}
    (h : mark b carrier D c = some ys) :
    ys.labels.map Prod.snd = c.fields.labels.map Prod.snd := by
  obtain ⟨_, _, hfields⟩ := Option.bind_eq_some_iff.mp h
  exact markFields_grades hfields

/-- Alignment checks every constructor on each side independently. -/
theorem aligned_marks {b : Bool} {carrier v u : Nat} {S T : Family d}
    (h : aligned b carrier S T v u = true) :
    (∀ c ∈ S.ctors, (mark b carrier S c).isSome = true) ∧
    (∀ c ∈ T.ctors, (mark b carrier T c).isSome = true) := by
  unfold aligned at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1.1.2, h.1.2⟩

theorem aligned_length {b : Bool} {carrier v u : Nat} {S T : Family d}
    (h : aligned b carrier S T v u = true) : S.ctors.length = T.ctors.length := by
  unfold aligned at h
  split at h
  · rename_i arity
    split at h <;> try contradiction
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have e := congrArg List.length h.2
    cases S
    cases T
    simp only at arity
    subst_vars
    simpa only [rows, List.length_map] using e
  · contradiction

end Linea.Core.Mixed
