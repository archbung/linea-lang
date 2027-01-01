import Linea.Core.Substitution

/-! A graded row has two kinds of indices. A result selects the row's
return type. A position selects a successor, possibly after replies.
Use DataRow for direct children and ResponseRow for the general case. -/
namespace Linea.Core

inductive Index (d : Nat) : Bool → Nat → Type where
  | none : Index d false k
  | atTerm : Term (d+k) → Index d true k

/-- A reply binder scopes over later replies and the successor index
only. The grade of the stored continuation lives on Row.child. -/
inductive Reply (d : Nat) (indexed : Bool) : Nat → Type where
  | direct : Index d indexed k → Reply d indexed k
  | bind : Grade → Term (d+k) → Reply d indexed (k+1) → Reply d indexed k

/-- Every field, including a position at grade zero, adds exactly one
slot to the raw suffix. Which slots may be used is a separate check. -/
inductive Row (d : Nat) (returned : Bool) (pos : Nat → Type) : Nat → Type where
  | result : Index d returned k → Row d returned pos k
  | field : Grade → Term (d+k) → Row d returned pos (k+1) → Row d returned pos k
  | child : Grade → pos k → Row d returned pos (k+1) → Row d returned pos k

abbrev DataRow (d : Nat) (b : Bool) := Row d b (Index d b)
abbrev ResponseRow (d : Nat) (b c : Bool) := Row d b (Reply d c)

variable {d e k m : Nat} {b c : Bool} {pos dst : Nat → Type}

def Index.mapTerm (f : Term (d+k) → Term (e+m)) : Index d b k → Index e b m
  | .none => .none
  | .atTerm i => .atTerm (f i)

/-- A change of scope supplies an action on terms and a lift for
one new binder. The state can carry a simultaneous substitution. -/
structure ScopeMap (d e : Nat) (state : Nat → Nat → Type) where
  term : ∀ {i j}, state i j → Term (d+i) → Term (e+j)
  lift : ∀ {i j}, state i j → state (i+1) (j+1)

variable {state : Nat → Nat → Type}

def Reply.map (f : ScopeMap d e state) {k m} (s : state k m) :
    Reply d c k → Reply e c m
  | .direct i => .direct (i.mapTerm (f.term s))
  | .bind q a more => .bind q (f.term s a) (map f (f.lift s) more)

/-- The continuation receives s. The suffix receives a single lift,
independently of the number of binders inside the continuation. -/
def Row.map (f : ScopeMap d e state)
    (onPos : ∀ {i j}, state i j → pos i → dst j) {k m} (s : state k m) :
    Row d b pos k → Row e b dst m
  | .result i => .result (i.mapTerm (f.term s))
  | .field q a xs => .field q (f.term s a) (map f onPos (f.lift s) xs)
  | .child q p xs => .child q (onPos s p) (map f onPos (f.lift s) xs)

abbrev RowSubst (d k m : Nat) := Subst (d+k) (d+m)

def ScopeMap.substitution (d : Nat) : ScopeMap d d (RowSubst d) where
  term s a := a.subst s
  lift s := Subst.lift s

def Index.subst (s : RowSubst d k m) (i : Index d b k) : Index d b m :=
  i.mapTerm (fun t => t.subst s)

def Reply.subst (s : RowSubst d k m) (p : Reply d c k) : Reply d c m :=
  p.map (.substitution d) s

def Row.subst (onPos : ∀ {i j}, RowSubst d i j → pos i → pos j)
    (s : RowSubst d k m) (xs : Row d b pos k) : Row d b pos m :=
  xs.map (.substitution d) onPos s

def DataRow.toResponse {k} : DataRow d b k → ResponseRow d b b k
  | .result i => .result i
  | .field q a xs => .field q a (toResponse xs)
  | .child q i xs => .child q (.direct i) (toResponse xs)

/-- The inductive view accepts direct positions only. Erasure never
turns a delayed position into a direct one. -/
def ResponseRow.toData {k} : ResponseRow d b b k → Option (DataRow d b k)
  | .result i => some (.result i)
  | .field q a xs => (toData xs).map (.field q a)
  | .child q (.direct i) xs => (toData xs).map (.child q i)
  | .child _ (.bind ..) _ => none

theorem DataRow.roundtrip (xs : DataRow d b k) :
    xs.toResponse.toData = some xs := by
  induction xs <;> simp only [toResponse, ResponseRow.toData, *, Option.map_some]

theorem ResponseRow.toData_iff (xs : ResponseRow d b b k) (ys : DataRow d b k) :
    xs.toData = some ys ↔ xs = ys.toResponse := by
  refine ⟨?_,fun h => h.symm ▸ ys.roundtrip⟩
  induction xs with
  | result i => intro h; cases h; rfl
  | field q a xs ih =>
    simp only [toData, Option.map_eq_some_iff]
    rintro ⟨z,h,rfl⟩
    rw [ih _ h]; rfl
  | child q p xs ih =>
    cases p with
    | bind => intro h; contradiction
    | direct i =>
      simp only [toData, Option.map_eq_some_iff]
      rintro ⟨z,h,rfl⟩
      rw [ih _ h]; rfl

/-- A scope change cannot reclassify a field or change its grade. -/
def Row.labels {k} : Row d b pos k → List (Bool × Grade)
  | .result _ => []
  | .field q _ xs => (false, q) :: labels xs
  | .child q _ xs => (true, q) :: labels xs

theorem Row.labels_map (f : ScopeMap d e state)
    (onPos : ∀ {i j}, state i j → pos i → dst j)
    (s : state k m) (xs : Row d b pos k) :
    (xs.map f onPos s).labels = xs.labels := by
  induction xs generalizing m <;> simp only [map, labels, *]

/-- Lifting the substitution under a child binds the child once in
both views. The direct position introduces no extra reply binder. -/
theorem DataRow.toResponse_subst (s : RowSubst d k m) (xs : DataRow d b k) :
    toResponse (Row.subst Index.subst s xs) = Row.subst Reply.subst s xs.toResponse := by
  unfold Row.subst
  induction xs generalizing m with
  | result => rfl
  | field q a xs ih => simp only [toResponse, Row.map, ih]
  | child q i xs ih =>
    simp only [toResponse, Row.map, ih]
    rfl

end Linea.Core
