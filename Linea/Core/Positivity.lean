import Linea.Core.Admission

/-! Syntactic strict positivity on the generated types. Parameter
applications use local variables. The possible index and every ordinary
domain may refer only to locals and earlier families. -/
namespace Linea.Core
variable {d : Nat}

/-- The head before the optional index. -/
inductive Uniform (f : Fin d) : {n : Nat} → Term (d+n) → Prop where
  | head : Uniform f (n := n) (.var (Slot.decl f))
  | param {n} {t : Term (d+n)} (i : Fin n) :
      Uniform f t → Uniform f (.app .zero t (.var (Slot.loc i)))

inductive Direct (f : Fin d) : {n : Nat} → Term (d+n) → Prop where
  | plain : Uniform f t → Direct f t
  | indexed : Uniform f t → Literal.inScope (earlier f) i = true →
      Direct f (.app .zero t i)

inductive Positive (f : Fin d) : {n : Nat} → Term (d+n) → Prop where
  | result : Direct f t → Positive f t
  | binder {n} {a : Term (d+n)} {t : Term (d+(n+1))} {q} :
      (Literal.inScope (earlier f) a = true ∨ Direct f a) →
      Positive f (n := n+1) t → Positive f (.pi q a t)

variable {n k : Nat} {b : Bool} {f : Fin d}

theorem Uniform.weaken {t : Term (d+n)} (h : Uniform f t) :
    Uniform f (n := n+1) t.weaken := by
  induction h with
  | head =>
    unfold Term.weaken
    rw [Term.rename, ← Slot.decl_succ]
    exact .head
  | param i _ ih => exact .param i.succ ih

theorem Uniform.params (p : Parameters d k) (s : Fin k → Fin n) :
    Uniform f (n := n) (p.applyTo (.var (Slot.decl f)) (fun i => .var (Slot.loc (s i)))) := by
  induction p with
  | nil => exact .head
  | snoc p _ ih => exact .param (s 0) (ih (fun i => s i.succ))

theorem Index.direct {t : Term (d+n)} (u : Uniform f t) (i : Index d b n)
    (h : i.before f = true) : Direct f (i.applyTo t Term.var) := by
  cases i with
  | none => exact .plain u
  | atTerm i =>
    rw [Index.applyTo, Term.subst_var]
    exact .indexed u h

theorem Fields.positive (fs : Fields d b k) (h : fs.before f = true)
    {t : Term (d+k)} (u : Uniform f t) : Positive f (fs.ctor t) := by
  induction fs with
  | result i => exact .result (i.direct u h)
  | field _ _ _ ih =>
    rw [before, Bool.and_eq_true] at h
    exact .binder (.inl h.1) (ih h.2 u.weaken)
  | child _ i _ ih =>
    rw [before, Bool.and_eq_true] at h
    exact .binder (.inr (i.direct u h.1)) (ih h.2 u.weaken)

theorem Parameters.positive (p : Parameters d k) (ok : p.before f = true)
    {t : Term (d+k)} (h : Positive f t) : Positive f (n := 0) (p.bind t) := by
  induction p with
  | nil => exact h
  | snoc _ _ ih =>
    rw [before, Bool.and_eq_true] at ok
    exact ih ok.1 (.binder (.inl ok.2) h)

theorem Families.positive {ds : Families d} (h : ds.admit = true)
    {D : Family d} (hd : D ∈ ds) {c : D.Ctor} (hc : c ∈ D.ctors) :
    Positive D.key.level (n := 0) (D.constructorType c) := by
  have ok := (constraints h hd).1
  simp only [Family.annotations, Bool.and_eq_true, List.all_eq_true] at ok
  exact D.params.positive ok.1.1
    (c.fields.positive (ok.2 c hc) (Uniform.params D.params id))

end Linea.Core
