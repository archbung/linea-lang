import Linea.Core.Mixed.ActionSubst

/-! Marking a response recovers its nonrecursive field spine. Source
and target substitutions agree on ordinary inputs. Only a marked slot
may get a new image without extending the agreement. -/
namespace Linea.Core.Mixed

theorem scoped_subst {k n : Nat} {ok : Fin k → Bool} {a : Term k} {s t : Subst k n}
    (h : Literal.inScope ok a = true) (agree : ∀ i, ok i = true → s i = t i) :
    a.subst s = a.subst t := by
  induction a generalizing n with
  | var i => exact agree i h
  | univ => rfl
  | pi q a b ih jh | lam q a b ih jh =>
    rw [Literal.inScope, Bool.and_eq_true] at h
    rw [Term.subst, Term.subst, ih h.1 agree, jh h.2]
    intro i hi
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact congrArg Term.weaken (agree i hi)
  | app q a b ih jh =>
    rw [Literal.inScope, Bool.and_eq_true] at h
    rw [Term.subst, Term.subst, ih h.1 agree, jh h.2 agree]

variable {d k n x : Nat} {r b : Bool} {ok : Fin (d+k) → Bool}
  {xs ys : Fields d r k} {row row' : ResponseRow d r b k}

theorem marked_nonrecursive (hm : markFields b x ok xs = some row) :
    xs.recursive = false := by
  induction xs generalizing x with
  | child => contradiction
  | result => rfl
  | field q a xs ih =>
    rw [markFields] at hm
    split at hm
    · obtain ⟨_,h,_⟩ := Option.map_eq_some_iff.mp hm
      exact ih h
    · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp hm
      obtain ⟨_,j,_⟩ := Option.bind_eq_some_iff.mp h
      exact ih j

private theorem fields_inj (h : xs.recursive = false) (j : ys.recursive = false)
    (e : xs.ctor (.univ 0) = ys.ctor (.univ 0)) : xs = ys := by
  induction xs with
  | child => contradiction
  | result i =>
    cases ys with
    | child => contradiction
    | field => cases i <;> contradiction
    | result i' =>
      cases i <;> cases i'
      · rfl
      simp only [Fields.ctor, Index.applyTo, Term.subst_var, Term.app.injEq] at e
      rw [e.2.2]
  | field q a xs ih =>
    cases ys with
    | child => contradiction
    | result i => cases i <;> contradiction
    | field =>
      obtain ⟨rfl,rfl,he⟩ := Term.pi.inj e
      rw [ih h j he]

theorem marked_inj (h : markFields b x ok xs = some row) (j : markFields b x ok ys = some row')
    (e : xs.ctor (.univ 0) = ys.ctor (.univ 0)) : xs = ys :=
  fields_inj (marked_nonrecursive h) (marked_nonrecursive j) e

end Linea.Core.Mixed
