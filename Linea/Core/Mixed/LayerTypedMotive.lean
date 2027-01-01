import Linea.Core.Mixed.RowTyped

/-! The motive ignores the source value, but abstracts the selector
when the response is indexed. Its two β steps preserve that selector. -/
namespace Linea.Core.Mixed.Layer

def sortAt {m : Nat} (u : Nat) : Option (Term m) → Term m
  | none => .univ u
  | some j => .pi .zero j (.univ u)

def motive {m : Nat} (idx : Option (Term m)) (A B : Term m) : Term m :=
  match idx with
  | none => .lam .zero A B.weaken
  | some a => .lam .zero a
      (.lam .zero (.app .zero A.weaken (.var 0)) (Term.app .zero B.weaken (.var 0)).weaken)

variable {d n m k' u v : Nat} {ds : Library d} {Γ : Context (d+n)}
  {A B : Term (d+n)} {idx : Option (Term (d+n))}

theorem motive_typed (w : Ready ds Γ) (hA : Typed ds Γ A (sortAt u idx))
    (hB : Typed ds Γ B (sortAt v idx)) :
    Typed ds Γ (motive idx A B) (match idx with
      | none => .pi .zero A (.univ v)
      | some a => .pi .zero a (.pi .zero (.app .zero A.weaken (.var 0)) (.univ v))) := by
  cases idx with
  | none => exact .lam hA .univ (hB.weaken A)
  | some a =>
    rw [sortAt] at hA hB
    obtain ⟨_,h⟩ := hA.regular w.valid
    obtain ⟨_,_,ha,_⟩ := h.pi_inv
    have left := w.fresh hA
    have right := w.fresh hB
    exact .lam ha (.pi left .univ) (.lam left .univ (right.weaken _))

theorem motive_beta_none (A B y : Term (d+n)) :
    Conv (program ds) B (.app .zero (motive none A B) y) := by
  apply Conv.symm
  have h : Conv (program ds) (.app .zero (motive none A B) y) (B.weaken.instantiate y) :=
    .red .beta
  rwa [Term.instantiate_weaken] at h

theorem motive_beta_some (a A B j y : Term (d+n)) :
    Conv (program ds) (.app .zero B j)
      (.app .zero (.app .zero (motive (some a) A B) j) y) := by
  have h : Conv (program ds) (.app .zero (motive (some a) A B) j)
      (motive none (.app .zero A j) (.app .zero B j)) := by
    have e : Conv (program ds) (.app .zero (motive (some a) A B) j)
        ((Term.lam .zero (.app .zero A.weaken (.var 0))
          (Term.app .zero B.weaken (.var 0)).weaken).instantiate j) := .red .beta
    simpa only [motive, Term.instantiate, Term.subst, Term.subst_weaken, Term.open_weak,
      Fin.cases_zero] using e
  exact (motive_beta_none _ _ _).trans (Conv.app _ h.symm (.refl _))

theorem motive_beta (idx : Option (Term (d+n))) (A B : Term (d+n))
    (ρ : Ren (d+n) (d+m)) (i : Index d idx.isSome k') (z : Subst (d+k') (d+m))
    (y : Term (d+m)) : Conv (program ds) (i.applyTo (B.rename ρ) z)
      (.app .zero (i.applyTo ((motive idx A B).rename ρ) z) y) := by
  cases idx with
  | none =>
    cases i
    simp only [Index.applyTo, motive, Term.rename, Term.rename_weaken]
    exact motive_beta_none _ _ _
  | some a =>
    cases i
    simp only [Index.applyTo, motive, Term.rename, Term.rename_weaken]
    exact motive_beta_some _ _ _ _ _

end Linea.Core.Mixed.Layer
