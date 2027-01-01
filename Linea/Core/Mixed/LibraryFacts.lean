import Linea.Core.Public

/-! Literal checking and pure β-conversion embed into the loaded library.
Under loading, strong normalization of types entails normalization of
every typed term, because reduction also visits an erased argument. -/
namespace Linea.Core
variable {d n : Nat} {ds : Library d} {Γ : Context (d+n)} {t a : Term (d+n)}

namespace Library
/-- Induction over levels rules out using an entry to justify itself.
All derivations use literal equality, so they work for any conversion. -/
theorem formed (h : ds.load = true) (C : Conversion d) (i : Fin d) :
    ∃ j, HasType d C (n := 0) ds.types (ds.types i) (.univ j) := by
  suffices all : ∀ k, ∀ i : Fin d, i.rev.val < k →
      ∃ j, Literal.Typed (n := 0) (d := d) ds.types (ds.types i) (.univ j) by
    obtain ⟨j, t⟩ := all d i i.rev.isLt
    exact ⟨j, Literal.transport C t⟩
  intro k
  induction k with
  | zero => exact fun _ lt => (Nat.not_lt_zero _ lt).elim
  | succ k ih =>
    intro i lt
    obtain ⟨ok, j, e⟩ := Mixed.Real.sorted_entry h i
    have v : Literal.Valid (n := 0) (d := d) ds.types (earlier i.rev) := by
      intro l p
      have := (earlier_slot i.rev l).mp p
      exact ih l (Nat.lt_of_lt_of_le this (Nat.le_of_lt_succ lt))
    exact ⟨j, (e.sound v ok).1⟩

theorem check_term (h : ds.load = true) {t a : Term (d+0)}
    (e : Literal.infer ds.types t = some a) (C : Conversion d) :
    HasType d C (n := 0) ds.types t a := by
  have v : Literal.Valid (n := 0) (d := d) ds.types (fun _ => true) :=
    fun i _ => formed h (Literal.literal d) i
  exact Literal.transport C
    ((Literal.derives (n := 0) (d := d) e).sound v (Families.full_scope _ _ (fun _ => rfl))).1

end Library

namespace Mixed
open Literal
theorem validLocals {l : Locals d n} (ok : ds.load = true)
    (valid : l.Valid ds.signature (literal d)) :
    Valid (d := d) (l.context ds.signature) (fun _ => true) := by
  induction l with
  | empty => exact fun i _ => Library.formed ok (literal d) i
  | push l b ih =>
    obtain ⟨p,i,h⟩ := valid
    intro j _
    apply (ih p).push h j
    cases j using Fin.cases <;> rfl

/-- Literal derivations over a loaded prefix also give typing in the
generated conversion. This is a sufficient test for open examples. -/
theorem atLocals {l : Locals d n} (ok : ds.load = true)
    (valid : l.Valid ds.signature (literal d))
    (eq : infer (l.context ds.signature) t = some a) :
    Literal.Typed (l.context ds.signature) t a := by
  exact ((derives eq).sound (validLocals ok valid) (Families.full_scope _ _ (fun _ => rfl))).1

theorem ofLiteral {l : Locals d n} (v : l.Valid ds.signature (Literal.literal d)) :
    l.Valid ds.signature (Conv (program ds)) := by
  induction l with
  | empty => trivial
  | push _ _ ih =>
    obtain ⟨p,i,h⟩ := v
    exact ⟨ih p,i,Literal.transport _ h⟩

section
variable {p : Program d}
private theorem betaImages {k} {u v : Term k} (h : Beta u v) (s : Subst k (d+n)) :
    Conv p (u.subst s) (v.subst s) := by
  induction h generalizing n with
  | refl => exact .refl _
  | symm _ ih => exact (ih s).symm
  | trans _ _ ih jh => exact (ih s).trans (jh s)
  | step => rw [Term.subst_instantiate]; exact .red .beta
  | app _ _ ih jh => exact .app _ (ih s) (jh s)
  | lam _ _ ih jh => exact .lam _ (ih s) (jh (n := n+1) (Subst.lift s))
  | pi _ _ ih jh => exact .pi _ (ih s) (jh (n := n+1) (Subst.lift s))

theorem Conv.ofBeta (h : Beta a t) : Conv p a t := by
  simpa only [Term.subst_var] using betaImages (p := p) h (n := n) Term.var

end

theorem Typed.ofBeta (h : HasType d (betaConversion d) Γ t a) : Typed ds Γ t a := by
  induction h with
  | var => exact .var
  | univ => exact .univ
  | conv _ _ e ih jh => exact .conv ih jh (Conv.ofBeta e)
  | pi _ _ ih jh => exact .pi ih jh
  | lam _ _ _ ih jh kh => exact .lam ih jh kh
  | app _ _ _ _ ih jh kh lh => exact .app ih jh kh lh

end Mixed

namespace Checker

/-- Every term inhabiting a universe in a valid open context is accessible. -/
def SortedSN (ds : Library d) : Prop :=
  ∀ {n} {l : Locals d n} {t i}, Valid ds l → Typing ds l t (.univ i) →
    Mixed.Marked.StronglyNormalizing (Mixed.program ds) t

/-- Static typing suffices. No usage premise occurs here. -/
def TypedSN (ds : Library d) : Prop :=
  ∀ {n} {l : Locals d n} {t a}, Valid ds l → Typing ds l t a →
    Mixed.Marked.StronglyNormalizing (Mixed.program ds) t

theorem TypedSN.sorted (sn : TypedSN ds) : SortedSN ds := fun v h => sn v h

private theorem argument {q} {f x : Term (d+n)}
    (h : Mixed.Marked.StronglyNormalizing (Mixed.program ds) (.app q f x)) : Mixed.Marked.StronglyNormalizing (Mixed.program ds) x := by
  generalize e : Term.app q f x = t at h
  induction h generalizing x with
  | intro t _ ih =>
    subst t
    exact Acc.intro _ fun y k => ih _ (.appR k) rfl

/-- A sorted application can discard its argument, but compatible reduction
still visits it. Under loading, restricting accessibility to types saves no proof. -/
theorem sorted_iff (ok : ds.load = true) : SortedSN ds ↔ TypedSN ds := by
  refine ⟨?_,TypedSN.sorted⟩
  intro sn n l t a v h
  obtain ⟨_,s⟩ := Mixed.Typed.regular h (Mixed.Ready.ofValid v ok).valid
  have k : Typing ds l (.app .zero (.lam .zero a (.univ 0)) t) (.univ 1) :=
    .app (b := .univ 1) s .univ (.lam s .univ .univ) h
  exact argument (sn v k)

end Checker
end Linea.Core
