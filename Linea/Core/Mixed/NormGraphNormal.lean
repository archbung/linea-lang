import Linea.Core.Mixed.MarkedBase
import Linea.Core.Mixed.Static

/-! Universe expansion needs a constructive case split on a compatible
step, even when the head is safe. A stuck computation may still reduce
in an argument. No termination or typing hypothesis enters this split. -/
namespace Linea.Core.Mixed.Marked
variable {d n : Nat} {ds : Program d} {t : Term (d+n)}

def Normal (ds : Program d) (t : Term (d+n)) := ∀ ⦃u⦄, Step ds t u → False

theorem normalVar (j : Fin (d+n)) : Normal ds (.var j) := by
  intro y e
  cases e with | root h => contradiction

theorem normalSN (h : Normal ds t) : StronglyNormalizing ds t :=
  .intro _ (fun _ e => (h e).elim)

inductive ReductionCase (ds : Program d) (t : Term (d+n)) where
  | done (normal : Normal ds t)
  | next (u : Term (d+n)) (step : Step ds t u)

private def application (ds : Program d) (q : Grade) (f x : Term (d+n))
    (skip : Mixed.step ds (.app q f x) = none)
    (hf : Normal ds f) (hx : Normal ds x) : ReductionCase ds (.app q f x) := by
  cases f with
  | lam p a b =>
    by_cases e : q = p
    · subst p
      exact .next _ .beta
    · apply ReductionCase.done
      intro y h
      cases h with
      | root k => rw [skip] at k; contradiction
      | appL k => exact hf k
      | appR k => exact hx k
      | beta => exact e rfl
  | _ =>
    apply ReductionCase.done
    intro y h
    cases h with
    | root k => rw [skip] at k; contradiction
    | appL k => exact hf k
    | appR k => exact hx k

/-- Prefer generated computation. Otherwise visit both children before β,
including annotations, erased arguments and bodies under binders. -/
def reductionCase (ds : Program d) {n} (t : Term (d+n)) : ReductionCase ds t :=
  match t with
  | .var _ | .univ _ => .done (by intro y h; cases h with | root k => contradiction)
  | .pi _ a b =>
    match reductionCase ds a, reductionCase ds (n := n+1) b with
    | .next _ s, _ => .next _ (.piL s)
    | _, .next _ s => .next _ (.piR s)
    | .done ha, .done hb => .done (by
      intro y h
      cases h with
      | root k => contradiction
      | piL s => exact ha s
      | piR s => exact hb s)
  | .lam _ a b =>
    match reductionCase ds a, reductionCase ds (n := n+1) b with
    | .next _ s, _ => .next _ (.lamL s)
    | _, .next _ s => .next _ (.lamR s)
    | .done ha, .done hb => .done (by
      intro y h
      cases h with
      | root k => contradiction
      | lamL s => exact ha s
      | lamR s => exact hb s)
  | .app q f x =>
    match e : Mixed.step ds (.app q f x) with
    | some _ => .next _ (.root e)
    | none =>
      match reductionCase ds f, reductionCase ds x with
      | .next _ s, _ => .next _ (.appL s)
      | _, .next _ s => .next _ (.appR s)
      | .done hf, .done hx => application ds q f x e hf hx
termination_by sizeOf t

theorem univPi {i q} {a : Term (d+n)} {b : Term (d+(n+1))}
    (ok : separated ds = true) (h : Conv ds (.univ i) (.pi q a b)) : False := by
  obtain ⟨_,s,r⟩ := h.join ok
  have stays {t : Term (d+n)} (p : Steps ds (.univ i) t) : t = .univ i := by
    induction p with
    | nil => rfl
    | snoc _ e ih =>
      rw [ih] at e
      cases e with | root k => contradiction
  obtain ⟨_,_,e,_⟩ := pathPi r
  rw [stays s] at e
  contradiction

end Linea.Core.Mixed.Marked
