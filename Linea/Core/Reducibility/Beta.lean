import Linea.Core.Reducibility.Candidate

/-! β expansion and action on further arguments in a fixed local scope. -/
namespace Linea.Core.Reducibility
variable {d n : Nat} {ds : Families d} {q : Grade} {P X : Pred (d+n)}
  {a x : Term (d+n)} {b : Term (d+(n+1))}

theorem snLam (q : Grade) (ha : StronglyNormalizing ds a) (hb : StronglyNormalizing ds b) :
    StronglyNormalizing ds (.lam q a b) := by
  induction ha generalizing b with
  | intro a _ ih =>
    induction hb with
    | intro b smaller jh =>
      refine Acc.intro _ fun y s => ?_
      cases s with
      | root e => contradiction
      | lamL e => exact ih _ e (.intro _ smaller)
      | lamR e => exact jh _ e

/-- A computable contractum suffices when all components separately
normalize. The argument can reduce even if the binder is erased. -/
theorem Candidate.beta (c : Candidate ds P)
    (ha : StronglyNormalizing ds a) (hb : StronglyNormalizing ds b)
    (hx : StronglyNormalizing ds x) (h : P (b.instantiate x)) :
    P (.app q (.lam q a b) x) := by
  induction ha generalizing b x with
  | intro a _ ih =>
    induction hb generalizing x with
    | intro b smaller jh =>
      induction hx with
      | intro x next kh =>
        refine c.expand .beta fun y s => ?_
        cases s with
        | root e => contradiction
        | beta => exact h
        | appL e =>
          cases e with
          | root r => contradiction
          | lamL r => exact ih _ r (.intro _ smaller) (.intro _ next) h
          | lamR r =>
            exact jh _ r (.intro _ next) (c.down h (.snoc .nil (r.subst (Subst.preserves_instantiate x))))
        | appR e =>
          exact kh _ e (c.down h ((Par.refl b).inst (step_par e)).steps)

/-- A local test for a method that still needs further arguments.
This only asks for applications in the current scope. The Kripke
interpretation of function types is FunctionAt. -/
def Acts (ds : Families d) (q : Grade) (X P : Pred (d+n)) (f : Term (d+n)) :=
  StronglyNormalizing ds f ∧ ∀ x, X x → P (.app q f x)

theorem Candidate.acts (c : Candidate ds P) (dX : Candidate ds X) (q : Grade) :
    Candidate ds (Acts ds q X P) := by
  refine ⟨fun h => h.1,?_,?_⟩
  · intro f g hf p
    exact ⟨snCandidate.down hf.1 p, fun x hx =>
      c.down (hf.2 x hx) (p.map (fun u => Term.app q u x) Step.appL)⟩
  · intro f safe ih
    refine ⟨.intro _ fun y s => (ih y s).1,?_⟩
    intro x hx
    have sn := dX.sn hx
    induction sn with
    | intro x _ smaller =>
      refine c.expand (.app safe) fun y e => ?_
      cases e with
      | root h => exact (safe.noRoot h).elim
      | beta => exact safe.noLam.elim
      | appL h => exact (ih _ h).2 _ hx
      | appR h => exact smaller _ h (dX.down hx (.snoc .nil h))

theorem Candidate.lam (c : Candidate ds P) (dX : Candidate ds X)
    (ha : StronglyNormalizing ds a) (hb : StronglyNormalizing ds b)
    (h : ∀ x, X x → P (b.instantiate x)) : Acts ds q X P (.lam q a b) :=
  ⟨snLam _ ha hb,fun x hx => c.beta ha hb (dX.sn hx) (h x hx)⟩

end Linea.Core.Reducibility
