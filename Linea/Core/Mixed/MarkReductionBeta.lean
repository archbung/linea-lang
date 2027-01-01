import Linea.Core.Mixed.MarkReduction

/-! β expansion in front of a telescope of supplied arguments. -/
namespace Linea.Core.Mixed.Marked
open Dispatch (Args applyArgs)
variable {d n : Nat} {ds : Program d} {q : Grade} {P : Pred (d+n)}
  {f x a : Term (d+n)} {b : Term (d+(n+1))} {xs : Args (d+n)}

theorem StronglyNormalizing.left (h : StronglyNormalizing ds (.app q f x)) :
    StronglyNormalizing ds f := by
  generalize e : Term.app q f x = t at h
  induction h generalizing f with
  | intro t _ ih =>
    subst t
    exact .intro _ fun y s => ih _ (.appL s) rfl

/-- Test at a fixed argument. If that argument takes a step, reduction
closure transports every test of a reduct of the function. -/
theorem Candidate.atArg (c : Candidate ds P) (q : Grade) (hx : StronglyNormalizing ds x) :
    Candidate ds (fun f => P (.app q f x)) := by
  refine ⟨fun h => (c.sn h).left,fun h p => c.down h (appPath q p .nil),?_⟩
  intro f safe ih
  induction hx with
  | intro x _ smaller =>
    refine c.expand (.app safe) fun y e => ?_
    cases e with
    | root h => exact (safe.noRoot h).elim
    | beta => exact safe.noLam.elim
    | appL h => exact ih _ h
    | appR h => exact smaller _ h fun z s => c.down (ih z s) (.snoc .nil (.appR h))

theorem Candidate.atArgs (c : Candidate ds P) (hxs : ∀ z ∈ xs, StronglyNormalizing ds z.2) :
    Candidate ds (fun f => P (applyArgs f xs)) := by
  induction xs with
  | nil => exact c
  | cons z xs ih =>
    exact (ih fun w hw => hxs _ (.tail _ hw)).atArg z.1 (hxs z (.head _))

theorem Candidate.betaArgs (c : Candidate ds P)
    (ha : StronglyNormalizing ds a) (hb : StronglyNormalizing ds b)
    (hx : StronglyNormalizing ds x) (hxs : ∀ z ∈ xs, StronglyNormalizing ds z.2)
    (body : P (applyArgs (b.instantiate x) xs)) :
    P (applyArgs (.app q (.lam q a b) x) xs) :=
  (c.atArgs hxs).beta ha hb hx body

end Linea.Core.Mixed.Marked
