import Linea.Core.BoundedCodes.Size

/-! Interpret the public field grammar, retaining the erased fields and
forgetting grades. Parameters, if any, are already in the environment.
A reader supplies the interpretation of annotations and the numeric index.
This file does not derive a reader from admission. -/
namespace Linea.Core.BoundedCodes

abbrev Env (n : Nat) := Fin n → Value

structure Reader (d : Nat) where
  domain {n : Nat} : Term (d+n) → Env n → Code
  index {n : Nat} : Index d true n → Env n → Nat

variable {d n : Nat} (R : Reader d)

/-- Accumulate one for the constructor itself and the sizes of just
the direct children. A recursive answer never enters the telescope. -/
def telescope (k i : Nat) (C : Nat → Code) {n : Nat} :
    Fields d true n → Env n → Nat → Code
  | .result j, e, count => .guardCode (i = R.index j e ∧ k = count)
  | .field _ a rest, e, count =>
    .sigma (R.domain a e) fun x => telescope k i C rest (Slot.cons x e) count
  | .child _ j rest, e, count =>
    .sigma (C (R.index j e)) fun x => telescope k i C rest (Slot.cons x e) (count + x.count)

/-- Ordinary domains need only be small along realizable prefixes. -/
def DomainsSmall (l : Nat) (C : Nat → Code) {n : Nat} :
    Fields d true n → Env n → Prop
  | .result _, _ => True
  | .field _ a rest, e =>
    Small l (R.domain a e) ∧
      ∀ x, Holds (R.domain a e) x → DomainsSmall l C rest (Slot.cons x e)
  | .child _ j rest, e =>
    ∀ x, Holds (C (R.index j e)) x → DomainsSmall l C rest (Slot.cons x e)

theorem telescope_small {l : Nat} {C : Nat → Code} (hc : ∀ j, Small l (C j))
    {fs : Fields d true n} {e : Env n} (h : DomainsSmall R l C fs e) (k i count : Nat) :
    Small l (telescope R k i C fs e count) := by
  induction fs generalizing count with
  | result => exact Nat.zero_le _
  | field _ _ _ ih => exact ⟨h.1, fun x hx => ih (h.2 x hx) count⟩
  | child _ _ _ ih => exact ⟨hc _, fun x hx => ih (h x hx) _⟩

/-- One tag for each constructor in declaration order. The empty sum
is represented by a guard with no inhabitants. -/
def constructors (e : Env n) (cs : List (Constructor d true n)) : Layer :=
  fun k i C => cs.foldr (fun c rest =>
    .sum (telescope R k i C c.fields e 1) rest) (.guardCode False)

theorem constructors_small {l : Nat} {e : Env n} {cs : List (Constructor d true n)}
    (h : ∀ C, (∀ j, Small l (C j)) → ∀ c ∈ cs, DomainsSmall R l C c.fields e) :
    PreservesSmall l (constructors R e cs) := by
  intro k i C hc
  induction cs with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    exact ⟨telescope_small R hc (h C hc c (.head _)) _ _ _,
      ih (fun V hv x hx => h V hv x (.tail _ hx))⟩

end Linea.Core.BoundedCodes
