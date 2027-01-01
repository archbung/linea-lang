import Linea.Core.Mixed.Inference
import Linea.Core.Mixed.Certificate
import Linea.Core.Mixed.Resources
import Linea.Core.Checker

/-! Check arbitrary scoped requests against one mixed table. The bounded
and total checkers share the same tests. Only their normalizers differ. -/
namespace Linea.Core.Mixed
variable {d n : Nat} {ds : Library d} {l : Locals d n}

/-- Static typing in a valid telescope suffices for normalization, even
when the term fails to pay for a live use. -/
theorem typedSN (ok : admit ds = true) {t a : Term (d+n)}
    (v : Checker.Valid ds l) (h : Checker.Typing ds l t a) :
    Marked.StronglyNormalizing (program ds) t :=
  (normalizeBoth ok v h).1

namespace Checker
export Linea.Core.Checker (Verdict verdict accepted rejected)

private def total (ok : admit ds = true) : Method ds Id :=
  fun t v h => normalize ds t (by obtain ⟨_,s⟩ := h; exact typedSN ok v s)

private def bounded (ds : Library d) (fuel : Nat) : Method ds Option :=
  fun t _ _ => search ds t fuel

/-- Infer a normal type or refute every possible type. Neither alternative
requires a usage derivation. -/
def inferTotal (ok : admit ds = true) (v : Valid ds l) (t : Term (d+n)) : Answer ds l t :=
  infer (total ok) (loaded ok) v t

variable {M : Type → Type} [Monad M]

private def validate (m : Method ds M) (ok : load ds = true) :
    {n : Nat} → (l : Locals d n) → M (Decidable (Valid ds l))
  | _, .empty => pure (.isTrue trivial)
  | _, .push l a => do
    match ← validate m ok l with
    | .isFalse e => return .isFalse fun h => e h.1
    | .isTrue v =>
      match sorted ok v (← infer m ok v a) with
      | .ok i h => return .isTrue ⟨v,i,h⟩
      | .no e => return .isFalse (fun h => by
          obtain ⟨_,_,k⟩ := h
          exact e k)

/-- Regularity rules out an unsorted proposal. Otherwise uniqueness
forces its normal form to be the inferred normal type. -/
private def checkType (m : Method ds M) (ok : load ds = true) (v : Valid ds l)
    (t a : Term (d+n)) : M (Decidable (Typing ds l t a)) := do
  have w := Ready.ofValid v ok
  match sorted ok v (← infer m ok v a) with
  | .no e => return .isFalse (fun h => by
      obtain ⟨_,s⟩ := Typed.regular h w.valid
      exact e s)
  | .ok _ s =>
    match ← infer m ok v t with
    | .no e => return .isFalse fun h => e h
    | .ok b h nf =>
      let u ← m a v ⟨_,s⟩
      if eq : b = u.val then return .isTrue (by
        apply HasType.conv h s
        rw [eq]
        exact u.property.1.conv.symm)
      else return .isFalse fun k => eq (unique ok nf u.property.2
        ((Typed.unique w h k).trans u.property.1.conv))

/-- The full request includes admission. A missing derivation for any local,
the proposed type or the term itself falsifies the request. -/
def Judgment (ds : Library d) (l : Locals d n) (t a : Term (d+n)) (u : Budget n) :=
  admit ds = true ∧ Checked ds l t a u

namespace Judgment
variable {t a : Term (d+n)} {u : Budget n}

theorem admitted (h : Judgment ds l t a u) : admit ds = true := h.1
theorem checks (h : Judgment ds l t a u) : Checked ds l t a u := h.2

end Judgment

private def quantitative (m : Method ds M) (ok : admit ds = true) (l : Locals d n)
    (t a : Term (d+n)) (u : Budget n) : M (Decidable (Judgment ds l t a u)) := do
  have load := loaded ok
  match ← validate m load l with
  | .isFalse e => return .isFalse fun h => e h.checks.valid
  | .isTrue v =>
    match ← checkType m load v t a with
    | .isFalse e => return .isFalse fun h => e h.checks.typed
    | .isTrue h =>
      if k : Usage.check (signature ds) t u then
        return .isTrue ⟨ok,v,h,(Usage.check_iff ..).mp k⟩
      else return .isFalse fun p => k ((Usage.check_iff ..).mpr p.checks.usage)

/-- Equality at a supplied common type, with no quantitative obligation. -/
def EqualAt (ds : Library d) (l : Locals d n) (x y a : Term (d+n)) :=
  admit ds = true ∧ Valid ds l ∧ Typing ds l x a ∧ Typing ds l y a ∧ Conv (program ds) x y

private def equality (m : Method ds M) (ok : admit ds = true)
    (run : ∀ {k} {g : Locals d k} {a : Term (d+k)} (x : Term (d+k)),
      Valid ds g → Typing ds g x a → M (Result ds x))
    (l : Locals d n) (x y a : Term (d+n)) : M (Decidable (EqualAt ds l x y a)) := do
  have load := loaded ok
  match ← validate m load l with
  | .isFalse e => return .isFalse fun h => e h.2.1
  | .isTrue v =>
    match ← checkType m load v x a with
    | .isFalse e => return .isFalse fun h => e h.2.2.1
    | .isTrue hx =>
      match ← checkType m load v y a with
      | .isFalse e => return .isFalse fun h => e h.2.2.2.1
      | .isTrue hy =>
        match compare load (← run x v hx) (← run y v hy) with
        | .isTrue e => return .isTrue ⟨ok,v,hx,hy,e⟩
        | .isFalse e => return .isFalse fun h => e h.2.2.2.2

def decideCheck (ok : admit ds = true) (l : Locals d n)
    (t a : Term (d+n)) (u : Budget n) : Decidable (Judgment ds l t a u) :=
  quantitative (total ok) ok l t a u

/-- Check both proposed terms before invoking typed normalization. -/
def decideEqual (ok : admit ds = true) (l : Locals d n)
    (x y a : Term (d+n)) : Decidable (EqualAt ds l x y a) :=
  equality (total ok) ok (fun t v h => normalize ds t (typedSN ok v h)) l x y a

/-- Reuse the admission decision for this exact library. A negative
decision rejects the request even at zero fuel. -/
def tryCheckWithAdmission (ds : Library d) (admission : Decidable (admit ds = true))
    (fuel : Nat) (l : Locals d n) (t a : Term (d+n)) (u : Budget n) :
    Option (Decidable (Judgment ds l t a u)) :=
  match admission with
  | .isTrue ok => quantitative (bounded ds fuel) ok l t a u
  | .isFalse bad => some (.isFalse fun h => bad h.1)

/-- Every returned decision carries a proof. Only none denotes exhaustion. -/
def tryCheck (ds : Library d) (fuel : Nat) (l : Locals d n)
    (t a : Term (d+n)) (u : Budget n) : Option (Decidable (Judgment ds l t a u)) :=
  tryCheckWithAdmission ds inferInstance fuel l t a u

/-- Reusing admission preserves the full decision, including exhaustion. -/
theorem tryCheckWithAdmission_eq (admission : Decidable (admit ds = true))
    (fuel : Nat) (l : Locals d n) (t a : Term (d+n)) (u : Budget n) :
    tryCheckWithAdmission ds admission fuel l t a u = tryCheck ds fuel l t a u :=
  congrArg (fun h => tryCheckWithAdmission ds h fuel l t a u)
    (Subsingleton.elim admission (decEq (admit ds) true))

def tryEqual (ds : Library d) (fuel : Nat) (l : Locals d n)
    (x y a : Term (d+n)) : Option (Decidable (EqualAt ds l x y a)) :=
  if ok : admit ds then
    equality (bounded ds fuel) ok (fun t _ _ => search ds t fuel) l x y a
  else some (.isFalse fun h => ok h.1)

theorem certificate_iff (ds : Library d) (l : Locals d n) (t a : Term (d+n)) (u : Budget n) :
    (∃ r p, Certificate.verify ds l t a u r p = true) ↔ Judgment ds l t a u :=
  Certificate.verify_iff ..

end Checker
end Linea.Core.Mixed
