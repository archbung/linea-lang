import Linea.Core.Inference
import Linea.Core.Certificate

/-! Checking arbitrary scoped inputs, with explicit evidence of exhaustion
in the bounded interface and explicit termination premises in the total one. -/
namespace Linea.Core.Checker
variable {d n : Nat} {ds : Library d} {l : Locals d n} {M : Type → Type} [Monad M]

/-- Every term inhabiting a universe in a valid open context is accessible. -/
def SortedSN (ds : Library d) : Prop :=
  ∀ {n} {l : Locals d n} {t i}, Valid ds l → Typing ds l t (.univ i) →
    StronglyNormalizing ds t

/-- Static typing suffices. No usage premise occurs here. -/
def TypedSN (ds : Library d) : Prop :=
  ∀ {n} {l : Locals d n} {t a}, Valid ds l → Typing ds l t a →
    StronglyNormalizing ds t

theorem TypedSN.sorted (sn : TypedSN ds) : SortedSN ds := fun v h => sn v h

private theorem argument {q} {f x : Term (d+n)}
    (h : StronglyNormalizing ds (.app q f x)) : StronglyNormalizing ds x := by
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
  obtain ⟨_,s⟩ := h.regular (Locals.Valid.formed v ok)
  have k : Typing ds l (.app .zero (.lam .zero a (.univ 0)) t) (.univ 1) :=
    .app (b := .univ 1) s .univ (.lam s .univ .univ) h
  exact argument (sn v k)

private def total (sn : SortedSN ds) : Method ds Id :=
  fun t v h => normalize ds t (by obtain ⟨_,s⟩ := h; exact sn v s)

private def bounded (ds : Library d) (fuel : Nat) : Method ds Option :=
  fun t _ _ => search ds t fuel

private def validate (m : Method ds M) (ok : ds.load = true) :
    {n : Nat} → (l : Locals d n) → M (Decidable (Valid ds l))
  | _, .empty => pure (.isTrue trivial)
  | _, .push l a => do
    match ← validate m ok l with
    | .isFalse e => return .isFalse fun h => e h.1
    | .isTrue v =>
      match sorted ok (← infer m ok v a) with
      | .ok i h => return .isTrue ⟨v,i,h⟩
      | .no e => return .isFalse (fun h => by
          obtain ⟨_,_,k⟩ := h
          exact e k)

private def checkType (m : Method ds M) (ok : ds.load = true) (v : Valid ds l)
    (t a : Term (d+n)) : M (Decidable (Typing ds l t a)) := do
  match sorted ok (← infer m ok v a) with
  | .no e => return .isFalse (fun h => by
      obtain ⟨_,s⟩ := h.regular (Locals.Valid.formed v ok)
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
        ((unique_type ok h k).trans u.property.1.conv))

/-- The full request includes admission. A missing derivation for any local,
the proposed type or the term itself falsifies the request. -/
def Judgment (ds : Library d) (l : Locals d n) (t a : Term (d+n)) (u : Budget n) :=
  ds.admit = true ∧ Checks ds.signature (Conv ds) l t a u

namespace Judgment
variable {t a : Term (d+n)} {u : Budget n}

theorem admitted (h : Judgment ds l t a u) : ds.admit = true := h.1
theorem checks (h : Judgment ds l t a u) : Checks ds.signature (Conv ds) l t a u := h.2

end Judgment

private def quantitative (m : Method ds M) (ok : ds.admit = true) (l : Locals d n)
    (t a : Term (d+n)) (u : Budget n) : M (Decidable (Judgment ds l t a u)) := do
  have load := Library.loaded ok
  match ← validate m load l with
  | .isFalse e => return .isFalse fun h => e h.checks.valid
  | .isTrue v =>
    match ← checkType m load v t a with
    | .isFalse e => return .isFalse fun h => e h.checks.typed
    | .isTrue h =>
      if k : Usage.check ds.signature t u then
        return .isTrue ⟨ok,v,h,(Usage.check_iff ..).mp k⟩
      else return .isFalse fun p => k ((Usage.check_iff ..).mpr p.checks.usage)

/-- Equality at a supplied common type, with no quantitative obligation. -/
def EqualAt (ds : Library d) (l : Locals d n) (x y a : Term (d+n)) :=
  ds.admit = true ∧ Valid ds l ∧ Typing ds l x a ∧ Typing ds l y a ∧ Conv ds x y

private def equality (m : Method ds M) (ok : ds.admit = true)
    (run : ∀ {k} {g : Locals d k} {a : Term (d+k)} (x : Term (d+k)),
      Valid ds g → Typing ds g x a → M (Result ds x))
    (l : Locals d n) (x y a : Term (d+n)) : M (Decidable (EqualAt ds l x y a)) := do
  have load := Library.loaded ok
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

/-- No fuel is required given strong normalization of sorted terms. -/
def decideCheck (ok : ds.admit = true) (sn : SortedSN ds) (l : Locals d n)
    (t a : Term (d+n)) (u : Budget n) : Decidable (Judgment ds l t a u) :=
  quantitative (total sn) ok l t a u

/-- Check both proposed terms before invoking typed normalization. -/
def decideEqual (ok : ds.admit = true) (sn : TypedSN ds) (l : Locals d n)
    (x y a : Term (d+n)) : Decidable (EqualAt ds l x y a) :=
  equality (total sn.sorted) ok (fun t v h => normalize ds t (sn v h)) l x y a

/-- Every returned decision carries a proof. Only none denotes exhaustion. -/
def tryCheck (ds : Library d) (fuel : Nat) (l : Locals d n)
    (t a : Term (d+n)) (u : Budget n) : Option (Decidable (Judgment ds l t a u)) :=
  if ok : ds.admit then quantitative (bounded ds fuel) ok l t a u
  else some (.isFalse fun h => ok h.1)

def tryEqual (ds : Library d) (fuel : Nat) (l : Locals d n)
    (x y a : Term (d+n)) : Option (Decidable (EqualAt ds l x y a)) :=
  if ok : ds.admit then
    equality (bounded ds fuel) ok (fun t _ _ => search ds t fuel) l x y a
  else some (.isFalse fun h => ok h.1)

inductive Verdict where
  | accepted
  | rejected
  | exhausted
  deriving DecidableEq, Repr

def verdict {P : Prop} : Option (Decidable P) → Verdict
  | some (.isTrue _) => .accepted
  | some (.isFalse _) => .rejected
  | none => .exhausted

theorem accepted {P : Prop} {r : Option (Decidable P)} (h : verdict r = .accepted) : P := by
  cases r with
  | none => contradiction
  | some d => cases d <;> first | assumption | contradiction

theorem rejected {P : Prop} {r : Option (Decidable P)} (h : verdict r = .rejected) : ¬ P := by
  cases r with
  | none => contradiction
  | some d => cases d <;> first | assumption | contradiction

theorem certificate_iff (ds : Library d) (l : Locals d n) (t a : Term (d+n)) (u : Budget n) :
    (∃ r p, Certificate.verify ds l t a u r p = true) ↔ Judgment ds l t a u :=
  Certificate.verify_iff ..

end Linea.Core.Checker
