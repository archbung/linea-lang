import Linea.Core.Mixed.MarkCandidate
import Linea.Core.Mixed.ActionTypedBase

/-! A local interface for the ordinary interpretation. A separate
predicate tests successors, even when both carriers have the same
syntax. Neither the predicate nor the callback presupposes a receiver
fixed point. -/
namespace Linea.Core.Mixed.Marked
variable {d k n m : Nat} {ds : Program d} {b : Bool}

/-- Function inversion and introduction at formed products, with
ordinary conversion and renaming. Formation includes normalization
of the type itself, needed even for erased annotations. -/
structure Ordinary (ds : Program d) where
  Form : ∀ {n}, Term (d+n) → Prop
  Comp : ∀ {n}, Term (d+n) → Term (d+n) → Prop
  sn : ∀ {n} {A : Term (d+n)}, Form A → StronglyNormalizing ds A
  cand : ∀ {n} {A : Term (d+n)}, Form A → Candidate ds (fun x => Comp x A)
  move : ∀ {n m} {r : Ren (d+n) (d+m)} {A}, LocalRen r → Form A → Form (A.rename r)
  rename : ∀ {n m} {r : Ren (d+n) (d+m)} {x A}, LocalRen r → Comp x A →
    Comp (x.rename r) (A.rename r)
  conv : ∀ {n} {x A B : Term (d+n)}, Comp x A → Conv ds A B → Comp x B
  pi : ∀ {n q} {A x : Term (d+n)} {B : Term (d+(n+1))}, Form (.pi q A B) →
    (Comp x (.pi q A B) ↔ FunctionAt ds q (fun r y => Comp y (A.rename r))
      (fun r y z => Comp z ((B.rename (Ren.lift r)).instantiate y)) x)

abbrev Indices (d n : Nat) :=
  ∀ {m : Nat}, Ren (d+n) (d+m) → Option (Term (d+m)) → Prop

abbrev FamilyAt (d n : Nat) :=
  ∀ {m : Nat}, Ren (d+n) (d+m) → Option (Term (d+m)) → Pred (d+m)

def Indices.move (I : Indices d n) (r : Ren (d+n) (d+m)) : Indices d m :=
  fun s => I (s ∘ r)

def FamilyAt.move (X : FamilyAt d n) (r : Ren (d+n) (d+m)) : FamilyAt d m :=
  fun s => X (s ∘ r)

def atIndex {l : Nat} (R : Term l) : Option (Term l) → Term l
  | none => R
  | some i => .app .zero R i

def indexAt (i : Index d b k) (s : Subst (d+k) (d+n)) : Option (Term (d+n)) :=
  match i with
  | .none => none
  | .atTerm j => some (j.subst s)

theorem indexAt_apply (i : Index d b k) (s : Subst (d+k) (d+n)) (R : Term (d+n)) :
    atIndex R (indexAt i s) = i.applyTo R s := by cases i <;> rfl

def full (M : Ordinary ds) (R : Term (d+n)) : FamilyAt d n :=
  fun r i x => M.Comp x (atIndex (R.rename r) i)

def inter (X : Nat → FamilyAt d n) : FamilyAt d n :=
  fun r i x => ∀ l, X l r i x

/-- Candidate and index coherence are required only at meaningful
indices. Renaming an inhabitant also renames its index. -/
structure Good (ds : Program d) (I : Indices d n) (X : FamilyAt d n) : Prop where
  cand : ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → ∀ i, I r i → Candidate ds (X r i)
  conv : ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → ∀ i j,
    I r (some i) → I r (some j) → Conv ds i j → X r (some i) = X r (some j)
  rename : ∀ {m l} (r : Ren (d+n) (d+m)) (s : Ren (d+m) (d+l)),
    LocalRen r → LocalRen s → ∀ i, I r i → ∀ x, X r i x →
      X (s ∘ r) (i.map (Term.rename s)) (x.rename s)

/-- The seed is tested at full membership. The callback's result
uses only X at the very same index, including after renaming. -/
def Callback (M : Ordinary ds) (I : Indices d n) (S g : Term (d+n)) (X : FamilyAt d n) : Prop :=
  ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → ∀ i, I r i → ∀ x,
    full M S r i x → X r i (.app .one (atIndex (g.rename r) i) x)

variable {I : Indices d n} {X : FamilyAt d n} {M : Ordinary ds} {S g : Term (d+n)}
    {r : Ren (d+n) (d+m)}

theorem full_move (M : Ordinary ds) (R : Term (d+n)) (r : Ren (d+n) (d+m)) :
    @Eq (FamilyAt d m) (FamilyAt.move (full M R) r) (full M (R.rename r)) := by
  funext l s i x
  simp only [FamilyAt.move, full, Term.rename_rename, Function.comp_def]

theorem inter_move (X : Nat → FamilyAt d n) (r : Ren (d+n) (d+m)) :
    @Eq (FamilyAt d m) (FamilyAt.move (inter X) r) (inter (fun l => FamilyAt.move (X l) r)) := rfl

theorem Good.move (h : Good ds I X) (hr : LocalRen r) :
    Good ds (Indices.move I r) (FamilyAt.move X r) :=
  ⟨fun s hs => h.cand (s ∘ r) (compose (r := r) (s := s) hr hs),
   fun s hs => h.conv (s ∘ r) (compose (r := r) (s := s) hr hs),
   fun s t hs ht => h.rename (s ∘ r) t (compose (r := r) (s := s) hr hs) ht⟩

theorem Callback.move (h : Callback M I S g X) (hr : LocalRen r) :
    Callback M (Indices.move I r) (S.rename r) (g.rename r) (FamilyAt.move X r) := by
  intro l s hs i hi x hx
  unfold full at hx
  rw [Term.rename_rename] at hx
  rw [Term.rename_rename]
  exact h (s ∘ r) (compose (r := r) (s := s) hr hs) i hi x hx

end Linea.Core.Mixed.Marked
