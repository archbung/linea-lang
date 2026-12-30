import Linea.Core.Semantics.Operations
import Linea.Core.Checker
import Linea.Core.Canonical
import Linea.Core.ExtendTyping
import Linea.Core.Preservation

/-! What must a valuation satisfy? Follow the use of Real in
Meaning.noBottom and the rules for dependent functions in piIntro. -/
namespace Linea.Core.Semantics

namespace Meaning
open Operations
open Domain (H D Val atom node push enter)
variable {d n m : Nat} {ds : Library d} {codes : Family d → D}

def world (ds : Library d) (codes : Family d → D) (i : Fin d) :=
  globals ds codes i.rev

theorem pin : Pinned ds (n := 0) codes (world ds codes) := by
  intro j
  change globals ds codes (Slot.decl (n := 0) j).rev = globals ds codes j
  congr 1
  apply Fin.ext
  simp only [Fin.rev,Slot.decl]
  omega

theorem realImages (ok : ds.load = true) {Γ : Context (d+n)} {Δ : Context (d+m)}
    {s : Subst (d+n) (d+m)} {e : Val (d+m)}
    (p : Pinned ds codes e) (r : Real Δ e) (fix : Fixed s) (im : Images ds Γ Δ s) :
    Pinned ds codes (fun j => den (s j) e) ∧ Real Γ (fun j => den (s j) e) := by
  constructor
  · intro j
    change den (s (Slot.decl j)) e = _
    rw [fix j]
    exact p j
  · intro j
    rw [← Operations.subst]
    exact fundamental ok (im j) p r

theorem noBottom (ok : ds.load = true) (real : Real ds.types (world ds codes))
    (i : Nat) (q : Grade) (t : Term d) :
    ¬ Typed ds (n := 0) ds.types t (.pi q (.univ i) (.var 0)) := by
  intro polymorphic
  let emptyEquality := node .eq (atom (.lit false)) (atom (.lit true))
  have inUniverse : H emptyEquality (atom (.u i)) := enter (.eqty rfl)
  have atVariable : Typed ds (n := 1) (Context.push ds.types (.univ i))
      (.app q t.weaken (.var 0)) (.var 0) :=
    HasType.app (b := .var 0) .univ (.var (i := 0)) (polymorphic.weaken (.univ i)) (.var (i := 0))
  -- Interpret the fresh type variable by equality of two distinct literals.
  have inhabitant := fundamental ok atVariable ((pin (ds := ds) (codes := codes)).push emptyEquality)
    (real.push (a := .univ i) inUniverse)
  have endpointsEqual := (Domain.pathH.mp (show H _ emptyEquality from inhabitant)).1
  simp [atom, Domain.node_eq] at endpointsEqual

end Meaning

namespace GraphBase
open Operations
open Domain (D Top dom Val H app push node lam readG domG)

def Sorted (a : D) := Top a (dom a)

variable {d n : Nat}

def Prior (Γ : Context d) (e : Val d) (l : Fin d) :=
  ∀ i : Fin d, i.rev.val < l.val → H (e i) (den (Γ i) e)

inductive Fits (g : Val d) : {k : Nat} → Parameters d k → Val (d+k) → Prop where
  | nil : Fits g .nil g
  | snoc {k : Nat} {p : Parameters d k} {e : Val (d+k)} {a : Term (d+k)} {x : D} :
      Fits g p e → H x (den a e) → Fits g (.snoc p a) (push e x)

theorem sortedOf {t a : D} (h : H t a) : Sorted a := by
  obtain ⟨_,g,_⟩ := h
  exact domG g

theorem invert {a b : D} (s : Sorted (node .pi a b)) :
    Sorted a ∧ ∀ x, H x a → Sorted (app b x) := by
  unfold Sorted at s
  generalize dom _ = P at s
  cases s <;> simp only [Domain.atom,Domain.node_eq,reduceCtorEq,true_and,false_and] at * <;>
    try contradiction
  rename_i d f e
  rcases e with ⟨rfl,rfl⟩
  exact ⟨domG d, fun x h => domG (f x ((readG d).mp h))⟩

variable {f x : D} {e : Val n} {a : Term n} {b : Term (n+1)} {q : Grade}

theorem piBody (s : Sorted (den (.pi q a b) e)) (hx : H x (den a e)) :
    Sorted (den b (push e x)) := by
  rw [den] at s
  have h := (invert s).2 x hx
  rw [lamBeta] at h
  exact h

theorem piRead (s : Sorted (den (.pi q a b) e)) :
    H f (den (.pi q a b) e) ↔ ∀ x, H x (den a e) → H (app f x) (den b (push e x)) := by
  rw [den] at s ⊢
  obtain ⟨g,k⟩ := invert s
  simpa only [Domain.F,dom,lamBeta] using
    (readG (t := f) (.pi rfl g k : Top _ _))

theorem piApply (h : H f (den (.pi q a b) e)) (hx : H x (den a e)) :
    H (app f x) (den b (push e x)) :=
  (piRead (sortedOf h)).mp h x hx

theorem piIntro (s : Sorted (den (.pi q a b) e))
    (h : ∀ x, H x (den a e) → Sorted (den b (push e x)) → H (app f x) (den b (push e x))) :
    H f (den (.pi q a b) e) :=
  (piRead s).mpr (fun x hx => h x hx (piBody s hx))

end GraphBase

end Linea.Core.Semantics
