import Linea.Core.Mixed.OfferCode
import Linea.Core.Mixed.Cuts

/-! The three obligations for a method are closed under requests.
Neither the state nor a stored continuation needs to be an abstraction. -/
namespace Linea.Core.Mixed.Real
open Semantics Domain Operations GraphBase
open Cuts (U)
variable {d k : Nat} {cat : Catalog d} {B : Receiver d} {v : Val (d+B.arity)}
  {e : Val (d+k)}

structure OfferLaws (cat : Catalog d) (B : Receiver d) (v : Val (d+B.arity))
    (r : Result d B.index.isSome k) (e : Val (d+k)) : Prop where
  small : ∀ {X : D → D}, Cont X → (∀ j, valid B.index v j → U B.level (X j)) →
    U B.level (offer cat none r e (carrier B.index.isSome X))
  meet : ∀ {X : D → D} {P : Nat → D → D}, Cont X → (∀ n, Cont (P n)) →
    (∀ j, valid B.index v j → U B.level (X j)) →
    (∀ n j, valid B.index v j → U B.level (P n j)) →
    (∀ j, valid B.index v j → ∀ z, H z (X j) ↔ ∀ n, H z (P n j)) → ∀ x,
    H x (offer cat none r e (carrier B.index.isSome X)) ↔
      ∀ n, H x (offer cat none r e (carrier B.index.isSome (P n)))
  action : ∀ {i : Intro d} {S g x : D} {X : D → D}, i ∈ B.intros →
    (∀ j, valid B.index v j → U i.level (atArg B.index.isSome S j)) →
    Cont X → (∀ j, valid B.index v j → U B.level (X j)) →
    (∀ j, valid B.index v j → ∀ y, H y (atArg B.index.isSome S j) →
      H (app (atArg B.index.isSome g j) y) (X j)) →
    H x (offer cat (some i.level) r e S) →
    H (MapGraph.act cat i.level r e S g x) (offer cat none r e (carrier B.index.isSome X))

theorem OfferLaws.fixed {a : Term (d+k)} (h : U B.level (den a e)) :
    OfferLaws cat B v (.fixed a) e where
  small _ _ := h
  meet _ _ _ _ _ _ := ⟨fun hx _ => hx, fun hx => hx 0⟩
  action _ _ _ _ _ hx := hx

private theorem direct_eq {b : Bool} (i : Index d b k) (e : Val (d+k)) (g x : D) :
    MapGraph.direct i e g x = app (atArg b g (GraphCode.index i e)) x := by
  cases i <;> rfl

theorem OfferLaws.direct {i : Index d B.index.isSome k}
    (h : valid B.index v (GraphCode.index i e)) : OfferLaws cat B v (.direct i) e where
  small hc hX := by
    rw [offer,at_carrier hc h]
    exact hX _ h
  meet hc hp _ _ meet x := by
    simp only [offer,at_carrier hc h,at_carrier (hp _) h]
    exact meet _ h x
  action _ _ hc _ hg hx := by
    rw [offer,at_carrier hc h,MapGraph.act,direct_eq]
    exact hg _ h _ hx

private theorem arrowH {a x : D} {f : D → D} (hc : Cont f)
    (s : Sorted (node .pi a (lam f))) :
    H x (node .pi a (lam f)) ↔ ∀ y, H y a → H (app x y) (f y) := by
  obtain ⟨g,h⟩ := invert s
  simpa only [F,dom,beta hc] using (readG (t := x) (.pi rfl g h : Top _ _))

theorem OfferLaws.request {a : Term (d+k)} {q : Grade}
    {rest : Result d B.index.isSome (k+1)}
    (ha : U B.level (den a e))
    (next : ∀ y, H y (den a e) → OfferLaws cat B v rest (push e y)) :
    OfferLaws cat B v (.request q a rest) e := by
  have cont' (source : Option Nat) (X : D) :
      Cont fun y => offer cat source rest (push e y) X :=
    offer_cont cat source rest ((Vary.cst e).more .id) (.cst _)
  have small {X : D → D} (hc : Cont X) (hX : ∀ j, valid B.index v j → U B.level (X j)) :
      U B.level (offer cat none (.request q a rest) e (carrier B.index.isSome X)) :=
    enter (.pi (C := fun y => dom (offer cat none rest (push e y) (carrier B.index.isSome X)))
      rfl ha.graph fun y hy => by
        rw [beta (cont' _ _)]
        exact ((next y hy).small hc hX).graph)
  have iff' {X : D → D} (hc : Cont X) (hX : ∀ j, valid B.index v j → U B.level (X j)) (x : D) :=
    arrowH (x := x) (a := den a e) (cont' none (carrier B.index.isSome X))
      (raiseG (small hc hX).graph (fun _ _ => trivial))
  refine ⟨small,?_,?_⟩
  · intro X P hc hp hX hP meet x
    constructor
    · intro hx n
      apply (iff' (hp n) (hP n) x).mpr
      exact fun y hy => ((next y hy).meet hc hp hX hP meet _).mp ((iff' hc hX x).mp hx y hy) n
    · intro hx
      apply (iff' hc hX x).mpr
      exact fun y hy => ((next y hy).meet hc hp hX hP meet _).mpr
        fun n => (iff' (hp n) (hP n) x).mp (hx n) y hy
  · intro i S g x X hi hS hc hX hg hx
    apply (iff' hc hX _).mpr
    intro y hy
    rw [MapGraph.act,beta (MapGraph.act_cont cat i.level rest ((Vary.cst e).more .id)
      (.cst S) (.cst g) ((Cont.cst x).ap .id))]
    exact (next y hy).action hi hS hc hX hg
      ((arrowH (a := den a e) (cont' (some i.level) S) (sortedOf hx)).mp hx y hy)

end Linea.Core.Mixed.Real
