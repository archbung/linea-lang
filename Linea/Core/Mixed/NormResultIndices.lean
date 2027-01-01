import Linea.Core.Mixed.NormFormationParams
import Linea.Core.Mixed.NormCoverMethods

/-! An observation keeps the original receiver index domain. A reply can
choose any computable index there, also under a local renaming. -/
namespace Linea.Core.Mixed.Marked
variable {d k n m u : Nat} {ds : Library d} {M : Atoms ds} {b : Bool}
  {J S : Term (d+n)} {r : Ren (d+n) (d+m)}

def indexDomain (M : Atoms ds) (b : Bool) (J : Term (d+n)) : Indices d n :=
  fun r i => match b, i with
    | true, some x => Comp M x (J.rename r)
    | false, none => True
    | _, _ => False

def actualIndices (M : Atoms ds) (B : Receiver d) (s : Subst (d+B.arity) (d+n)) :
    Indices d n :=
  indexDomain M B.index.isSome ((B.index.getD (.univ 0)).subst s)

theorem indexDomain_move (M : Atoms ds) (b : Bool) (J : Term (d+n)) (r : Ren (d+n) (d+m)) :
    @Eq (Indices d m) (Indices.move (indexDomain M b J) r) (indexDomain M b (J.rename r)) := by
  funext l s i
  simp only [Indices.move,indexDomain,Term.rename_rename,Function.comp_def]

theorem seedMove (h : Comp M S (seedTy b J u)) (hr : LocalRen r) :
    Comp M (S.rename r) (seedTy b (J.rename r) u) := by
  cases b <;> exact h.move hr

theorem seedForm (h : Comp M S (seedTy b J u)) {i : Option (Term (d+n))}
    (hi : indexDomain M b J id i) : (actual M).Form (atIndex S i) := by
  cases b <;> cases i <;> simp only [indexDomain,Term.rename_id] at hi
  · exact h.form
  · exact Comp.form (Comp.apply (b := .univ u) h hi)

theorem domainSmall {A : Term (d+n)} {l : Nat} (h : Comp M A (.univ l)) (le : l ≤ u) :
    DomainCover (actual M) (fun {_} => G M (· < u)) A :=
  fun _ hr => G.raise (Comp.graph (h.move hr)) (fun _ lt => Nat.lt_of_lt_of_le lt le)

private theorem canonical {A : Term (d+n)} (h : (actual M).Form A) :
    Top M A (fun x => Comp M x A) := by
  obtain ⟨_,P,g⟩ := h
  have e : (fun x => Comp M x A) = P := funext fun _ => propext (Comp.read g)
  exact e.symm ▸ g

theorem formedPi {A : Term (d+n)} {B : Term (d+(n+1))} {q : Grade}
    (ha : (actual M).Form A)
    (hb : ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → ∀ y, Comp M y (A.rename r) →
      (actual M).Form ((B.rename (Ren.lift r)).instantiate y)) :
    (actual M).Form (.pi q A B) := by
  have w := LocalRen.weaken (n := n) (d := d)
  have fresh := hb _ w _ (((actual M).cand ((actual M).move w ha)).loc 0)
  have e : (B.rename (Ren.lift Fin.succ)).instantiate (.var 0) = B := by
    rw [Term.instantiate,Term.subst_rename]
    refine Eq.trans ?_ B.subst_var
    apply congrArg (fun r => B.subst r)
    funext i
    cases i using Fin.cases <;> rfl
  change (actual M).Form (n := n+1) ((B.rename (Ren.lift Fin.succ)).instantiate (.var 0)) at fresh
  rw [e] at fresh
  exact ⟨snPi q ha.1 fresh.1,_,.pi (D := dom M A) (R := cod M B) (.refl _)
    (fun _ hr => canonical ((actual M).move hr ha))
    (fun r hr y hy => canonical (hb r hr y hy))⟩

end Linea.Core.Mixed.Marked
