import Linea.Core.Mixed.NormDataModel
import Linea.Core.Mixed.NormFormation
import Linea.Core.Mixed.NormFormationPayload
import Linea.Core.Mixed.NormCtor
import Linea.Core.Mixed.NormElim

/-! Interpret a data block using only the slots preceding its family.
The mixed lookup supplies the same constructor and eliminator actions
when observations occur in ordinary fields or indices. -/
namespace Linea.Core.Mixed.Marked
open Dispatch Indexed
variable {d n : Nat} {ds : Library d} {D : Family d}

theorem stable (M : Atoms ds) : Stable ds (fun {_} => Application.interpret M) where
  conv e := (Application.compatible M).conv e
  move p h := Comp.move h p

/-- The only recursive requests concern ordinary domains. Their derivations
are produced by literal formation from earlier slots and computable parameters.
The child case of covers quantifies over every value, without assuming the goal. -/
theorem readGraph (h : admit ds = true) (hd : Declared ds D) (p : Prior (model (loaded h)) D.key.level)
    (s : Subst (d+D.arity) (d+n)) (hs : Fixed s) (hp : ParamComp (model (loaded h)) D.params s)
    (i : Index d D.index.isSome n) :
    G (model (loaded h)) (· < D.universeLevel) (indexed (HeadAt D s) i)
      (Data ds D (Application.interpret (model (loaded h))) (HeadAt D s) i) := by
  let R : Rel d := fun {_} => G (model (loaded h)) (· < D.universeLevel)
  have ci : AllFields D s (fun {_} => Application.interpret (model (loaded h))) R :=
    fun r hr _ hc => covers h hd hc p (fixedMove hs hr) (hp.move hr)
  have a : Node ds R (indexed (HeadAt D s) i)
      (Data ds D (Application.interpret (model (loaded h))) (HeadAt D s) i) :=
    .data hd hs (stable (model (loaded h))) ci (.refl _)
  exact G.baseOf (R := R) a (fun v => v)

theorem reads (h : admit ds = true) (hd : Declared ds D) (p : Prior (model (loaded h)) D.key.level) :
    Reads (model (loaded h)) D := by
  intro n s hs hp i x
  exact Comp.read ((readGraph h hd p s hs hp i).raise (fun _ _ => trivial))

theorem dataEntry (h : admit ds = true) (hd : Declared ds D) {key : Key d} {A : Term d}
    (row : (key,A) ∈ D.entries) (prior : Prior (model (loaded h)) D.key.level)
    (g : ∃ P, Top (model (loaded h)) (n := 0) A P) :
    Comp (model (loaded h)) (n := 0) key.term A := by
  have ok := loaded h
  rw [Family.entries,List.mem_append,List.mem_cons] at row
  rcases row with (e|r)|r
  · cases e
    exact familyComp _ hd (fun s hs hp i => ⟨_,readGraph h hd prior s hs hp i⟩) g
  · obtain ⟨c,hc,e⟩ := List.mem_map.mp r
    cases e
    refine introParams _ D.params (D.constructorBody c) c.key g ?_
      (ctorComp _ hd hc (reads h hd prior) (indices h hd prior))
    intro j _ r f
    rw [hd.ctor ok hc] at f
    contradiction
  · obtain ⟨r,hr,e⟩ := List.mem_map.mp r
    unfold Rule.entry at e
    cases e
    apply elimComp (hd.rule ok hr) _ _ g
    · rw [D.owns hr]
      exact hd
    · apply exposeRule
      all_goals rw [D.owns hr]
      · exact hd
      · exact reads h hd prior
      · exact indices h hd prior

end Linea.Core.Mixed.Marked
