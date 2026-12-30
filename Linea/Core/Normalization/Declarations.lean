import Linea.Core.Normalization.Interpretation
import Linea.Core.Normalization.Formation
import Linea.Core.Normalization.Payload
import Linea.Core.Normalization.Constructors
import Linea.Core.Normalization.Eliminators

/-! admittedBoth feeds allSlots into normalizeBoth in Candidates.
allSlots works in declaration order, using entryAction at each slot. -/
namespace Linea.Core.Reducibility.Computability
open Dispatch Indexed

variable {d n m : Nat} {ds : Library d} {D : Family d}

theorem stable (M : Atoms ds) : Stable ds (fun {_} => Application.interpret M) where
  conv e := (Application.compatible M).conv e
  move p h := Comp.move h p

abbrev actual (h : ds.admit = true) := model (Library.loaded h)

/-- The only recursive requests concern ordinary domains. Their derivations
are produced by literal formation from earlier slots and computable parameters.
The child case of covers quantifies over every value, without assuming the goal. -/
theorem readGraph (h : ds.admit = true) (hd : D ∈ ds) (p : Prior (actual h) D)
    (s : Subst (d+D.arity) (d+n)) (hs : Fixed s) (hp : ParamComp (actual h) D.params s)
    (i : Index d D.index.isSome n) :
    G (actual h) (· < D.universeLevel) (indexed (HeadAt D s) i)
      (Data ds D (Application.interpret (actual h)) (HeadAt D s) i) := by
  let R : Rel d := fun {_} => G (actual h) (· < D.universeLevel)
  have ci : AllFields D s (fun {_} => Application.interpret (actual h)) R :=
    fun r hr _ hc => covers h hd hc p (fixedMove hs hr) (hp.move hr)
  have a : Node ds R (indexed (HeadAt D s) i)
      (Data ds D (Application.interpret (actual h)) (HeadAt D s) i) :=
    .data hd hs (stable (actual h)) ci (.refl _)
  exact G.baseOf (R := R) a (fun v => v)

theorem reads (h : ds.admit = true) (hd : D ∈ ds) (p : Prior (actual h) D) :
    Reads (actual h) D := by
  intro n s hs hp i x
  exact Comp.read ((readGraph h hd p s hs hp i).raise (fun _ _ => trivial))

theorem entryAction (h : ds.admit = true) {key : Key d} {A : Term d}
    (mem : (key,A) ∈ ds.entries)
    (prior : ∀ i : Fin d, i.rev.val < key.level.val →
      Comp (actual h) (n := 0) (.var i) (ds.types i))
    (g : ∃ P, Top (actual h) (n := 0) A P) :
    Comp (actual h) (n := 0) key.term A := by
  have ok := Library.loaded h
  obtain ⟨D,hd,row⟩ := List.mem_flatMap.mp mem
  rw [Family.entries,List.mem_append,List.mem_cons] at row
  rcases row with (e|r)|r
  · cases e
    exact familyComp _ hd (fun s hs hp i => ⟨_,readGraph h hd prior s hs hp i⟩) g
  · obtain ⟨c,hc,e⟩ := List.mem_map.mp r
    cases e
    have p : Prior (actual h) D :=
      fun i lt => prior i (Nat.lt_trans lt (family_lt_ctor ok hd hc))
    refine introParams _ D.params (D.constructorBody c) c.key g ?_
      (ctorComp _ hd hc (reads h hd p) (indices h hd p))
    intro j _ r f
    rw [disjoint ok hd (.tail _ (List.mem_map.mpr ⟨c,hc,rfl⟩))] at f
    contradiction
  · obtain ⟨r,hr,e⟩ := List.mem_map.mp r
    unfold Rule.entry at e
    cases e
    have p : Prior (actual h) D :=
      fun i lt => prior i (Nat.lt_trans lt (family_lt_rule ok hd hr))
    apply elimComp (found ok hd hr) _ g
    apply exposeRule
    all_goals rw [D.owns hr]
    · exact hd
    · exact reads h hd p
    · exact indices h hd p

/-- Induct on declaration order (the reverse of variable order).
First interpret a slot's type using earlier entries, then prove its action. -/
theorem allSlots (h : ds.admit = true) : Declarations (actual h) := by
  let M := actual h
  have ok := Library.loaded h
  suffices all : ∀ k, ∀ i : Fin d, i.rev.val < k →
      Comp M (n := 0) (.var i) (ds.types i) from fun i => all d i i.rev.isLt
  intro k
  induction k with
  | zero => exact fun _ lt => (Nat.not_lt_zero _ lt).elim
  | succ k ih =>
    intro i lt
    have prior : ∀ l : Fin d, l.rev.val < i.rev.val →
        Comp M (n := 0) (.var l) (ds.types l) :=
      fun l h => ih l (Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ lt))
    obtain ⟨scope,j,typed⟩ := Library.sorted_entry ok i
    have earlierComputable : Restricted M (n := 0) (m := 0) ds.types Term.var (earlier i.rev) := by
      intro l p
      rw [Term.subst_var]
      exact prior l ((Library.earlier_slot i.rev l).mp p)
    have typeComputable :=
      literal (Literal.derives (d := d) (n := 0) typed) scope earlierComputable
    rw [Term.subst_var,Term.subst_var] at typeComputable
    obtain ⟨key,U,mem,rfl⟩ := Library.covers ok i
    have atKey : ds.types (Slot.decl (n := 0) key.level) = U := Library.entry ok mem
    rw [atKey] at typeComputable ⊢
    have level : (Slot.decl (n := 0) key.level).rev = key.level := by
      apply Fin.ext
      simp only [Fin.rev,Slot.decl]
      omega
    rw [level] at prior
    exact entryAction h mem prior ⟨_,typeComputable.graph.raise (fun _ _ => trivial)⟩

theorem admittedSN (h : ds.admit = true) : Checker.TypedSN ds := typedSN (allSlots h)

theorem admittedBoth (h : ds.admit = true) {l : Locals d n} {t A : Term (d+n)}
    (v : Checker.Valid ds l) (a : Checker.Typing ds l t A) :
    StronglyNormalizing ds t ∧ StronglyNormalizing ds A :=
  normalizeBoth (allSlots h) v a

end Linea.Core.Reducibility.Computability
