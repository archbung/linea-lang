import Linea.Core.Semantics.Introduction
import Linea.Core.Semantics.Stability
import Linea.Core.Semantics.Elimination
import Linea.Core.Semantics.Codes

/-! real assembles the valuation of an admitted table from the
introduction and elimination proofs. noBottom applies it to a closed type. -/
namespace Linea.Core.Semantics

namespace GraphReal
open GraphBase GraphBuild GraphCode Operations GraphStable
open Domain (D Val H app atom)

variable {d : Nat} {ds : Library d} {F : Family d}

def vals (ds : Library d) := Meaning.world ds (codes ds)

theorem pinned : Pinned ds (n := 0) (codes ds) (vals ds) := Meaning.pin

theorem family (ok : ds.admit = true) (m : F ∈ ds) :
    vals ds (Slot.decl (n := 0) F.key.level) = interp F (vals ds) :=
  (pinned _).trans ((getType (Library.loaded ok) m).trans (stable ok m))

theorem constructor (ok : ds.load = true) (m : F ∈ ds) {c : F.Ctor} (mc : c ∈ F.ctors) :
    vals ds (Slot.decl (n := 0) c.key.level) = ctor F c :=
  (pinned _).trans (getCtor ok m mc)

theorem eliminator (ok : ds.load = true) (m : F ∈ ds) {r : Rule d} (mr : r ∈ F.rules) :
    vals ds (Slot.decl (n := 0) r.key.level) = elim r.owner :=
  (pinned _).trans (getElim ok m mr)

private theorem blockOrder (ok : ds.load = true) (m : F ∈ ds) :
    (Dispatch.keys F).Pairwise (· < ·) := by
  have ordered : (ds.flatMap Dispatch.keys).Pairwise (· < ·) := by
    unfold Dispatch.keys
    rw [← List.map_flatMap, show ds.flatMap Family.entries = ds.entries from rfl,
      (Library.layout ok).1]
    suffices ∀ n, (List.range n).Pairwise (· < ·) from this d
    intro n
    induction n with
    | zero => exact .nil
    | succ n ih =>
      rw [List.range_succ,List.pairwise_append]
      refine ⟨ih,.cons (by simp) .nil,?_⟩
      intro i hi j hj
      obtain rfl := List.mem_singleton.mp hj
      exact List.mem_range.mp hi
  clear ok
  induction ds with
  | nil => contradiction
  | cons G ds ih =>
    rw [List.flatMap_cons,List.pairwise_append] at ordered
    rcases List.mem_cons.mp m with rfl | p
    · exact ordered.1
    · exact ih p ordered.2.1

theorem first (ok : ds.load = true) (m : F ∈ ds) {k : Key d} {T : Term d}
    (row : (k,T) ∈ F.entries) : F.key.level.val ≤ k.level.val := by
  have h := blockOrder ok m
  have mem : k.level.val ∈ Dispatch.keys F := List.mem_map_of_mem (f := fun e => e.1.level.val) row
  rw [Dispatch.layout,List.cons_append] at h mem
  rcases List.mem_cons.mp mem with eq | tail
  · exact Nat.le_of_eq eq.symm
  · exact Nat.le_of_lt ((List.pairwise_cons.mp h).1 _ tail)

theorem positions (ok : ds.load = true) (m : F ∈ ds)
    (c : F.Ctor) (j : Nat) (h : F.ctors[j]? = some c) : pos F c = j := by
  have nd : (F.ctors.map (fun a => a.key.level.val)).Nodup := by
    have t := (blockOrder ok m).imp (fun lt => Nat.ne_of_lt lt)
    rw [Dispatch.layout,List.pairwise_append,List.pairwise_cons] at t
    exact t.1.2
  unfold pos
  clear ok m
  generalize F.ctors = cs at *
  induction cs generalizing j with
  | nil => contradiction
  | cons a cs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rw [List.findIdx_cons]
    cases j with
    | zero =>
      cases h
      rw [ite_eq_left (show (c.key.level.val == c.key.level.val) = true from Nat.beq_refl _)]
    | succ j =>
      have hj : cs[j]? = some c := h
      have ne : ¬(a.key.level.val == c.key.level.val) = true := fun e =>
        nd.1 (List.mem_map.mpr ⟨_,List.mem_of_getElem? hj,(Nat.eq_of_beq_eq_true e).symm⟩)
      rw [ite_eq_right ne, ih j hj nd.2]

private theorem discardSucc (n : Nat) (f : D) :
    Operations.discard (n+1) f = Operations.discard n (Operations.discard 1 f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Operations.discard, ih]; rfl

theorem elimIntro (laws : Laws) (ok : ds.admit = true) {r : Rule d} (m : r.owner ∈ ds)
    (p : Prior ds.types (vals ds) r.owner.key.level)
    (s : Sorted (den r.scheme.eliminatorType (vals ds))) :
    H (elim r.owner) (den r.scheme.eliminatorType (vals ds)) := by
  apply opened s
  intro v fit sv
  rw [elim, discardSucc, GraphBuild.ignore]
  apply GraphAction.realize laws r.scheme v sv
  · intro i
    have h := headDen (F := r.owner) fit r.owner.key
    rw [family ok m, evaluated laws r.owner fit] at h
    exact (show (if r.owner.index.isSome then app (den (r.owner.head r.owner.key) v) i
      else den (r.owner.head r.owner.key) v) = _ from by
        rw [h]; exact forkRead laws _ _ i)
  · intro c mc
    have h := headDen (F := r.owner) fit c.key
    rw [constructor (Library.loaded ok) m mc, ctor, GraphBuild.ignore] at h
    exact h
  · exact GraphTypes.small (F := r.owner) ok m p fit
  · exact positions (F := r.owner) (Library.loaded ok) m

theorem rowReal (laws : Laws) (ok : ds.admit = true) (m : F ∈ ds)
    {k : Key d} {T : Term d} (row : (k,T) ∈ F.entries)
    (p : Prior ds.types (vals ds) k.level)
    (s : Sorted (den T (vals ds))) :
    H (vals ds (Slot.decl (n := 0) k.level)) (den T (vals ds)) := by
  have load := Library.loaded ok
  have prior : Prior ds.types (vals ds) F.key.level :=
    fun i lt => p i (Nat.lt_of_lt_of_le lt (first load m row))
  rw [Family.entries,List.mem_append,List.mem_cons] at row
  rcases row with (eq|row)|row
  · cases eq
    rw [family ok m]
    exact familyIntro laws ok m prior s
  · obtain ⟨c,mc,eq⟩ := List.mem_map.mp row
    cases eq
    rw [constructor load m mc]
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp mc
    have hit : F.ctors[j]? = some c := List.getElem?_eq_some_iff.mpr ⟨hj,eq⟩
    exact ctorIntro laws ok m prior (family ok m) c (by rw [positions load m c j hit]; exact hit) s
  · obtain ⟨r,mr,eq⟩ := List.mem_map.mp row
    unfold Rule.entry at eq
    cases eq
    rw [eliminator load m mr]
    have own := F.owns mr
    subst F
    exact elimIntro laws ok m prior s

/-- At each declaration, earlier values justify the generated type.
rowReal then supplies a member for the family, constructor or eliminator. -/
theorem allReal (laws : Laws) (ok : ds.admit = true) : Real ds.types (vals ds) := by
  suffices ∀ n, ∀ i : Fin d, i.rev.val < n → H (vals ds i) (den (ds.types i) (vals ds)) from
    fun i => this d i i.rev.isLt
  intro n
  induction n with
  | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    intro i less
    have load := Library.loaded ok
    have prior : Prior ds.types (vals ds) i.rev :=
      fun j lt => ih j (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ less))
    have sorted := GraphTypes.slot load i prior
    obtain ⟨k,T,entry,rfl⟩ := Library.covers load i
    have atKey : ds.types (Slot.decl (n := 0) k.level) = T := Library.entry load entry
    rw [atKey] at sorted ⊢
    rw [show (Slot.decl (n := 0) k.level).rev = k.level from by
      apply Fin.ext; simp only [Slot.decl, Fin.rev]; omega] at prior
    obtain ⟨F,m,row⟩ := List.mem_flatMap.mp entry
    exact rowReal laws ok m row prior sorted

end GraphReal

namespace GraphReal
open Operations GraphBase GraphCode GraphBuild
open Domain (D Val H app atom)

variable {d n m : Nat} {ds : Library d}

/-- Admission alone fixes a simultaneous graph valuation satisfying
every generated slot. The interpretation forgets grades. -/
theorem real (ok : ds.admit = true) : Real ds.types (vals ds) :=
  allReal GraphCode.laws ok

/-- No term closed over the admitted table can produce an inhabitant of
every type in a universe. Meaning.noBottom uses an empty equality type. -/
theorem noBottom (ok : ds.admit = true) (i : Nat) (q : Grade) (t : Term d) :
    ¬ Typed ds (n := 0) ds.types t (.pi q (.univ i) (.var 0)) :=
  Meaning.noBottom (Library.loaded ok) (real ok) i q t

theorem closed (ok : ds.admit = true) {t a : Term d}
    (h : Typed ds (n := 0) ds.types t a) :
    H (den t (vals ds)) (den a (vals ds)) :=
  fundamental (Library.loaded ok) h pinned (real ok)

theorem head (ok : ds.admit = true) {F : Family d} (m : F ∈ ds)
    {v : Val (d+F.arity)} (fit : Fits (vals ds) F.params v) :
    den (F.head F.key) v = fork F.ctors v := by
  rw [headDen fit, family ok m, evaluated GraphCode.laws F fit]

theorem small (ok : ds.admit = true) {F : Family d} (m : F ∈ ds)
    {v : Val (d+F.arity)} (fit : Fits (vals ds) F.params v) :
    Small F.universeLevel F.ctors v :=
  GraphTypes.small ok m (fun i _ => real ok i) fit

end GraphReal

end Linea.Core.Semantics
