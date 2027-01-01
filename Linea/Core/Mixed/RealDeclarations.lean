import Linea.Core.Mixed.RealData

/-! The generated constructors and eliminators use the mixed operation
lookup. Only the interpretation of the family itself and the earlier
entries are needed to verify their membership. -/
namespace Linea.Core.Mixed.Real
open Semantics GraphBase GraphBuild GraphCode Operations
open Domain (D Val H app)
variable {d : Nat} {F : Family d} {g : Val d}

private def SmallAt (F : Family d) (g : Val d) :=
  ∀ {v : Val (d+F.arity)}, Fits g F.params v → Small F.universeLevel F.ctors v

private theorem family_intro (sm : SmallAt F g) (s : Sorted (den F.familyType g)) :
    H (interp F g) (den F.familyType g) := by
  apply opened s
  intro v fit sv
  rw [evaluated GraphCode.laws _ fit]
  have small := sm fit
  generalize F.ctors = cs at small ⊢
  generalize F.index = idx at cs sv ⊢
  cases idx <;> exact forkType GraphCode.laws _ cs small sv

private theorem ctor_intro (sm : SmallAt F g)
    (shared : g (Slot.decl (n := 0) F.key.level) = interp F g)
    (c : F.Ctor) (posn : F.ctors[pos F c]? = some c)
    (s : Sorted (den (F.constructorType c) g)) :
    H (ctor F c) (den (F.constructorType c) g) := by
  apply opened s
  intro v fit sv
  rw [ctor, GraphBuild.ignore]
  have h := headDen fit F.key
  rw [shared,evaluated GraphCode.laws _ fit] at h
  apply fieldsIntro GraphCode.laws _ h sv (makeCont _ _)
  intro i z hz
  exact (GraphCode.laws.decode (sm fit) i _).mpr ⟨c,_,z,posn,hz,rfl⟩

private theorem discardSucc (n : Nat) (f : D) :
    Operations.discard (n+1) f = Operations.discard n (Operations.discard 1 f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Operations.discard, ih]; rfl

private theorem elim_intro {r : Rule d} (sm : SmallAt r.owner g)
    (shared : g (Slot.decl (n := 0) r.owner.key.level) = interp r.owner g)
    (cs : ∀ c ∈ r.owner.ctors, g (Slot.decl (n := 0) c.key.level) = ctor r.owner c)
    (tags : ∀ c j, r.owner.ctors[j]? = some c → pos r.owner c = j)
    (s : Sorted (den r.scheme.eliminatorType g)) :
    H (elim r.owner) (den r.scheme.eliminatorType g) := by
  apply opened s
  intro v fit sv
  rw [elim, discardSucc, GraphBuild.ignore]
  apply GraphAction.realize GraphCode.laws r.scheme v sv
  · intro i
    have h := headDen (F := r.owner) fit r.owner.key
    rw [shared, evaluated GraphCode.laws r.owner fit] at h
    exact (show (if r.owner.index.isSome then app (den (r.owner.head r.owner.key) v) i
      else den (r.owner.head r.owner.key) v) = _ from by
        rw [h]; exact forkRead GraphCode.laws _ _ i)
  · intro c mc
    have h := headDen (F := r.owner) fit c.key
    rw [cs c mc, ctor, GraphBuild.ignore] at h
    exact h
  · exact sm fit
  · exact tags

variable {ds : Library d} {codes : Val d} {a : Instance d}

theorem dataReal (ok : admit ds = true) (m : a ∈ catalog ds)
    (dc : DataCodes ds (world ds codes)) {k : Key d} {T : Term d} (row : (k,T) ∈ a.family.entries)
    (p : Prior (types ds) (world ds codes) a.family.key.level)
    (s : Sorted (den T (world ds codes))) :
    H (world ds codes (Slot.decl (n := 0) k.level)) (den T (world ds codes)) := by
  have sm : SmallAt a.family (world ds codes) := fun fit => small ok m p fit
  have shared := dc a m
  have tag := positions (loaded ok) m
  obtain ⟨cs,es⟩ := (pinned (codes := codes)).data (loaded ok) a m
  rw [Family.entries,List.mem_append,List.mem_cons] at row
  rcases row with (eq|row)|row
  · cases eq
    rw [shared]
    exact family_intro sm s
  · obtain ⟨c,mc,eq⟩ := List.mem_map.mp row
    cases eq
    rw [cs c mc]
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp mc
    have hit : a.family.ctors[j]? = some c := List.getElem?_eq_some_iff.mpr ⟨hj,eq⟩
    exact ctor_intro sm shared c (by rw [tag c j hit]; exact hit) s
  · obtain ⟨r,mr,eq⟩ := List.mem_map.mp row
    unfold Rule.entry at eq
    cases eq
    rw [es r mr]
    rw [← a.family.owns mr] at sm shared cs tag
    exact elim_intro (r := r) sm shared cs tag s

end Linea.Core.Mixed.Real
