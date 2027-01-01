import Linea.Core.Semantics.Parameters

/-! familyIntro and ctorIntro show how generated families and
constructors inhabit their graph types under the parameter assumptions. -/
namespace Linea.Core.Semantics

namespace GraphBuild
open Operations GraphBase GraphCode
open Domain (D Val H Cont app atom Vary push beta)

variable {d n k l : Nat} {b : Bool} {g : Val d} {e : Val (d+n)}
    {cs : List (Constructor d b n)}

theorem forkRead (laws : Laws) (cs : List (Constructor d b n)) (v : Val (d+n)) (i : D) :
    (if b then app (fork cs v) i else fork cs v) = code cs v (if b then i else atom .refl) := by
  unfold fork
  split
  · exact beta (laws.codeCont cs (Vary.cst v) .id) _
  · rfl

theorem forkType (laws : Laws) (idx : Option (Term (d+n)))
    (cs : List (Constructor d idx.isSome n)) (h : Small l cs e)
    (s : Sorted (den (match idx with
      | none => .univ l
      | some a => .pi .zero a (.univ l)) e)) :
    H (fork cs e) (den (match idx with
      | none => .univ l
      | some a => .pi .zero a (.univ l)) e) := by
  cases idx with
  | none => exact laws.codeU h _
  | some a =>
    apply piIntro (a := a) (b := .univ l) (q := .zero) s
    intro x _ _
    rw [show app (fork cs e) x = code cs e x from forkRead laws cs e x]
    exact laws.codeU h x

theorem indexEq (laws : Laws) {v : Val (d+k)} {t : Term (d+k)}
    (j : Index d b k) (h : den t v = fork cs e) :
    den (j.applyTo t Term.var) v = code cs e (index j v) := by
  cases j with
  | none => exact h
  | atTerm z =>
    rw [Index.applyTo, Term.subst_var, den, h]
    exact forkRead laws cs e (den z v)

theorem openBundle (k : Nat) {f : D → D} (hf : Cont f) (x : D) :
    app (bundle (k+1) f) x = bundle k (fun w => f (pair x w)) :=
  beta (bundleCont k (f := fun y w => f (pair y w)) (fun w => comp hf (.mk _ .id (.cst w)))) x

theorem fieldsIntro (laws : Laws) {v : Val (d+k)} {t : Term (d+k)}
    (fs : Fields d b k) (h : den t v = fork cs e) (s : Sorted (den (fs.ctor t) v))
    {f : D → D} (hf : Cont f)
    (intro : ∀ i p, Args (Members cs e) fs v i p → H (f p) (code cs e i)) :
    H (bundle (Dispatch.fieldGrades fs).length f) (den (fs.ctor t) v) := by
  induction fs generalizing f with
  | result j =>
    rw [Fields.ctor, indexEq laws j h]
    exact intro _ _ ⟨rfl,rfl⟩
  | field q a rest ih =>
    rw [Fields.ctor] at s ⊢
    apply piIntro s
    intro x hx hs
    rw [Dispatch.fieldGrades, List.length_cons, openBundle _ hf]
    apply ih _ hs (comp hf (.mk _ (.cst x) .id))
    · exact fun i p hp => intro i _ ⟨x,p,hx,hp,rfl⟩
    · rw [Term.weaken, Operations.rename]
      exact h
  | child q j rest ih =>
    rw [Fields.ctor] at s ⊢
    apply piIntro s
    intro x hx hs
    rw [Dispatch.fieldGrades, List.length_cons, openBundle _ hf]
    rw [indexEq laws j h] at hx
    apply ih _ hs (comp hf (.mk _ (.cst x) .id))
    · exact fun i p hp => intro i _ ⟨x,p,hx,hp,rfl⟩
    · rw [Term.weaken, Operations.rename]
      exact h

variable {ds : Families d} {F : Family d}

theorem familyIntro (laws : Laws) (ok : ds.admit = true) (m : F ∈ ds)
    (p : Prior ds.types g F.key.level) (s : Sorted (den F.familyType g)) :
    H (interp F g) (den F.familyType g) := by
  apply opened s
  intro v fit sv
  rw [evaluated laws _ fit]
  have small := GraphTypes.small ok m p fit
  generalize F.ctors = cs at small ⊢
  generalize F.index = idx at cs sv ⊢
  cases idx <;> exact forkType laws _ cs small sv

theorem ctorIntro (laws : Laws) (ok : ds.admit = true) (m : F ∈ ds)
    (p : Prior ds.types g F.key.level) (shared : g (Slot.decl (n := 0) F.key.level) = interp F g)
    (c : F.Ctor) (posn : F.ctors[pos F c]? = some c)
    (s : Sorted (den (F.constructorType c) g)) :
    H (ctor F c) (den (F.constructorType c) g) := by
  apply opened s
  intro v fit sv
  rw [ctor, ignore]
  have h := headDen fit F.key
  rw [shared,evaluated laws _ fit] at h
  apply fieldsIntro laws _ h sv (makeCont _ _)
  intro i z hz
  exact (laws.decode (GraphTypes.small ok m p fit) i _).mpr ⟨c,_,z,posn,hz,rfl⟩

end GraphBuild

end Linea.Core.Semantics
