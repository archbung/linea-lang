import Linea.Core.Mixed.NormOpsBase
import Linea.Core.Mixed.NormOpsSat
import Linea.Core.Mixed.NormResultIndices
import Linea.Core.Mixed.NormCut
import Linea.Core.Mixed.NormData

/-! Translate the optional index between the receiver signature, its
semantic domain and the graded spine consumed by a method. -/
namespace Linea.Core.Mixed.Marked.Ops
open Dispatch
variable {d k n m : Nat} {ds : Library d} {M : Atoms ds} {b : Bool}
  {s : Subst (d+k) (d+n)} {a : Option (Term (d+k))} {r : Ren (d+n) (d+m)}

def opt : Index d b n → Option (Term (d+n))
  | .none => none
  | .atTerm x => some x

theorem goodDomain {i : Index d a.isSome n} (hi : GoodAt M s a i) :
    indexDomain M a.isSome ((a.getD (.univ 0)).subst s) id (opt i) := by
  cases a <;> cases i <;> simp only [indexDomain,opt,Term.rename_id] <;> exact hi

theorem fromDomain {i : Option (Term (d+m))}
    (hi : indexDomain M a.isSome ((a.getD (.univ 0)).subst s) r i) :
    ∃ j : Index d a.isSome m, i = opt j ∧ GoodAt M (fun x => (s x).rename r) a j := by
  cases a <;> cases i <;> simp only [indexDomain] at hi
  · exact ⟨.none,rfl,trivial⟩
  · contradiction
  · contradiction
  · rename_i A x
    rw [Term.rename_subst] at hi
    exact ⟨.atTerm x,rfl,hi⟩

theorem useIndex (i : Index d b n) (R : Term (d+n)) :
    atIndex R (opt i) = applyArgs R (suffix i) := by cases i <;> rfl

theorem useEnv (i : Index d b n) (s : Subst (d+k) (d+n)) :
    methodSubstAt (d := d) b s (opt i) = Observation.extend s i := by cases i <;> rfl

theorem indexSN {i : Index d a.isSome n} (hi : GoodAt M s a i) :
    ∀ z ∈ suffix i, StronglyNormalizing (program ds) z.2 := by
  cases a <;> cases i
  · simp [suffix]
  · intro z hz
    rw [suffix,List.mem_singleton] at hz
    subst z
    exact Comp.sn hi

theorem uniformGrades (p : Parameters d k) (s : Subst (d+k) (d+n)) :
    (uniform .zero (p.values s)).map Prod.fst = List.replicate k .zero := by
  rw [uniform,List.map_map]
  conv => rhs; arg 1; rw [← valuesLen p s]
  generalize p.values s = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.length_cons,List.replicate_succ,← ih]; rfl

theorem paramsSN {p : Parameters d k} (hp : ParamComp M p s) :
    ∀ z ∈ uniform .zero (p.values s), StronglyNormalizing (program ds) z.2 := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  exact hp.sn x hx

theorem suffixGrades (i : Index d b n) :
    (suffix i).map Prod.fst = if b then [.zero] else [] := by cases i <;> rfl

theorem observerPrefix (p : Parameters d k) (s : Subst (d+k) (d+n)) (i : Index d b n) :
    (uniform .zero (p.values s) ++ suffix i).map Prod.fst =
      List.replicate (depth k b) .zero := by
  rw [List.map_append,uniformGrades,suffixGrades]
  cases b
  · exact List.append_nil _
  · exact (List.replicate_succ' ..).symm

theorem slotSN {α : Type} {ms : List α} {fs : Args (d+n)} {q : Grade}
    (hf : fs.map Prod.fst = List.replicate ms.length q)
    (steps : ∀ a j, ms[j]? = some a → StronglyNormalizing (program ds) (arg fs j)) :
    ∀ z ∈ fs, StronglyNormalizing (program ds) z.2 := by
  intro z hz
  have len : fs.length = ms.length := by simpa using congrArg List.length hf
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hz
  have h := steps _ j (List.getElem?_eq_getElem (by omega))
  rw [arg,List.getElem?_eq_getElem hj] at h
  exact h

theorem renArgs (key : Key d) (xs : Args (d+n)) (hr : LocalRen r) :
    (applyArgs key.term xs).rename r = applyArgs key.term (renameArgs r xs) := by
  rw [Term.rename_eq_subst,apply_subst,Key.term,Term.subst_decl hr.fixed.images]
  simp only [renameArgs,replace,Term.rename_eq_subst]
  rfl

theorem renGrades (fs : Args (d+n)) (r : Ren (d+n) (d+m)) :
    (renameArgs r fs).map Prod.fst = fs.map Prod.fst := by rw [renameArgs,List.map_map]; rfl

theorem renArg (fs : Args (d+n)) (j : Nat) (r : Ren (d+n) (d+m)) :
    arg (renameArgs r fs) j = (arg fs j).rename r := by
  rw [renameArgs,arg,List.getElem?_map,arg]
  cases fs[j]? <;> rfl

theorem renParams (p : Parameters d k) (s : Subst (d+k) (d+n)) (r : Ren (d+n) (d+m)) :
    renameArgs r (uniform .zero (p.values s)) =
      uniform .zero (p.values (fun j => (s j).rename r)) := by
  rw [← valuesMove,uniform,uniform,renameArgs,List.map_map,List.map_map]
  rfl

theorem renExtend (s : Subst (d+k) (d+n)) (i : Index d b n) (r : Ren (d+n) (d+m)) :
    methodSubstAt (d := d) b (fun j => (s j).rename r) ((opt i).map (Term.rename r)) =
      fun j => (Observation.extend s i j).rename r := by
  cases i with
  | none => rfl
  | atTerm => funext j; cases j using Fin.cases <;> rfl

end Linea.Core.Mixed.Marked.Ops
