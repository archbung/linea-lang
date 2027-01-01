import Linea.Core.Mixed.MarkDispatchSat
import Linea.Core.Mixed.MarkReductionBeta

/-! The generated linear eliminator applies the selected branch to
exactly the constructor fields, omitting its erased parameters. -/
namespace Linea.Core.Mixed.Marked
open Dispatch
variable {d n k : Nat} {b : Bool} {ds : Program d} {D : Family d}
  {xs ys : Args (d+n)} {a x w : Term (d+n)}

theorem StronglyNormalizing.right {q} (h : StronglyNormalizing ds (.app q a x)) :
    StronglyNormalizing ds x := by
  generalize e : Term.app q a x = t at h
  induction h generalizing x with
  | intro t _ ih =>
    subst t
    exact .intro _ fun y s => ih _ (.appR s) rfl

theorem snSpine (h : StronglyNormalizing ds (applyArgs a xs)) :
    StronglyNormalizing ds a ∧ ∀ z ∈ xs, StronglyNormalizing ds z.2 := by
  induction xs generalizing a with
  | nil => exact ⟨h,by simp⟩
  | cons p xs ih =>
    obtain ⟨q,x⟩ := p
    obtain ⟨both,tail⟩ := ih (a := .app q a x) h
    refine ⟨both.left,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|mem
    · exact both.right
    · exact tail z mem

private theorem linearSupply {fs : Fields d b k} (nr : fs.recursive = false)
    (grade : D.scrut = .one) (e : xs.map Prod.fst = fieldGrades fs)
    (s : Subst (d+k) (d+n)) (m : Term (d+n)) :
    supply D a m s fs xs = applyArgs m xs := by
  induction fs generalizing xs m with
  | result => cases xs <;> first | contradiction | rfl
  | child => contradiction
  | field q t fs ih =>
    cases xs with
    | nil => contradiction
    | cons p xs =>
      obtain ⟨u,x⟩ := p
      obtain ⟨rfl,tail⟩ := List.cons.inj e
      rw [supply, Family.fieldGrade,grade,show Grade.one.times u = u by cases u <;> rfl]
      exact ih nr tail _ _

theorem dispatchData {P : Pred (d+n)} {slot : Key d × ElimMode}
    {pre sel : Args (d+n)} {ms : List (Term (d+n))}
    (hd : lookup ds slot.1.level = some (dataCode (.mk D slot)))
    (grade : slot.2.grade = .one) (mg : D.methodGrade = .one)
    (nr : ∀ a ∈ D.ctors, a.fields.recursive = false)
    (hp : pre.map Prod.fst = List.replicate (D.arity+1) Grade.zero)
    (hm : ms.length = D.ctors.length)
    (hi : sel.map Prod.fst = if D.index.isSome then [.zero] else [])
    (sp : ∀ z ∈ pre, StronglyNormalizing ds z.2)
    (sm : ∀ m ∈ ms, StronglyNormalizing ds m)
    (si : ∀ z ∈ sel, StronglyNormalizing ds z.2)
    (sw : StronglyNormalizing ds w) (cx : Candidate ds P)
    (roots : ∀ (i : Nat) (a : D.Ctor) m (ys : Args (d+n)), D.ctors[i]? = some a → ms[i]? = some m →
      pick D a.key.level = some a → ys.map Prod.fst = ctorGrades D a →
      Steps ds w (applyArgs (head a.key.level) ys) → P (applyArgs m (ys.drop D.arity))) :
    P (.app .one (applyArgs (many .one (applyArgs slot.1.term pre) ms) sel) w) := by
  let r := Rule.mk D slot
  let xs := pre ++ uniform .one ms ++ sel
  have gs : (uniform .one ms).map Prod.fst = List.replicate D.ctors.length Grade.one := by
    rw [← hm]
    clear sm hm roots
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      rw [List.length_cons,List.replicate_succ,← ih]
      rfl
  have g : xs.map Prod.fst = elimGrades D := by
    unfold xs
    rw [List.map_append,List.map_append,hp,gs,hi,elimGrades,mg]
  have sn : ∀ z ∈ xs, StronglyNormalizing ds z.2 := by
    intro z hz
    rcases List.mem_append.mp hz with h|h
    · rcases List.mem_append.mp h with hp|hm
      · exact sp _ hp
      · obtain ⟨m,t,rfl⟩ := List.mem_map.mp hm
        exact sm m t
    · exact si z h
  rw [many,← Dispatch.append,← Dispatch.append,← List.append_assoc]
  conv => arg 1; arg 1; rw [← grade]
  refine saturated (r := dataCode r) (xs := xs) hd
    (by change _ = (elimGrades D).length; rw [← g,List.length_map]) sn sw cx ?_
  intro arm ys hit grades path
  rw [select_dataCode] at hit
  obtain ⟨a,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  change pick D a.key.level = some a at found
  change ys.map Prod.fst = ctorGrades D a at grades
  let i := D.ctors.findIdx (fun c => c.key.level.val == a.key.level.val)
  have atI : D.ctors[i]? = some a := by rwa [pick,List.find?_eq_getElem?_findIdx] at found
  have bound : i < ms.length := by
    rw [hm]
    obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp atI
    exact bound
  have len : pre.length = D.arity+1 := by simpa using congrArg List.length hp
  have selM : arg xs (D.arity+1+i) = ms[i] := by
    unfold xs
    rw [List.append_assoc,arg,List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left]
    unfold uniform
    rw [List.getElem?_append_left (by simpa),List.getElem?_map,List.getElem?_eq_getElem bound]
    rfl
  have fg : (ys.drop D.arity).map Prod.fst = fieldGrades a.fields := by
    rw [List.map_drop,grades,ctorGrades]
    exact List.drop_left' (by simp)
  rw [run_dataArm r a _ _ g grades,contract]
  rw [linearSupply (D := r.scheme) (nr a (List.mem_of_getElem? atI)) grade fg]
  exact selM.symm ▸ roots i a ms[i] ys atI (List.getElem?_eq_getElem bound) found grades path

end Linea.Core.Mixed.Marked
