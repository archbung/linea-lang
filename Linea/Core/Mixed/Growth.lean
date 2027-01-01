import Linea.Core.Mixed.Reduction
import Linea.Core.GrowDispatch

/-! Inserting fresh globals before the locals preserves and reflects raw
dispatch. In `step_grow`, a failed lookup on an old head still fails because
only the new keys can acquire new rules. -/
namespace Linea.Core.Mixed
open Dispatch (Args argsGrow view view_grow parameters grow_parameters)
variable {d e n : Nat} (h : d ≤ e)

theorem lookup_grow (ds : Program d) (es : Program e)
    (fresh : ∀ r ∈ es, d ≤ r.key.val) (j : Fin d) :
    lookup (grow h ds ++ es) (j.castLE h) = (lookup ds j).map (Code.grow h) := by
  have skip : lookup es (j.castLE h) = none := by
    rw [lookup,List.find?_eq_none]
    intro r hr eq
    have lt := Nat.lt_of_lt_of_le j.isLt (fresh r hr)
    exact (Nat.ne_of_lt lt) (Nat.eq_of_beq_eq_true eq).symm
  have append : lookup (grow h ds ++ es) (j.castLE h) =
      (lookup (grow h ds) (j.castLE h)).or (lookup es (j.castLE h)) := by
    rw [lookup,List.find?_append]
    rfl
  rw [append,skip,Option.or_none,lookup,grow,List.find?_map,lookup]
  rfl

theorem select_grow (r : Code d) (a : Fin d) :
    select (r.grow h) (a.castLE h) = (select r a).map (Arm.grow h) := by
  simp only [select,Code.grow,List.find?_map] <;> rfl

/-- The body can refer only to the old globals and the spine arguments.
Growing the arguments before substitution gives the same term. -/
theorem grow_run (c : Arm d) (xs ys : Args (d+n)) :
    (c.run xs ys).grow h = (c.grow h).run (argsGrow h xs) (argsGrow h ys) := by
  have fixed : Fixed (parameters c.arity (xs ++ ys)) := Subst.preserves_ofLocals _ _
  rw [Arm.run,Term.grow_subst h fixed,grow_parameters,argsGrow,List.map_append]
  rfl

private theorem fire_grow (r : Code d) (a : Fin d) (q : Grade) (xs ys : Args (d+n)) :
    fire (r.grow h) (a.castLE h) q (argsGrow h xs) (argsGrow h ys) =
      (fire r a q xs ys).map (Term.grow h) := by
  have grades (us : Args (d+n)) : (argsGrow h us).map Prod.fst = us.map Prod.fst := by
    rw [argsGrow,List.map_map]
    rfl
  rw [fire,select_grow,fire]
  cases select r a with
  | none => rfl
  | some c =>
    simp only [Option.map_some,grades,Code.grow,Arm.grow]
    split
    · exact congrArg some (grow_run h c xs ys).symm
    · rfl

theorem step_grow (ds : Program d) (es : Program e)
    (fresh : ∀ r ∈ es, d ≤ r.key.val) (x : Term (d+n)) :
    step (grow h ds ++ es) (x.grow h) = (step ds x).map (Term.grow h) := by
  cases x with
  | app q f x =>
    have spine (t : Term (d+n)) := view_grow h t []
    simp only [show argsGrow (n := n) h [] = [] from rfl] at spine
    rw [Term.grow_app,step,step,spine,spine]
    cases view (d := d) f [] with
    | none => rfl
    | some a =>
      cases view (d := d) x [] with
      | none => rfl
      | some b =>
        dsimp only [Option.map_some]
        rw [lookup_grow h ds es fresh]
        cases lookup ds a.1 with
        | none => rfl
        | some r => exact fire_grow h r b.1 q a.2 b.2
  | _ => rfl

end Linea.Core.Mixed
