import Linea.Core.Mixed.MoveCompile
import Linea.Core.Mixed.SpecAction

/-! `compile_map` specializes the bodies of every generated arm while
keeping their dispatch slots, grades and ordering. In particular, it
does not merge two introductions whose seed levels become equal. -/
namespace Linea.Core.Mixed.Spec
open Dispatch
variable {d k n : Nat} {f : Nat → Nat}

private theorem variables_map (f : Nat → Nat) (d : Nat) (gs : List Grade) :
    args f (variables d gs) = variables d gs := by
  simp only [variables, args, Specialize.args, List.map_ofFn, Function.comp_def, Term.levels]

private theorem args_drop (f : Nat → Nat) (i : Nat) (xs : Args n) :
    args f (xs.drop i) = (args f xs).drop i := by
  simp only [args, Specialize.args, List.map_drop]

private theorem args_take (f : Nat → Nat) (i : Nat) (xs : Args n) :
    args f (xs.take i) = (args f xs).take i := by
  simp only [args, Specialize.args, List.map_take]

private theorem elimGrades_map (f : Nat → Nat) (D : Family d) :
    elimGrades (Specialize.family f D) = elimGrades D := by
  rw [elimGrades, Specialize.methodGrade]
  obtain ⟨_,_,_,i,_,_,_,_,_⟩ := D
  cases i <;> simp only [elimGrades, Specialize.family, List.length_map] <;> rfl

private theorem dataArm_map (r : Rule d) (c : r.owner.Ctor)
    (a : (Specialize.rule f r).owner.Ctor) (key : a.key = c.key)
    (grades : ctorGrades (Specialize.rule f r).owner a = ctorGrades r.owner c)
    (body : ∀ {n} (xs ys : Args (d+n)),
      (contract r c xs ys).levels f =
      contract (Specialize.rule f r) a (args f xs) (args f ys)) :
    dataArm (Specialize.rule f r) a = arm f (dataArm r c) := by
  have elim : elimGrades (Specialize.rule f r).owner = elimGrades r.owner :=
    elimGrades_map f r.owner
  dsimp only [dataArm, arm]
  rw [key, grades, elim, body, args_take, args_drop, variables_map]

theorem dataCode_map (zero : f 0 = 0) (r : Rule d) :
    dataCode (Specialize.rule f r) = code f (dataCode r) := by
  have elim : elimGrades (Specialize.rule f r).owner = elimGrades r.owner :=
    elimGrades_map f r.owner
  dsimp only [dataCode, code]
  rw [elim, List.map_map]
  congr 1
  suffices ∃ move : r.owner.Ctor → (Specialize.rule f r).owner.Ctor,
      (Specialize.rule f r).owner.ctors = r.owner.ctors.map move ∧
      ∀ c, dataArm (Specialize.rule f r) (move c) = arm f (dataArm r c) by
    obtain ⟨move, cs, arms⟩ := this
    rw [cs, List.map_map]
    exact congrArg (fun g => r.owner.ctors.map g) (funext arms)
  obtain ⟨⟨key, k, p, i, u, cs, m, l, more⟩, slot⟩ := r
  cases i
  all_goals
    refine ⟨Specialize.ctor f, rfl, ?_⟩
    intro c
    apply dataArm_map
    · rfl
    · simp only [ctorGrades, Specialize.rule, Specialize.family, Specialize.ctor,
        Specialize.grades_map]
    · intro n xs ys
      dsimp only [contract]
      rw [Specialize.supply_map, applyArgs_map, arg_map zero, parameters_map zero]
      simp only [Specialize.rule, Specialize.family, Specialize.ctor, List.length_map,
        List.findIdx_map, args, Specialize.args, List.map_take, List.map_drop]
      rfl

private theorem producerArm_map (f : Nat → Nat) (B C : Receiver d)
    (grades : observerGrades C = observerGrades B) (key : Key d) (gs : List Grade)
    (body next : ∀ {n}, Args (d+n) → Term (d+n))
    (move : ∀ {n} (ys : Args (d+n)), next (args f ys) = (body ys).levels f) :
    producerArm C key gs next = arm f (producerArm B key gs body) := by
  dsimp only [producerArm, arm]
  rw [grades, ← move, args_drop, variables_map]

private theorem applyTemplate_map (f : Nat → Nat) (t : Term (k+3))
    (s : Subst k n) (S g x : Term n) :
    (applyTemplate t s S g x).levels f =
    applyTemplate (t.levels f) (Specialize.images f s) (S.levels f) (g.levels f) (x.levels f) := by
  have extend {k} (y : Term n) (u : Subst k n) :
      Specialize.images f (Slot.cons y u) = Slot.cons (y.levels f) (Specialize.images f u) := by
    funext i
    cases i using Fin.cases <;> rfl
  unfold applyTemplate
  rw [Specialize.subst, extend, extend, extend]

private theorem underMethodIndex_map (f : Nat → Nat) (b : Bool) (R : Term (d+k)) :
    (underMethodIndex b R).levels f = underMethodIndex b (R.levels f) := by
  cases b
  · rfl
  · exact Specialize.weaken f R

private theorem compileMethod_map {cat : Catalog d} (h : Stable f cat)
    (B C : Receiver d)
    (m : Method d B.index.isSome (depth B.arity B.index.isSome))
    (u : Method d C.index.isSome (depth C.arity C.index.isSome)) (j : Nat)
    (key : u.key = m.key) (grade : u.grade = m.grade)
    (grades : observerGrades C = observerGrades B) (roll : C.roll = B.roll)
    (fields : rollGrades C = rollGrades B) (ins : C.intros = B.intros.map (introSlot f))
    (gen : ∀ i a, (template cat B m.result i).map (introArm B j i) = some a →
      (template (cat.map (inst f)) C u.result (introSlot f i)).map
        (introArm C j (introSlot f i)) = some (arm f a))
    (r : Code d) (ok : compileMethod cat B (m,j) = some r) :
    compileMethod (cat.map (inst f)) C (u,j) = some (code f r) := by
  have select : rollArm C j = arm f (rollArm B j) := by
    unfold rollArm
    rw [grades, roll, fields]
    apply producerArm_map f B C grades
    exact fun ys => (arg_map h.zero ys _).symm
  dsimp only [compileMethod] at ok ⊢
  obtain ⟨arms, done, eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  rw [ins, mapM_move (introSlot f) (arm f) gen done, key, grade, grades, select]
  rfl

/-- The mapper template uses three fresh variables. Their positions
survive specialization, as do the introduction and method slots. -/
theorem compileReceiver_map {cat : Catalog d} (h : Stable f cat)
    (B : Receiver d) (p : Program d) (ok : compileBlock cat (.codata B) = some p) :
    compileBlock (cat.map (inst f)) (.codata (receiver f B)) = some (p.map (code f)) := by
  obtain ⟨id, key, k, params, index, level, methods, roll, intros⟩ := B
  cases index
  all_goals
    simp only [compileBlock, receiver, List.zipIdx_map] at ok ⊢
    refine mapM_move _ _ ?_ ok
    rintro ⟨m, j⟩ r hr
    dsimp only [Prod.map, id_eq]
    refine compileMethod_map h _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r hr <;> try rfl
    · simp only [rollGrades, observerGrades, List.length_map] <;> rfl
    intro i a ha
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp ha
    dsimp only [template, method, introSlot] at ht ⊢
    have gen := action_map h _ _ _ _ _ _ _ t ht
    simp only [Specialize.weaken, underMethodIndex_map, Specialize.applyParams, Term.levels] at gen
    erw [gen, Option.map_some]
    apply congrArg some
    dsimp only [introArm, introGrades, introSlot]
    rw [List.length_map]
    refine producerArm_map f _ _ ?_ _ _ _ _ ?_
    · rfl
    intro n ys
    dsimp only [introContract, offer, callback, currentIndex, introSlot]
    rw [List.length_map, applyTemplate_map, parameters_map h.zero, applyArgs_map,
      Term.levels, applyArgs_map]
    simp only [Option.isSome, Bool.false_eq_true, ite_false, ite_true, arg_map h.zero,
      args, Specialize.args, List.map_append, List.map_take, List.map_cons, List.map_nil]
    rfl

theorem compile_map {cat : Catalog d} (h : Stable f cat)
    {ds : Library d} {p : Program d} (ok : compile cat ds = some p) :
    compile (cat.map (inst f)) (table f ds) = some (p.map (code f)) := by
  induction ds generalizing p with
  | nil => rw [compile] at ok; cases ok; rfl
  | cons b ds ih =>
    rw [compile] at ok
    obtain ⟨rs, hr, hrest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ps, hp, he⟩ := Option.bind_eq_some_iff.mp hrest
    cases he
    have first : compileBlock (cat.map (inst f)) (block f b) = some (rs.map (code f)) := by
      cases b with
      | data a =>
        rw [compileBlock] at hr
        cases hr
        simp only [block, inst, compileBlock, Specialize.rules,
          List.map_map, Function.comp_def, dataCode_map h.zero]
      | codata B => exact compileReceiver_map h B rs hr
    change compile _ (block f b :: table f ds) = _
    rw [compile, first, ih hp]
    rw [List.map_append]
    rfl

end Linea.Core.Mixed.Spec
