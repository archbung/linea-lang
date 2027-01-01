import Linea.Core.Mixed.MoveAction
import Linea.Core.Mixed.MoveData
import Linea.Core.Mixed.Laws
import Linea.Core.Mixed.Move

/-! A successfully compiled receiver keeps its observation rules when
the declaration prefix grows. The larger catalog may resolve more
references. Each old mapper still uses its original data instances. -/
namespace Linea.Core.Mixed
open Dispatch
variable {d e k n : Nat} (h : d ≤ e)

/-- Transport a successful list traversal, preserving order. -/
private theorem mapM_move {α β γ δ : Type} {f : α → Option β} {g : γ → Option δ}
    {xs : List α} {ys : List β} (a : α → γ) (b : β → δ)
    (move : ∀ x y, f x = some y → g (a x) = some (b y))
    (ok : xs.mapM f = some ys) : (xs.map a).mapM g = some (ys.map b) := by
  induction xs generalizing ys with
  | nil =>
    change some [] = some ys at ok
    cases ok
    rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    cases fx : f x with
    | none => rw [fx] at ok; contradiction
    | some y =>
      cases rest : xs.mapM f with
      | none => rw [fx, rest] at ok; contradiction
      | some zs =>
        rw [fx, rest] at ok
        change some (y :: zs) = some ys at ok
        cases ok
        rw [List.map_cons, List.mapM_cons, move x y fx, ih rest]
        rfl

private theorem producerArm_grow (B : Receiver d) (C : Receiver e)
    (grades : observerGrades C = observerGrades B) (key : Key d) (gs : List Grade)
    (body : ∀ {n}, Args (d+n) → Term (d+n)) (next : ∀ {n}, Args (e+n) → Term (e+n))
    (move : ∀ {n} (ys : Args (d+n)), next (argsGrow h ys) = (body ys).grow h) :
    producerArm C (key.grow h) gs next = (producerArm B key gs body).grow h := by
  dsimp only [producerArm, Arm.grow]
  rw [grades, variables_grow h, ← move]
  simp only [argsGrow, List.map_drop]
  rfl

private theorem applyTemplate_grow (t : Term (d+(k+3))) {s : Subst (d+k) (d+n)}
    (p : Fixed s) (S g x : Term (d+n)) :
    (applyTemplate t s S g x).grow h =
      applyTemplate (k := e+k) (t.grow (n := k+3) h) (Subst.grow h s) (S.grow h) (g.grow h) (x.grow h) := by
  unfold applyTemplate
  have fixed := fixed_cons x (fixed_cons g (fixed_cons S p))
  erw [Term.grow_subst h fixed, grow_cons, grow_cons, grow_cons]

theorem underMethodIndex_grow (b : Bool) (R : Term (d+k)) :
    (underMethodIndex b R).grow h = underMethodIndex b (R.grow h) := by
  cases b
  · rfl
  · exact Term.grow_weaken h R

/-- The three newest locals are S, the callback and the offer. Moving
the declarations leaves those locals and their order unchanged. -/
private theorem action_variables_grow {b : Bool} (cat : Catalog d) (extra : Catalog e)
    (v : Nat) (res : Result d b k) (C : Term (d+k)) (t : Term (d+(k+3)))
    (ok : action (n := k+3) cat v res (fun i => .var i.succ.succ.succ)
      (.var 2) C.weaken.weaken.weaken (.var 1) (.var 0) = some t) :
    action (n := k+3) (cat.map (Instance.grow h) ++ extra) v (res.grow h)
      (fun i => .var i.succ.succ.succ) (.var 2) (C.grow h).weaken.weaken.weaken
      (.var 1) (.var 0) = some (t.grow h) := by
  let s : Subst (d+k) (d+(k+3)) := fun i => .var i.succ.succ.succ
  have fixed : Fixed s := by
    intro j
    rw [Slot.decl_succ (n := k+2), Slot.decl_succ (n := k+1), Slot.decl_succ (n := k)]
    rfl
  have sg : Subst.grow h s = fun i => .var i.succ.succ.succ := by
    funext i
    cases i using Slot.cases (d := e) (n := k) with
    | g j =>
      rw [Subst.preserves_grow h s j, Slot.decl_succ (n := k+2),
        Slot.decl_succ (n := k+1), Slot.decl_succ (n := k)]
      rfl
    | l i =>
      rw [Subst.grow, Subst.ofLocals_loc]
      exact Term.grow_loc h i.succ.succ.succ
  have move := action_grow (n := k+3) h cat extra v res s fixed _ _ _ _ _ ok
  erw [sg, Term.grow_loc (n := k+3) h 2, Term.grow_loc (n := k+3) h 1,
    Term.grow_loc (n := k+3) h 0, Term.grow_weaken, Term.grow_weaken, Term.grow_weaken] at move
  exact move

private theorem compileMethod_grow (cat : Catalog d) (extra : Catalog e)
    (B : Receiver d) (C : Receiver e)
    (m : Method d B.index.isSome (depth B.arity B.index.isSome))
    (u : Method e C.index.isSome (depth C.arity C.index.isSome)) (j : Nat)
    (key : u.key = m.key.grow h) (grade : u.grade = m.grade)
    (grades : observerGrades C = observerGrades B) (roll : C.roll = B.roll.grow h)
    (fields : rollGrades C = rollGrades B) (ins : C.intros = B.intros.map (Intro.grow h))
    (arm : ∀ i a, (template cat B m.result i).map (introArm B j i) = some a →
      (template (cat.map (Instance.grow h) ++ extra) C u.result (i.grow h)).map
        (introArm C j (i.grow h)) = some (a.grow h))
    (r : Code d) (ok : compileMethod cat B (m,j) = some r) :
    compileMethod (cat.map (Instance.grow h) ++ extra) C (u,j) = some (r.grow h) := by
  have select : rollArm C j = (rollArm B j).grow h := by
    unfold rollArm
    rw [grades, roll, fields]
    apply producerArm_grow h B C grades
    exact fun ys => (grow_arg h ys _).symm
  dsimp only [compileMethod] at ok ⊢
  cases e : B.intros.mapM (fun i => (template cat B m.result i).map (introArm B j i)) with
  | none => rw [e] at ok; contradiction
  | some arms =>
    rw [e] at ok
    cases ok
    rw [ins, mapM_move (Intro.grow h) (Arm.grow h) arm e, key, grade, grades, select]
    rfl

theorem compileReceiver_grow (cat : Catalog d) (extra : Catalog e)
    (B : Receiver d) (p : Program d) (ok : compileBlock cat (.codata B) = some p) :
    compileBlock (cat.map (Instance.grow h) ++ extra) (.codata (B.grow h)) =
      some (grow h p) := by
  obtain ⟨id, key, k, params, index, level, methods, roll, intros⟩ := B
  cases index
  all_goals
    simp only [compileBlock, Receiver.grow, List.zipIdx_map, grow] at ok ⊢
    refine mapM_move _ _ ?_ ok
    rintro ⟨m, j⟩ r hr
    dsimp only [Prod.map, id_eq]
    refine compileMethod_grow h cat extra _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r hr <;> try rfl
    · simp only [rollGrades, observerGrades, List.length_map]
      rfl
    intro i a ha
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp ha
    dsimp only [template, Method.grow, Intro.grow] at ht ⊢
    have gen := action_variables_grow h cat extra _ _ _ _ ht
    simp only [underMethodIndex_grow, Parameters.grow_apply, Key.grow_term, Term.grow_loc] at gen
    erw [gen, Option.map_some]
    apply congrArg some
    dsimp only [introArm, introGrades, Intro.grow]
    rw [List.length_map]
    apply producerArm_grow h _ _ rfl
    intro n ys
    dsimp only [introContract, offer, callback, currentIndex, Intro.grow]
    rw [List.length_map]
    erw [applyTemplate_grow h _ (by exact Subst.preserves_ofLocals _ _),
      grow_parameters, grow_args, Key.grow_term,
      Term.grow_app, grow_args]
    simp only [Option.isSome, Bool.false_eq_true, ite_false, ite_true, grow_arg,
      argsGrow, List.map_append, List.map_take, List.map_cons, List.map_nil]

end Linea.Core.Mixed
