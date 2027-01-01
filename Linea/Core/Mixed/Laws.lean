import Linea.Core.Mixed.Compile
import Linea.Core.Mixed.Reduction

/-! The two observation equations for matched open spines. Substituting
a producer into the generated arm selects a stored term literally or
fills the mapper's callback and offer with the producer's own code. -/
namespace Linea.Core.Mixed
open Dispatch
variable {d k n m : Nat}

private theorem map_cons {α β : Type} (f : α → β) (x : α) (s : Fin k → α) :
    (fun i => f (Slot.cons x s i)) = Slot.cons (f x) (fun i => f (s i)) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem applyTemplate_subst (t : Term (k+3)) (s : Subst k n) (S g x : Term n)
    (σ : Subst n m) :
    (applyTemplate t s S g x).subst σ =
      applyTemplate t (fun i => (s i).subst σ) (S.subst σ) (g.subst σ) (x.subst σ) := by
  unfold applyTemplate
  rw [Term.subst_subst, map_cons (Term.subst σ), map_cons (Term.subst σ),
    map_cons (Term.subst σ)]

theorem applyTemplate_rename (t : Term (k+3)) (s : Subst k n) (S g x : Term n)
    (ρ : Ren n m) :
    (applyTemplate t s S g x).rename ρ =
      applyTemplate t (fun i => (s i).rename ρ) (S.rename ρ) (g.rename ρ) (x.rename ρ) := by
  simp only [Term.rename_eq_subst, applyTemplate_subst]

theorem introContract_subst {σ : Subst (d+n) (d+m)} (p : Fixed σ)
    (B : Receiver d) (j : Nat) (I : Intro d)
    (t : Term (d+(depth B.arity B.index.isSome+3))) (ys : Args (d+n)) :
    (introContract B j I t ys).subst σ = introContract B j I t (replace σ ys) := by
  have idx : replace σ (currentIndex B ys) = currentIndex B (replace σ ys) := by
    unfold currentIndex
    split
    · rw [← arg_subst]
      rfl
    · rfl
  dsimp only [introContract, callback, offer]
  erw [applyTemplate_subst, parameters_subst p, arg_subst, apply_subst]
  have take (i : Nat) : replace σ (ys.take i) = (replace σ ys).take i := List.map_take
  have append (us vs : Args (d+n)) : replace σ (us ++ vs) = replace σ us ++ replace σ vs :=
    List.map_append
  simp only [Term.subst, Key.term, p I.key.level, apply_subst, arg_subst, idx, take, append]
  rfl

private theorem run_producerArm (B : Receiver d) (key : Key d) (gs : List Grade)
    (body : ∀ {n}, Args (d+n) → Term (d+n))
    (natural : ∀ {n m} {σ : Subst (d+n) (d+m)}, Fixed σ →
      ∀ ys, (body ys).subst σ = body (replace σ ys))
    (xs ys : Args (d+n)) (hx : xs.map Prod.fst = observerGrades B)
    (hy : ys.map Prod.fst = gs) :
    (producerArm B key gs body).run xs ys = body ys := by
  have len : (observerGrades B).length = xs.length := by rw [← hx, List.length_map]
  have grades : (xs ++ ys).map Prod.fst = observerGrades B ++ gs := by
    rw [List.map_append, hx, hy]
  dsimp only [Arm.run, producerArm]
  rw [natural (by exact Subst.preserves_ofLocals _ _)]
  have images := replace_variables (xs ++ ys) grades
  unfold replace at images ⊢
  rw [List.map_drop, images, len, List.drop_left]

theorem run_rollArm (B : Receiver d) (j : Nat) (xs ys : Args (d+n))
    (hx : xs.map Prod.fst = observerGrades B) (hy : ys.map Prod.fst = rollGrades B) :
    (rollArm B j).run xs ys = arg ys ((observerGrades B).length+j) := by
  unfold rollArm
  exact run_producerArm B B.roll (rollGrades B) (fun zs => arg zs ((observerGrades B).length+j))
    (fun _ _ => arg_subst _ _ _) xs ys hx hy

theorem run_introArm (B : Receiver d) (j : Nat) (I : Intro d)
    (t : Term (d+(depth B.arity B.index.isSome+3))) (xs ys : Args (d+n))
    (hx : xs.map Prod.fst = observerGrades B) (hy : ys.map Prod.fst = introGrades B) :
    (introArm B j I t).run xs ys = introContract B j I t ys :=
  run_producerArm B I.key (introGrades B) (introContract B j I t)
    (fun p => introContract_subst p B j I t) xs ys hx hy

variable {ds : Program d} {r : Code d} {B : Receiver d} {j : Nat} {I : Intro d}
  {t : Term (d+(depth B.arity B.index.isSome+3))} {xs ys : Args (d+n)}

theorem observe_roll (hr : r.grades = observerGrades B)
    (h : Match ds r (rollArm B j) xs ys) :
    step ds (call r (rollArm B j) xs ys) = some (arg ys ((observerGrades B).length+j)) := by
  rw [h.step, run_rollArm B j xs ys (h.methods.trans hr) h.fields]

theorem observe_intro (hr : r.grades = observerGrades B)
    (h : Match ds r (introArm B j I t) xs ys) :
    step ds (call r (introArm B j I t) xs ys) =
      some (applyTemplate t (parameters (d := d) (depth B.arity B.index.isSome)
        (ys.take B.arity ++ currentIndex B ys)) (arg ys B.arity) (callback B I ys) (offer B j ys)) := by
  rw [h.step, run_introArm B j I t xs ys (h.methods.trans hr) h.fields]
  rfl

/-- On a compiled method every successful match uses either its
stored alternative or a template generated from its result and the
selected specialization. No precondition compares erased terms. -/
theorem observe_method {cat : Catalog d}
    {p : Method d B.index.isSome (depth B.arity B.index.isSome) × Nat} {a : Arm d}
    (compiled : compileMethod cat B p = some r) (h : Match ds r a xs ys) :
    (a = rollArm B p.2 ∧
      step ds (call r a xs ys) = some (arg ys ((observerGrades B).length+p.2))) ∨
    ∃ (i : Intro d) (u : Term (d+(depth B.arity B.index.isSome+3))), i ∈ B.intros ∧
      template cat B p.1.result i = some u ∧ a = introArm B p.2 i u ∧
      step ds (call r a xs ys) = some (introContract B p.2 i u ys) := by
  let make := fun i => (template cat B p.1.result i).map (introArm B p.2 i)
  unfold compileMethod at compiled
  cases e : B.intros.mapM make with
  | none => rw [e] at compiled; contradiction
  | some arms =>
    rw [e] at compiled
    cases compiled
    have mem : a ∈ rollArm B p.2 :: arms := List.mem_of_find?_eq_some h.ctor
    rcases List.mem_cons.mp mem with rfl | ha
    · exact .inl ⟨rfl, observe_roll rfl h⟩
    have images := mapM_keys make some (fun _ _ eq => eq.symm) e
    have hit := List.mem_map_of_mem (f := some) ha
    rw [images] at hit
    obtain ⟨i, hi, eq⟩ := List.mem_map.mp hit
    unfold make at eq
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp eq
    exact .inr ⟨i, u, hi, hu, rfl, observe_intro rfl h⟩

end Linea.Core.Mixed
