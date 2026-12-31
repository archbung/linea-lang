import Linea.Surface.Layouts

/-! The selected branch uses the same universe values as the original
requests, even when previously distinct parameters coincide. -/
namespace Linea.Surface.Universes
open Core Core.Scheme
variable {p : Nat} (ρ : Val p)

private def tag (u : Level p) : Request p := ⟨0,[u]⟩

private theorem selected (u v : Level p) (vs : List (Level p))
    (h : vs[Choice.run ρ (Choice.resolve (tag u) (vs.map tag))]? = some v) :
    u.eval ρ = v.eval ρ := by
  rw [Choice.run_resolve] at h
  induction vs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,Choice.position] at h
    split at h
    · rename_i e
      have eq : x = v := Option.some.inj h
      subst x
      exact (List.cons.inj (congrArg Prod.snd e)).1.symm
    · exact ih h

private theorem absent (u : Level p) (vs : List (Level p))
    (h : vs[Choice.run ρ (Choice.resolve (tag u) (vs.map tag))]? = none) :
    ∀ v ∈ vs, u.eval ρ ≠ v.eval ρ := by
  intro v mem eq
  have key : (tag v).key ρ = (tag u).key ρ := by simp only [tag,Request.key,List.map_cons,eq]
  have found := Choice.at_position (List.mem_map_of_mem (f := Request.key ρ)
    (List.mem_map_of_mem (f := tag) mem))
  rw [Choice.run_resolve] at h
  rw [key,List.getElem?_map,List.getElem?_map,h] at found
  contradiction

structure Correct (us : List (Level p)) (c : Classes p) : Prop where
  sound : ∀ x, (c.repr x).eval ρ = x.eval ρ
  covers : ∀ x ∈ us, c.repr x ∈ c.reps
  unique : ∀ x ∈ c.reps, ∀ y ∈ c.reps, x.eval ρ = y.eval ρ → x = y
  fixed : ∀ x, c.repr x = x ∨ c.repr x ∈ c.reps

private theorem fresh {us : List (Level p)} {c : Classes p} (h : Correct ρ us c)
    (u : Level p) (ne : ∀ v ∈ c.reps, u.eval ρ ≠ v.eval ρ) :
    Correct ρ (u::us) {c with reps := u::c.reps} := by
  refine ⟨h.sound,?_,?_,?_⟩
  · intro x mem
    rcases List.mem_cons.mp mem with rfl|hx
    · exact List.mem_cons.mpr (h.fixed _)
    · exact List.mem_cons_of_mem _ (h.covers _ hx)
  · intro x hx y hy eq
    rcases List.mem_cons.mp hx with a|a <;> rcases List.mem_cons.mp hy with b|b
    · exact a.trans b.symm
    · rw [a] at eq
      exact False.elim (ne _ b eq)
    · rw [b] at eq
      exact False.elim (ne _ a eq.symm)
    · exact h.unique x a y b eq
  · intro x
    exact (h.fixed x).imp_right (List.mem_cons_of_mem _)

private theorem share {us : List (Level p)} {c : Classes p} (h : Correct ρ us c)
    (u v : Level p) (mem : v ∈ c.reps) (eq : u.eval ρ = v.eval ρ) :
    Correct ρ (u::us) {c with aliases := (u,v)::c.aliases} := by
  have same (x : Level p) :
      Classes.repr {c with aliases := (u,v)::c.aliases} x =
        if x.equal u then v else c.repr x := by
    simp only [Classes.repr,List.find?_cons]
    cases x.equal u <;> rfl
  refine ⟨?_,?_,h.unique,?_⟩
  · intro x
    rw [same]
    split
    · rename_i ex
      exact (((Level.equal_iff _ _).mp ex ρ).trans eq).symm
    · exact h.sound _
  · intro x hx
    rw [same]
    split
    · exact mem
    · rename_i ne
      rcases List.mem_cons.mp hx with rfl|hx
      · exact False.elim (ne ((Level.equal_iff _ _).mpr fun _ => rfl))
      · exact h.covers _ hx
  · intro x
    rw [same]
    split
    · exact .inr mem
    · exact h.fixed x

theorem classes_correct (us : List (Level p)) :
    Correct ρ us (Choice.run ρ (classes us)) := by
  induction us with
  | nil =>
    refine ⟨fun _ => rfl,?_,?_,fun _ => .inl rfl⟩
    · intro x hx; cases hx
    · intro x hx; cases hx
  | cons u us ih =>
    rw [classes,Choice.run_bind]
    let c := Choice.run ρ (classes us)
    dsimp only
    rw [Choice.run_bind]
    cases e : c.reps[Choice.run ρ (Choice.resolve ⟨0,[u]⟩ (c.reps.map (fun v => Request.mk 0 [v])))]? with
    | none => exact fresh ρ ih _ (absent ρ u _ e)
    | some v => exact share ρ ih _ _ (List.mem_of_getElem? e) (selected ρ u v _ e)


theorem chosenKey (us : List (Level p)) (r : Request p) :
    ((Choice.run ρ (classes us)).key r).key ρ = r.key ρ := by
  simp only [Classes.key,Request.key,List.map_map,Function.comp_def,(classes_correct ρ us).sound]

private theorem eqNat (a b : Nat) : (a == b) = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true,fun h => h ▸ Nat.beq_refl a⟩

include ρ in
theorem matches_iff (a b : Request p) :
    matchesKey a b = true ↔ ∀ σ, a.key σ = b.key σ := by
  obtain ⟨i,xs⟩ := a
  obtain ⟨j,ys⟩ := b
  induction xs generalizing ys with
  | nil =>
    cases ys
    · simp only [matchesKey,eqNat,List.zip_nil_left,List.all_nil,List.length_nil,
        Bool.and_eq_true,and_true,Request.key,List.map_nil,Prod.mk.injEq]
      exact ⟨fun h _ => h,fun h => h ρ⟩
    · simp only [matchesKey,eqNat,List.length_cons,List.length_nil,Nat.zero_ne_add_one,
        Bool.and_eq_true,and_false,false_and,Request.key,List.map_nil,List.map_cons,
        Prod.mk.injEq,reduceCtorEq]
      exact ⟨fun h => h.elim,fun h => h ρ⟩
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [matchesKey,eqNat,List.length_cons,List.length_nil,Nat.succ_ne_zero,
        Bool.and_eq_true,and_false,false_and,Request.key,List.map_nil,List.map_cons,
        Prod.mk.injEq,List.cons_ne_nil]
      exact ⟨fun h => h.elim,fun h => h ρ⟩
    | cons y ys =>
      specialize ih ys
      simp only [matchesKey,eqNat,Bool.and_eq_true,List.length_cons,Nat.succ.injEq,
        List.zip_cons_cons,List.all_cons,Level.equal_iff,Request.key,Prod.mk.injEq,
        List.map_cons,List.cons.injEq] at ih ⊢
      constructor
      · rintro ⟨a,h,b⟩ σ
        exact ⟨a.1,h σ,(ih.mp ⟨a,b⟩ σ).2⟩
      · intro h
        have tail := ih.mpr fun σ => ⟨(h σ).1,(h σ).2.2⟩
        exact ⟨tail.1,fun σ => (h σ).2.1,tail.2⟩

theorem same_owner (us : List (Level p)) (a b : Request p)
    (h : matchesKey ((Choice.run ρ (classes us)).key a) ((Choice.run ρ (classes us)).key b) = true) :
    a.key ρ = b.key ρ := by
  have e := (matches_iff ρ _ _).mp h ρ
  rw [chosenKey,chosenKey] at e
  exact e

theorem ground (a b : Request 0) :
    matchesKey a b = true ↔ a.key Fin.elim0 = b.key Fin.elim0 := by
  rw [matches_iff Fin.elim0]
  refine ⟨fun h => h _,fun h σ => ?_⟩
  rw [show σ = Fin.elim0 from funext (fun i => Fin.elim0 i)]
  exact h
end Linea.Surface.Universes
