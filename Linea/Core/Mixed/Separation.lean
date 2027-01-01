import Linea.Core.Mixed.Compile
import Linea.Core.Mixed.Validation

/-! A compiled head is an eliminator or an observer. Each of its arms
matches a constructor, roll or intro. `compiled_separated` uses allocation
alone to exclude a second redex at any of these producer heads. -/
namespace Linea.Core.Mixed
variable {d : Nat} {cat : Catalog d} {ds : Library d} {p : Program d} {r : Code d}

theorem compiled_from (h : compile cat ds = some p) (hr : r ∈ p) :
    ∃ b ∈ ds, ∃ rs, compileBlock cat b = some rs ∧ r ∈ rs := by
  induction ds generalizing p with
  | nil =>
    rw [compile] at h
    cases h
    contradiction
  | cons b ds ih =>
    rw [compile] at h
    cases hb : compileBlock cat b with
    | none => rw [hb] at h; contradiction
    | some rs =>
      cases ht : compile cat ds with
      | none => rw [hb, ht] at h; contradiction
      | some rest =>
        rw [hb, ht] at h
        change some (rs ++ rest) = some p at h
        cases h
        rcases List.mem_append.mp hr with head | tail
        · exact ⟨b, List.mem_cons_self, rs, hb, head⟩
        · obtain ⟨a, ha, more⟩ := ih ht tail
          exact ⟨a, List.mem_cons_of_mem _ ha, more⟩

def Role.active : Role → Bool
  | .elim .. | .observer .. => true
  | _ => false

private def AtLevel (ds : Library d) (j : Fin d) (active : Bool) : Prop :=
  ∃ k a, (k, a) ∈ roles ds ∧ k.level = j ∧ a.active = active

/-- Recover both sides of the dispatch test from the original block.
No uniqueness or sorting assumption enters this step. -/
private theorem compiled_roles (h : compile cat ds = some p) (hr : r ∈ p) :
    AtLevel ds r.key true ∧ ∀ a ∈ r.arms, AtLevel ds a.key false := by
  obtain ⟨b, hb, rs, hs, mem⟩ := compiled_from h hr
  have includeRole {x : Key d × Role} (hx : x ∈ b.roles) : x ∈ roles ds :=
    List.mem_flatMap.mpr ⟨b, hb, hx⟩
  cases b with
  | data D =>
    rw [compileBlock] at hs
    cases hs
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp mem
    constructor
    · refine ⟨u.key, .elim D.id u.scrut u.scheme.resultLevel, includeRole ?_, rfl, rfl⟩
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hu))
    · intro a ha
      have keys := List.mem_map_of_mem (f := Arm.key) ha
      rw [dataCode_keys, D.family.owns hu] at keys
      obtain ⟨c, hc, eq⟩ := List.mem_map.mp keys
      refine ⟨c.key, .ctor D.id, includeRole ?_, eq, rfl⟩
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hc))
  | codata B =>
    rw [compileBlock] at hs
    have keys := mapM_keys
      (fun m => (m.1.key.level, B.roll.level :: B.intros.map (fun i => i.key.level)))
      (fun u => (u.key, u.arms.map Arm.key))
      (fun _ _ e => Prod.ext (compileMethod_keys e).1 (compileMethod_keys e).2) hs
    have row := List.mem_map_of_mem (f := fun u => (u.key, u.arms.map Arm.key)) mem
    rw [keys] at row
    obtain ⟨m, hm, eq⟩ := List.mem_map.mp row
    obtain ⟨head, arms⟩ := Prod.mk.inj eq
    constructor
    · refine ⟨m.1.key, .observer B.id, includeRole ?_, head, rfl⟩
      exact List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map_of_mem (List.fst_mem_of_mem_zipIdx hm)))
    · intro a ha
      have member := List.mem_map_of_mem (f := Arm.key) ha
      rw [← arms] at member
      rcases List.mem_cons.mp member with roll | introKey
      · refine ⟨B.roll, .roll B.id, includeRole ?_, roll.symm, rfl⟩
        exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
      · obtain ⟨i, hi, key⟩ := List.mem_map.mp introKey
        refine ⟨i.key, .intro B.id i.level, includeRole ?_, key, rfl⟩
        exact List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_map_of_mem hi)))

theorem code_active (h : compile cat ds = some p) (hr : r ∈ p) :
    ∃ k a, (k,a) ∈ roles ds ∧ k.level = r.key ∧ a.active = true :=
  (compiled_roles h hr).1

theorem code_role (h : compile cat ds = some p) (hr : r ∈ p) :
    ∃ a ∈ roles ds, a.1.level = r.key := by
  obtain ⟨k, a, ha, key, _⟩ := (compiled_roles h hr).1
  exact ⟨(k, a), ha, key⟩

theorem compiled_key (h : compile cat ds = some p) {r : Code d} (hr : r ∈ p) :
    r.key.val ∈ (roles ds).map (fun p => p.1.level.val) := by
  obtain ⟨a, ha, key⟩ := code_role h hr
  exact List.mem_map.mpr ⟨a, ha, congrArg Fin.val key⟩

theorem compiled_separated (ok : allocated ds = true) (h : compile (catalog ds) ds = some p) :
    separated p = true := by
  apply List.all_eq_true.mpr
  intro u hu
  apply List.all_eq_true.mpr
  intro arm ha
  obtain ⟨k, a, hka, ek, inactive⟩ := (compiled_roles h hu).2 arm ha
  have miss : lookup p arm.key = none := by
    apply List.find?_eq_none.mpr
    intro v hv eq
    obtain ⟨l, b, hlb, el, active⟩ := (compiled_roles h hv).1
    have same : l.level = k.level :=
      el.trans ((Fin.ext (Nat.eq_of_beq_eq_true eq)).trans ek.symm)
    rw [unique_role ok hlb hka same, inactive] at active
    contradiction
  rw [miss]
  rfl

end Linea.Core.Mixed
