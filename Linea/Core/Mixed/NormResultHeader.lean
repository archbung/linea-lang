import Linea.Core.Mixed.NormResultScope
import Linea.Core.Mixed.LayerTypedAlign
import Linea.Core.Mixed.RowTypedBase

/-! Replace just the designated layer parameter. Comparing the two
checked headers recovers ordinary domains verbatim and the index domain
of the carrier. Its universe is read from the selected specialization. -/
namespace Linea.Core.Mixed.Marked
variable {d n k : Nat} {ds : Library d} {M : Atoms ds} {D T : Family d}
  {L : Layer d k} {e : Subst (d+k) (d+n)} {R S J : Term (d+n)} {b : Bool} {u v : Nat}

-- Use the direct natural-number equality laws in the header tests.
local instance : LawfulBEq Nat where
  rfl := Nat.beq_refl _
  eq_of_beq := Nat.eq_of_beq_eq_true

private theorem sortLevel {A B z : Term (d+k)}
    (s : Subst (d+k) (d+n))
    (ha : carrierSort b (some v) A = some z)
    (hb : carrierSort b (some u) B = some z)
    (h : ∃ l, B.subst s = seedTy b J l) : A.subst s = seedTy b J v := by
  obtain ⟨l,h⟩ := h
  unfold carrierSort at ha hb
  split at ha <;> try contradiction
  all_goals
    split at ha <;> try contradiction
  all_goals split at hb <;> try contradiction
  all_goals split at hb <;> try contradiction
  all_goals simp_all [Option.all,seedTy,Term.subst]
  rw [(Term.pi.inj (ha.trans hb.symm)).2.1, h.1]

private theorem unmark {a : Nat} {p : Parameters d k} {A : Term (d+k)}
    {x : Term (d+(k+1))} {z : Term d}
    (h : markParameters b a (some v) (.snoc p A) x = some z) :
    ∃ A', (a = k → carrierSort b (some v) A = some A') ∧
      (a ≠ k → Literal.inScope (fixedSlot a k) A = true ∧ A = A') ∧
      markParameters b a (some v) p (.pi .zero A' x) = some z := by
  rw [markParameters] at h
  split at h
  · rename_i eq
    obtain ⟨_,e,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨_,fun _ => e,fun ne => (ne (beq_iff_eq.mp eq)).elim,h⟩
  · rename_i ne
    split at h <;> try contradiction
    rename_i ok
    exact ⟨A,fun e => (ne (beq_iff_eq.mpr e)).elim,fun _ => ⟨ok,rfl⟩,h⟩

private theorem markedSlots {a : Nat} {p q : Parameters d k}
    {x y : Term (d+k)} {z : Term d} {s t : Subst (d+k) (d+n)}
    (Γ : Context d) (J : Term (d+n))
    (agree : ∀ i, fixedSlot a k i = true → s i = t i)
    (h : markParameters b a (some v) p x = some z)
    (j : markParameters b a (some u) q y = some z) :
    x = y ∧ ∀ i : Fin k,
      let A := (p.context Γ (Slot.loc i)).subst s
      let B := (q.context Γ (Slot.loc i)).subst t
      (i.val + a + 1 ≠ k → A = B) ∧
      (i.val + a + 1 = k → (∃ l, B = seedTy b J l) → A = seedTy b J v) := by
  induction p with
  | nil =>
    cases q
    cases h
    cases j
    exact ⟨rfl,fun i => Fin.elim0 i⟩
  | @snoc k p A ih =>
    cases q with
    | snoc q B =>
      have tail (i : Fin (d+k)) (hi : fixedSlot a k i = true) : s i.succ = t i.succ := by
        apply agree
        simp only [fixedSlot,bne_iff_ne,Fin.val_succ] at hi ⊢
        omega
      obtain ⟨A',ha,fa,h⟩ := unmark h
      obtain ⟨B',hb,fb,j⟩ := unmark j
      obtain ⟨eq,prev⟩ := ih tail h j
      obtain ⟨_,rfl,body⟩ := Term.pi.inj eq
      refine ⟨body,?_⟩
      intro i
      cases i using Fin.cases with
      | succ i =>
        change (i.val+1+a+1 ≠ k+1 → ((p.context Γ (Slot.loc i)).weaken.subst s) =
          ((q.context Γ (Slot.loc i)).weaken.subst t)) ∧
          (i.val+1+a+1 = k+1 → (∃ l, (q.context Γ (Slot.loc i)).weaken.subst t = seedTy b J l) →
            (p.context Γ (Slot.loc i)).weaken.subst s = seedTy b J v)
        simp only [Term.weaken,Term.subst_rename, show i.val + 1 + a = i.val + a + 1 by omega,
          ne_eq,Nat.succ.injEq]
        exact prev i
      | zero =>
        change (0 + a + 1 ≠ k+1 → A.weaken.subst s = B.weaken.subst t) ∧
          (0 + a + 1 = k+1 → (∃ l, B.weaken.subst t = seedTy b J l) →
           A.weaken.subst s = seedTy b J v)
        simp only [Term.weaken,Term.subst_rename,Nat.zero_add,Nat.succ.injEq]
        by_cases e : a = k
        · subst a
          have same : (fun i : Fin (d+k) => s i.succ) = fun i => t i.succ := by
            funext i
            apply tail
            simp [fixedSlot]
            omega
          rw [same]
          exact ⟨fun h => (h rfl).elim, fun _ => sortLevel _ (ha rfl) (hb rfl)⟩
        · obtain ⟨scope,rfl⟩ := fa e
          obtain ⟨_,rfl⟩ := fb e
          exact ⟨fun _ => scoped_subst scope tail, fun h => (e h).elim⟩

private theorem headerPair (matchFT : aligned b L.carrier D T v u = true) :
    ∃ z, header b L.carrier D (some v) = some z ∧ header b L.carrier T (some u) = some z := by
  unfold aligned at matchFT
  split at matchFT <;> try contradiction
  split at matchFT <;> try contradiction
  rename_i x z h j
  simp only [Bool.and_eq_true, beq_iff_eq] at matchFT
  exact ⟨z, matchFT.1.1.1 ▸ h, j⟩

private theorem paramsAt {z : Term d}
    (arity : T.arity = D.arity)
    (h : header b L.carrier D (some v) = some z)
    (j : header b L.carrier T (some u) = some z)
    (len : L.args.length + 1 = T.arity)
    (ctx : Scoped M (T.arity - 1 - L.carrier) (fixedSlot L.carrier T.arity)
      (allowed (fun j => j.val < T.key.level.val)) (T.params.context (types ds))
      (Dispatch.parameters T.arity (L.actuals e R)) b J)
    (seed : Comp M S (seedTy b J v)) :
    ParamComp M D.params (Dispatch.parameters D.arity (L.actuals e S)) := by
  have bound : L.carrier < T.arity := by
    apply Decidable.byContradiction
    intro bad
    simp [header,guard,bad] at j
    split at j <;> contradiction
  obtain ⟨fixed,slot⟩ := Layer.actual_pair len bound e S R
  unfold header at h j
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,j⟩ := Option.bind_eq_some_iff.mp j
  obtain ⟨_,_,j⟩ := Option.bind_eq_some_iff.mp j
  obtain ⟨_,m,_,_,_,_,_,_,_⟩ := D
  obtain ⟨_,r,_,_,_,_,_,_,_⟩ := T
  simp only at arity
  subst r
  have agree := (markedSlots (types ds) J fixed h j).2
  intro i
  by_cases mark : i.val + L.carrier + 1 = m
  · have ix' := ctx.slot (Slot.loc i) (by simp only [Slot.loc]; omega)
    rw [(agree i).2 mark ix', (slot (Slot.loc i) (by simp only [Slot.loc]; omega)).1]
    exact seed
  · have visible : fixedSlot L.carrier m (Slot.loc (d := d) i) = true := bne_iff_ne.mpr mark
    rw [(agree i).1 mark, fixed _ visible]
    obtain ⟨_,cover,env⟩ := ctx.visible
    exact env _ (cover _ ⟨by simp [allowed, Slot.split_loc],visible⟩)

theorem sourceParams (matchFT : aligned b L.carrier D T v u = true)
    (len : L.args.length + 1 = T.arity)
    (ctx : Scoped M (T.arity - 1 - L.carrier) (fixedSlot L.carrier T.arity)
      (allowed (fun j => j.val < T.key.level.val)) (T.params.context (types ds))
      (Dispatch.parameters T.arity (L.actuals e R)) b J)
    (seed : Comp M S (seedTy b J v)) :
    ParamComp M D.params (Dispatch.parameters D.arity (L.actuals e S)) := by
  obtain ⟨_,h,j⟩ := headerPair matchFT
  exact paramsAt (Layer.matching matchFT).arity h j len ctx seed

theorem targetParams (matchFT : aligned b L.carrier D T v u = true)
    (len : L.args.length + 1 = T.arity)
    (ctx : Scoped M (T.arity - 1 - L.carrier) (fixedSlot L.carrier T.arity)
      (allowed (fun j => j.val < T.key.level.val)) (T.params.context (types ds))
      (Dispatch.parameters T.arity (L.actuals e R)) b J)
    (seed : Comp M S (seedTy b J u)) :
    ParamComp M T.params (Dispatch.parameters T.arity (L.actuals e S)) := by
  obtain ⟨_,_,j⟩ := headerPair matchFT
  exact paramsAt rfl j j len ctx seed

end Linea.Core.Mixed.Marked
