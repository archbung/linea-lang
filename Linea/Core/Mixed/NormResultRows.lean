import Linea.Core.Mixed.NormResultIndices
import Linea.Core.Mixed.NormResultScope

/-! The support of an ordinary field is constrained twice. Data
admission limits the available globals. Marking also removes the
carrier and the values of previous marked fields. A reply binder
restores an ordinary local for its own suffix only. -/
namespace Linea.Core.Mixed.Marked
variable {d k n m u v x : Nat} {ds : Library d} {M : Atoms ds} {b c : Bool}
  {J S : Term (d+n)} {ok : Fin (d+k) → Bool} {p : Fin (d+k) → Prop}
  {Γ : Context (d+k)} {e f : Subst (d+k) (d+n)}

private theorem common {n} {p q : Fin n → Prop} {a : Term n} (h : Within p a)
    (j : Within q a) : Within (fun i => p i ∧ q i) a := by
  induction a with
  | var => exact ⟨h,j⟩
  | univ => trivial
  | app _ _ _ ih kh => exact ⟨ih h.1 j.1,kh h.2 j.2⟩
  | pi _ _ _ ih kh | lam _ _ _ ih kh =>
    refine ⟨ih h.1 j.1,?_⟩
    have eq : (fun i => Slot.cons True p i ∧ Slot.cons True q i) =
        Slot.cons True (fun i => p i ∧ q i) := by
      funext i
      cases i using Fin.cases
      · exact propext ⟨fun _ => trivial,fun _ => ⟨trivial,trivial⟩⟩
      · rfl
    rw [← eq]
    exact kh h.2 j.2

private theorem Scoped.more {a : Term (d+k)} (h : Scoped M x ok p Γ e b J)
    {r : Ren (d+n) (d+m)} (hr : LocalRen r) (z : Term (d+m))
    (keep : Bool) (hz : keep = true → Comp M z ((a.subst e).rename r)) :
    Scoped M (k := k+1) (x+1) (Slot.cons keep ok) (Slot.cons True p)
      (Context.push Γ a) (extendAt e r z) b (J.rename r) := by
  constructor
  · obtain ⟨q,cover,vis⟩ := h.visible
    refine ⟨Slot.cons keep q,?_,?_⟩
    · intro i hi
      cases i using Fin.cases with
      | zero => exact hi.2
      | succ i => exact cover i hi
    · intro i hi
      cases i using Fin.cases with
      | zero =>
        rw [Context.push,Slot.cons_zero,Term.weaken,Term.subst_rename]
        rw [Term.rename_subst] at hz
        exact hz hi
      | succ i =>
        rw [Context.push,Slot.cons_succ,Term.weaken,Term.subst_rename]
        exact vis.shift hr i hi
  · intro i hi
    cases i using Fin.cases with
    | zero => contradiction
    | succ i =>
      obtain ⟨l,hl⟩ := h.slot i (Nat.succ.inj hi)
      refine ⟨l,?_⟩
      rw [Context.push,Slot.cons_succ,Term.weaken,Term.subst_rename]
      change (Γ i).subst (fun j => (e j).rename r) = _
      rw [← Term.rename_subst,hl]
      cases b <;> rfl

private theorem extendAgree (agree : ∀ i, ok i = true → e i = f i)
    (r : Ren (d+n) (d+m)) (z : Term (d+m)) (keep : Bool) :
    ∀ i, Slot.cons keep ok i = true → extendAt e r z i = extendAt f r z i := by
  intro i hi
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact congrArg (Term.rename r) (agree i hi)

/-- A reply telescope contributes only ordinary domains to the graph.
Its endpoint retains the index computed from these very replies. -/
theorem replyFacts {k n x : Nat} {ok : Fin (d+k) → Bool} {p : Fin (d+k) → Prop}
    {Γ : Context (d+k)} {e f : Subst (d+k) (d+n)} {J S : Term (d+n)}
    {a : Term (d+k)} {j : Reply d b k} {l : Nat}
    (h : position b x ok a = some j)
    (ha : Literal.Derives d Γ a (.univ l)) (le : l ≤ u) (s : Within p a)
    (ctx : Scoped M x ok p Γ e b J) (agree : ∀ i, ok i = true → e i = f i) :
    ReplyCover (actual M) (fun {_} => G M (· < u)) (indexDomain M b J) j f ∧
    (Comp M S (seedTy b J v) → ReplyForm (actual M) (indexDomain M b J) S j f) := by
  cases a with
  | pi q a body =>
    rw [position] at h
    split at h <;> try contradiction
    rename_i fixed
    obtain ⟨tail,good,rfl⟩ := Option.map_eq_some_iff.mp h
    cases ha with
    | pi hd ht =>
      have eq := scoped_subst fixed agree
      have domain := ctx.visible.read hd (common s.1 (Within.scope fixed))
      have ih {m} (r : Ren (d+n) (d+m)) (hr : LocalRen r) (z : Term (d+m))
          (hz : Comp M z ((a.subst e).rename r)) :=
        replyFacts (k := k+1) (S := S.rename r) good ht
          (Nat.le_trans (Nat.le_max_right _ _) le) s.2
          (ctx.more hr z true fun _ => hz) (extendAgree agree r z true)
      simp only [ReplyCover,ReplyForm,replyType,← eq,indexDomain_move]
      refine ⟨⟨domainSmall domain (Nat.le_trans (Nat.le_max_left _ _) le),
        fun r hr z hz => (ih r hr z hz).1⟩,?_⟩
      intro seed
      refine ⟨formedPi domain.form ?_,domain.form,
        fun r hr z hz => (ih r hr z hz).2 (seedMove seed hr)⟩
      intro m r hr z hz
      rw [openAt_eq,replyType_subst,openAt_weaken]
      have forms := (ih r hr z hz).2 (seedMove seed hr)
      rw [← openAt_extend,ReplyForm.eq_def] at forms
      exact forms.1
  | var i =>
    cases b <;> rw [position] at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    simp only [ReplyCover,ReplyForm,replyType,indexAt,indexDomain,Index.applyTo,Option.map_none]
    exact ⟨trivial, fun seed => ⟨Comp.form seed,fun _ _ => trivial⟩⟩
  | app q a t =>
    rw [position.eq_def] at h
    split at h <;> try contradiction
    cases b <;> try contradiction
    dsimp only at h
    split at h <;> try contradiction
    rename_i eq
    obtain ⟨hi,hj⟩ := Bool.and_eq_true_iff.mp eq
    cases h
    rename_i shape
    cases shape
    rename_i i
    obtain ⟨_,hc⟩ := ctx.slot i (Nat.eq_of_beq_eq_true hi)
    generalize he : Term.univ l = A at ha
    cases ha with
    | app hf ht =>
      have hty := Option.some.inj hf.complete
      rw [hty,Term.subst,seedTy,ite_eq_left rfl] at hc
      have hv := ctx.visible.read ht (common s.2 (Within.scope hj))
      rw [(Term.pi.inj hc).2.1,scoped_subst hj agree] at hv
      simp only [ReplyCover,ReplyForm,replyType,indexAt,indexDomain,Index.applyTo,
        Option.map_some,Term.rename_id]
      exact ⟨hv,fun seed => ⟨Comp.form (Comp.apply (b := .univ v) seed hv),
        fun _ hr => hv.move hr⟩⟩
  | _ => rw [position] at h <;> intros <;> contradiction
termination_by sizeOf a

/-- Ordinary fields extend the computable substitution. Marked fields
may take any value in the suffix, which cannot use them. -/
theorem rowFacts {xs : Fields d c k} {row : ResponseRow d c b k} {l : Nat} {a : Term (d+k)}
    (h : markFields b x ok xs = some row)
    (ha : Literal.Derives d Γ (xs.ctor a) (.univ l)) (le : l ≤ u) (s : xs.independent p)
    (ctx : Scoped M x ok p Γ e b J) (agree : ∀ i, ok i = true → e i = f i) :
    RowCover (actual M) (fun {_} => G M (· < u)) (indexDomain M b J) row f ∧
    (Comp M S (seedTy b J v) → RowForm (actual M) (indexDomain M b J) S row f) := by
  induction xs generalizing n x l with
  | child => contradiction
  | result j =>
    rw [markFields] at h
    split at h <;> try contradiction
    cases h
    simp only [RowCover,RowForm]
    exact ⟨trivial,fun _ => trivial⟩
  | field q t rest ih =>
    rw [Fields.ctor] at ha
    cases ha with
    | pi hd ht =>
      rw [markFields] at h
      have lt := Nat.le_trans (Nat.le_max_right _ _) le
      have ld := Nat.le_trans (Nat.le_max_left _ _) le
      split at h
      · rename_i fixed
        obtain ⟨tail,good,rfl⟩ := Option.map_eq_some_iff.mp h
        have eq := scoped_subst fixed agree
        have domain := ctx.visible.read hd (common s.1 (Within.scope fixed))
        have next {m} (r : Ren (d+n) (d+m)) (hr : LocalRen r) (z : Term (d+m))
            (hz : Comp M z ((t.subst e).rename r)) :=
          ih (S := S.rename r) good ht lt s.2 (ctx.more hr z true fun _ => hz)
            (extendAgree agree r z true)
        simp only [RowCover,RowForm,← eq,indexDomain_move]
        exact ⟨⟨domainSmall domain ld,fun r hr z hz => (next r hr z hz).1⟩,
          fun seed => ⟨domain.form,fun r hr z hz => (next r hr z hz).2 (seedMove seed hr)⟩⟩
      · obtain ⟨j,hj,he⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨tail,good,he⟩ := Option.bind_eq_some_iff.mp he
        cases he
        have info := replyFacts (S := S) (v := v) hj hd ld s.1 ctx agree
        have next {m} (r : Ren (d+n) (d+m)) (hr : LocalRen r) (z : Term (d+m)) :=
          ih (S := S.rename r) good ht lt s.2 (ctx.more hr z false (by simp))
            (extendAgree agree r z false)
        simp only [RowCover,RowForm,indexDomain_move]
        exact ⟨⟨info.1,fun r hr z => (next r hr z).1⟩,
          fun seed => ⟨info.2 seed,fun r hr z => (next r hr z).2 (seedMove seed hr)⟩⟩

end Linea.Core.Mixed.Marked
