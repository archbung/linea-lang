import Linea.Core.Mixed.RowTypedBase
import Linea.Core.Mixed.ActionTypedDirect

/-! A mapped field is checked at the target constructor's domain. The
source method supplies the open domain of the incoming field, including
all reply binders. The environments agree at ordinary slots only. -/
namespace Linea.Core.Mixed

variable {d n k x : Nat} {b r : Bool} {ok : Fin (d+k) → Bool}
  {s t : Subst (d+k) (d+n)} {S R : Term (d+n)}

private def extendImages {k n : Nat} (t : Subst k n) (z : Term (n+1)) : Subst (k+1) (n+1) :=
  Slot.cons z (fun i => (t i).weaken)

private theorem extend_agree (agree : ∀ i, ok i = true → s i = t i)
    {z : Term (d+(n+1))} {keep : Bool} (same : keep = true → z = .var 0) :
    ∀ i, Slot.cons keep ok i = true → Subst.lift s i = extendImages t z i := by
  intro i hi
  cases i using Fin.cases with
  | zero => exact (same hi).symm
  | succ i => exact congrArg Term.weaken (agree i hi)

private theorem extend_slot (slot : ∀ i : Fin (d+k), i.val = x → t i = R)
    (z : Term (d+(n+1))) :
    ∀ i : Fin (d+(k+1)), i.val = x+1 → extendImages t z i = R.weaken := by
  intro i hi
  cases i using Fin.cases with
  | zero => contradiction
  | succ i => exact congrArg Term.weaken (slot i (Nat.succ.inj hi))

/-- Interpret the original field type at either carrier using the same
substitution for ordinary inputs, including the fresh replies. -/
theorem position_subst {k n x : Nat} {ok : Fin (d+k) → Bool}
    {s t : Subst (d+k) (d+n)} {R : Term (d+n)}
    {a : Term (d+k)} {p : Reply d b k} (h : position b x ok a = some p)
    (agree : ∀ i, ok i = true → s i = t i)
    (slot : ∀ i : Fin (d+k), i.val = x → t i = R) :
    a.subst t = replyType p s R := by
  cases a with
  | pi q a body =>
    rw [position] at h
    split at h <;> try contradiction
    rename_i fixed
    obtain ⟨tail,good,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Term.subst, replyType, scoped_subst fixed agree]
    exact congrArg (Term.pi q _) (position_subst (n := n+1) good
      (extend_agree (keep := true) agree (fun _ => rfl)) (extend_slot slot (.var 0)))
  | var i =>
    cases b <;> rw [position] at h <;> try contradiction
    split at h <;> try contradiction
    rename_i hi
    cases h
    exact slot i (Nat.eq_of_beq_eq_true hi)
  | app q f j =>
    rw [position.eq_def] at h
    split at h <;> try contradiction
    cases b <;> try contradiction
    dsimp only at h
    split at h <;> try contradiction
    rename_i eq
    rw [Bool.and_eq_true] at eq
    obtain ⟨hi,hj⟩ := eq
    cases h
    rename_i shape
    rw [shape, Term.subst, Term.subst, slot _ (Nat.eq_of_beq_eq_true hi),
      ← scoped_subst hj agree]
    rfl
  | _ => rw [position] at h <;> intros <;> contradiction
termination_by sizeOf a

private theorem weaken_reply (p : Reply d b k) (s : Subst (d+k) (d+n)) (S : Term (d+n)) :
    (replyType p s S).weaken =
      replyType (n := n+1) p (fun i => (s i).weaken) S.weaken := by
  simp only [Term.weaken, Term.rename_eq_subst, replyType_subst (m := n+1)]

variable {ds : Library d} {Γ : Context (d+n)}
  {I g ctor f p c : Term (d+n)} {H : Term (d+k)} {D : Family d} {v l : Nat}

/-- Under a source binder, the target constructor is applied to the
actual image of the field. This records the whole mapped continuation
in one slot, even when it has several reply binders. -/
private theorem ctor_field {A : Term (d+n)} {a : Term (d+k)} {q : Grade}
    {B : Term (d+(k+1))} {z : Term (d+(n+1))}
    (w : Ready ds (n := n+1) (Context.push Γ A))
    (hc : Typed ds Γ ctor ((Term.pi q a B).subst t))
    (hz : Typed ds (n := n+1) (Context.push Γ A) z (a.subst t).weaken) :
    Typed ds (n := n+1) (Context.push Γ A) (.app q ctor.weaken z)
      (B.subst (extendImages t z)) := by
  have h := hc.weaken A
  change Typed ds (n := n+1) (Context.push Γ A) ctor.weaken
    (.pi q (a.subst t).weaken ((B.subst (Subst.lift t)).rename (Ren.lift Fin.succ))) at h
  rw [Term.rename_subst, ← Subst.lift_rename] at h
  have out := w.apply h hz (.refl _)
  rw [Term.instantiate_lift, ← Slot.cons_eq] at out
  exact out

private def MotiveAt (ds : Library d) (r : Bool) (B p : Term (d+n)) :=
  ∀ {m k'} (ρ : Ren (d+n) (d+m)) (i : Index d r k') (z : Subst (d+k') (d+m))
    (y : Term (d+m)), Conv (program ds) (i.applyTo (B.rename ρ) z)
      (.app .zero (i.applyTo (p.rename ρ) z) y)

private theorem MotiveAt.push (beta : MotiveAt ds r (H.subst t) p) (z : Term (d+(n+1))) :
    MotiveAt ds (n := n+1) r (H.weaken.subst (extendImages t z)) p.weaken := by
  intro m k' ρ i u y
  have eh : H.weaken.subst (extendImages t z) = (H.subst t).weaken := by
    rw [Term.weaken, Term.subst_rename, Term.weaken, Term.rename_subst]
    rfl
  rw [eh, Term.weaken, Term.weaken, Term.rename_rename, Term.rename_rename]
  exact beta _ i u y

/-- Under a reply binder the fresh variable feeds the continuation
and is retained in the substitution computing the successor index. -/
theorem replyAction_typed {p : Reply d b k} {u : Term (d+n)}
    (w : Ready ds Γ) (hS : Typed ds Γ S (seedTy b I v))
    (hg : Typed ds Γ g (callbackTy b I S R)) (hu : Typed ds Γ u (replyType p s S)) :
    Typed ds Γ (replyAction p s g u) (replyType p s R) := by
  induction p generalizing n with
  | direct i => exact direct_typed (i := i) (s := s) w hS hg hu
  | bind q a p ih =>
    rw [replyType] at hu
    obtain ⟨_,ht⟩ := hu.regular w.valid
    obtain ⟨_,_,ha,_⟩ := ht.pi_inv
    have hs := hS.weaken (a.subst s)
    have cg := hg.weaken (a.subst s)
    rw [seedTy_weaken] at hs
    rw [callbackTy_weaken] at cg
    have body := ih (n := n+1) (w.push ha) hs cg (w.fresh hu)
    obtain ⟨_,hb⟩ := body.regular (w.push ha).valid
    exact .lam ha hb body

private theorem extend_pair (slot : ∀ i : Fin (d+k), i.val = x → s i = S ∧ t i = R)
    (z : Term (d+(n+1))) :
    ∀ i : Fin (d+(k+1)), i.val = x+1 →
      Subst.lift s i = S.weaken ∧ extendImages t z i = R.weaken :=
  fun i hi => ⟨extend_slot (fun j h => (slot j h).1) (.var 0) i hi,
    extend_slot (fun j h => (slot j h).2) z i hi⟩

private theorem return_type {i : Index d r k} (fixed : fixedIndex ok i = true)
    (agree : ∀ j, ok j = true → s j = t j) :
    (i.applyTo H Term.var).subst t = i.applyTo (H.subst t) s := by
  cases i with
  | none => rfl
  | atTerm a =>
    rw [Index.applyTo, Term.subst_var, Term.subst, Index.applyTo,
      scoped_subst (a := a) fixed agree]

/-- A branch of the source eliminator builds the corresponding target
constructor. The method type supplies the source domains and the final
sort used to convert the rebuilt value to the motive application. -/
theorem rowAction_typed {xs : Fields d r k} {row : ResponseRow d r b k}
    (w : Ready ds Γ) (hq : D.scrut = .one) (hm : markFields b x ok xs = some row)
    (agree : ∀ i, ok i = true → s i = t i)
    (slot : ∀ i : Fin (d+k), i.val = x → s i = S ∧ t i = R)
    (hS : Typed ds Γ S (seedTy b I v)) (hg : Typed ds Γ g (callbackTy b I S R))
    (hc : Typed ds Γ ctor ((xs.ctor H).subst t))
    (hM : Typed ds Γ (D.method f p c s xs) (.univ l))
    (beta : ∀ {m k'} (ρ : Ren (d+n) (d+m)) (i : Index d r k') (z : Subst (d+k') (d+m))
      (y : Term (d+m)), Conv (program ds) (i.applyTo ((H.subst t).rename ρ) z)
        (.app .zero (i.applyTo (p.rename ρ) z) y)) :
    Typed ds Γ (rowAction row s S g ctor) (D.method f p c s xs) := by
  change MotiveAt ds r (H.subst t) p at beta
  induction xs generalizing n x l with
  | child => contradiction
  | result i =>
    rw [markFields] at hm
    split at hm <;> try contradiction
    rename_i fixed
    cases hm
    rw [Fields.ctor, return_type fixed agree] at hc
    have conv := beta id i s c
    rw [Term.rename_id, Term.rename_id] at conv
    exact .conv hc hM conv
  | field q a xs ih =>
    have grade : D.fieldGrade q = q := by
      rw [Family.fieldGrade, hq]
      cases q <;> rfl
    rw [Family.method, grade] at hM ⊢
    rw [Fields.ctor] at hc
    obtain ⟨_,_,ha,ht⟩ := hM.pi_inv
    have hs := hS.weaken (a.subst s)
    have cg := hg.weaken (a.subst s)
    rw [seedTy_weaken] at hs
    rw [callbackTy_weaken] at cg
    rw [markFields] at hm
    split at hm
    · rename_i fixed
      obtain ⟨tail,good,rfl⟩ := Option.map_eq_some_iff.mp hm
      have hz : Typed ds (n := n+1) (Context.push Γ (a.subst s)) (.var 0)
          (a.subst t).weaken := by
        rw [← scoped_subst fixed agree]
        exact .var
      exact .lam ha ht (ih (n := n+1) (w.push ha) good
        (extend_agree (keep := true) agree (fun _ => rfl)) (extend_pair slot (.var 0))
        hs cg (ctor_field (w.push ha) hc hz) ht (beta.push _))
    · obtain ⟨reply,pos,h⟩ := Option.bind_eq_some_iff.mp hm
      obtain ⟨tail,good,e⟩ := Option.bind_eq_some_iff.mp h
      cases e
      have src := position_subst pos (s := s) (t := s) (fun _ _ => rfl)
        (fun j hj => (slot j hj).1)
      have dst := position_subst pos agree (fun j hj => (slot j hj).2)
      let z := replyAction (n := n+1) reply (fun i => (s i).weaken) g.weaken (.var 0)
      have hz : Typed ds (n := n+1) (Context.push Γ (a.subst s)) z (a.subst t).weaken := by
        rw [dst, weaken_reply]
        apply replyAction_typed (w.push ha) hs cg
        rw [← weaken_reply, ← src]
        exact .var
      rw [rowAction, ← src]
      exact .lam ha ht (ih (n := n+1) (w.push ha) good
        (extend_agree (keep := false) (z := z) agree (by simp)) (extend_pair slot z)
        hs cg (ctor_field (w.push ha) hc hz) ht (beta.push z))

end Linea.Core.Mixed
