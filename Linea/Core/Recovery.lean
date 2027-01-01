import Linea.Core.Parameters

/-! Invert an eliminator application up to conversion. For a recursive
field, recover the type of its index from the child's family application. -/
namespace Linea.Core
open Dispatch
variable {d n k : Nat} {ds : Families d} {D : Family d} {Γ : Context (d+n)}
  {s t : Subst (d+k) (d+n)} {q : Grade} {A F G r P f x : Term (d+n)}

def resultAt (q : Grade) (F P : Term (d+n)) (s : Subst (d+k) (d+n)) :
    Option (Term (d+k)) → Term (d+n)
  | none => .pi q F (.app .zero P.weaken (.var 0))
  | some a => .pi .zero (a.subst s) (.pi q (.app .zero F.weaken (.var 0))
      (.app .zero (Term.app .zero P.weaken (.var 0)).weaken (.var 0)))

def familyAt (u : Nat) (s : Subst (d+k) (d+n)) : Option (Term (d+k)) → Term (d+n)
  | none => .univ u
  | some a => .pi .zero (a.subst s) (.univ u)

theorem Family.result_eq (D : Family d) (s : Subst (d+D.arity) (d+n)) (P : Term (d+n)) :
    D.result s P = resultAt D.scrut ((D.head D.key).subst s) P s D.index := by
  unfold result
  cases D.index <;> rfl

theorem Family.principal (w : Ready ds Γ) (D : Family d) (mem : D ∈ ds)
    {s : Subst (d+D.arity) (d+n)} (p : Fixed s)
    (h : Has ds Γ ((D.head D.key).subst s)) :
    Principal ds Γ ((D.head D.key).subst s) (familyAt D.universeLevel s D.index) := by
  rw [D.head_sub _ p] at h ⊢
  have lookup : (D.key,D.familyType) ∈ ds.entries :=
    List.mem_flatMap.mpr ⟨D,mem,by simp [Family.entries]⟩
  unfold Family.familyType at lookup
  have pr := D.params.principal w p lookup h
  cases e : D.index <;> rw [e] at pr <;> exact pr

theorem Principal.suffix (w : Ready ds Γ) {o : Option (Term (d+k))} (j : Index d o.isSome n)
    (pr : Principal ds Γ r (resultAt q F P s o))
    (h : Typed ds Γ (.app q (indexed r j) x) A) :
    Typed ds Γ x (indexed F j) ∧ Conv ds (.app .zero (indexed P j) x) A := by
  have ht : Has ds Γ (.app q (indexed r j) x) := ⟨_,h⟩
  cases o with
  | none =>
    cases j
    rw [resultAt] at pr
    obtain ⟨X,H⟩ := pr.advance w ht
    rw [Term.open_app,Term.instantiate_weaken,Term.open_var] at H
    exact ⟨X,H.unique h⟩
  | some a =>
    cases j with
    | atTerm i =>
      rw [resultAt] at pr
      have first := (pr.advance w ht.fn).2
      simp only [Term.open_pi,Term.open_app,Term.open_var,Term.instantiate_weaken,Term.subst,
        Term.subst_weaken,Term.open_weak] at first
      obtain ⟨X,H⟩ := first.advance w ht
      rw [Term.open_app,Term.instantiate_weaken] at H
      exact ⟨X,H.unique h⟩

theorem Ready.recurse (w : Ready ds Γ) {o : Option (Term (d+k))} {u}
    (j : Index d o.isSome n) (rel : Related ds s t) (e : Conv ds F G)
    (family : Has ds Γ F → Principal ds Γ F (familyAt u s o))
    (base : Typed ds Γ r (resultAt q G P t o))
    (child : Typed ds Γ x (indexed F j)) :
    Typed ds Γ (.app q (indexed r j) x) (.app .zero (indexed P j) x) := by
  cases o with
  | none =>
    cases j
    rw [resultAt] at base
    have H := w.apply base child e
    rw [Term.open_app,Term.instantiate_weaken,Term.open_var] at H
    exact H
  | some a =>
    cases j with
    | atTerm i =>
      obtain ⟨_,h⟩ := child.regular w.valid
      have ht : Has ds Γ (.app .zero F i) := ⟨_,h⟩
      have pr := family ht.fn
      rw [familyAt] at pr
      have I := (pr.advance w ht).1
      rw [resultAt] at base
      have first := w.apply base I (rel.sub a)
      simp only [Term.open_pi,Term.open_app,Term.open_var,Term.instantiate_weaken,Term.subst,
        Term.subst_weaken,Term.open_weak] at first
      have H := w.apply first child (.app .zero e (.refl i))
      rw [Term.open_app,Term.instantiate_weaken] at H
      exact H

theorem Has.index {b} {i : Index d b n} (h : Has ds Γ (indexed f i)) : Has ds Γ f := by
  cases i with
  | none => exact h
  | atTerm => exact Has.fn h

theorem Principal.methods (w : Ready ds Γ) {s : Subst (d+D.arity) (d+n)}
    {cs : List D.Ctor} {ms : List (Term (d+n))}
    (pr : Principal ds Γ r (D.methods s P cs))
    (h : Has ds Γ (many D.methodGrade r ms)) (len : ms.length = cs.length) :
    Principal ds Γ (many D.methodGrade r ms) (D.result s P) ∧
    ∀ (p : D.Ctor → Bool) {c f}, cs.find? p = some c →
      ms[cs.findIdx p]? = some f → Typed ds Γ f
        (D.method ((D.head D.key).subst s) P ((D.head c.key).subst s) s c.fields) := by
  induction cs generalizing r ms with
  | nil =>
    cases ms with
    | cons => contradiction
    | nil => exact ⟨pr,by intros; contradiction⟩
  | cons c cs ih =>
    cases ms with
    | nil => contradiction
    | cons m ms =>
      rw [Family.methods] at pr
      change Has ds Γ (many D.methodGrade (.app D.methodGrade r m) ms) at h
      obtain ⟨M,next⟩ := pr.advance w h.head
      rw [Term.instantiate_weaken] at next
      obtain ⟨H,pick⟩ := ih next h (Nat.succ.inj len)
      refine ⟨H,?_⟩
      intro p c' m' a b'
      cases e : p c <;> simp [List.findIdx_cons,e] at a b'
      · exact pick p a b'
      · subst c' m'; exact M

def Index.eval {b} (s : Subst (d+k) (d+n)) : Index d b k → Index d b n
  | .none => .none
  | .atTerm i => .atTerm (i.subst s)

theorem Index.eval_eq {b} (i : Index d b k) (s : Subst (d+k) (d+n)) (f : Term (d+n)) :
    indexed f (i.eval s) = i.applyTo f s := by cases i <;> rfl

def RecursiveCall (D : Family d) (ds : Families d) (Γ : Context (d+n)) (r F P : Term (d+n)) :=
  ∀ i : Index d D.index.isSome n, ∀ x, Typed ds Γ x (indexed F i) →
    Typed ds Γ (.app D.scrut (indexed r i) x) (.app .zero (indexed P i) x)

end Linea.Core
