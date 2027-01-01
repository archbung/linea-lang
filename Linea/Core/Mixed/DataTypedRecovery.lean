import Linea.Core.Mixed.DataTypedMatch
import Linea.Core.Mixed.Static

/-! Recover the principal eliminator and constructor applications under
mixed conversion. In particular a field index can contain a reducible
observation. `Ready.recover` first recovers that index, then checks the
selected method once the two parameter spines have been related. -/
namespace Linea.Core.Mixed
open Dispatch
variable {d n k : Nat} {ds : Library d} {D : Family d} {Γ : Context (d+n)}
  {s t : Subst (d+k) (d+n)} {q : Grade} {A F G r P f x : Term (d+n)}

theorem familyInject (D : Family d) (ok : load ds = true)
    (headRigid : lookup (program ds) D.key.level = none)
    {s t : Subst (d+D.arity) (d+n)} (hs : Fixed s) (ht : Fixed t)
    {i j : Index d D.index.isSome n}
    (e : Conv (program ds) (indexed ((D.head D.key).subst s) i) (indexed ((D.head D.key).subst t) j)) :
    Related ds s t ∧ ∀ P : Term (d+n), Conv (program ds) (indexed P i) (indexed P j) := by
  have eq (f : Term (d+n)) {b} (i : Index d b n) :
      indexed f i = applyArgs f (suffix i) := by cases i <;> rfl
  rw [D.head_sub _ hs,D.head_sub _ ht,eq,eq,many,many,← Dispatch.append,← Dispatch.append] at e
  obtain ⟨r,h⟩ := Parameters.inject D.params hs ht
    (Conv.apps_inj (disjoint ok) headRigid headRigid e).2
  refine ⟨r,?_⟩
  generalize D.index.isSome = b at i j
  cases i with
  | none => cases j; exact fun _ => .refl _
  | atTerm =>
    cases j
    cases h with
    | cons e _ => exact fun P => .app _ (.refl P) e

theorem familyPrincipal (w : Ready ds Γ) (D : Family d)
    (mem : (D.key, D.familyType) ∈ entries ds)
    {s : Subst (d+D.arity) (d+n)} (p : Fixed s)
    (h : Has ds Γ ((D.head D.key).subst s)) :
    Principal ds Γ ((D.head D.key).subst s) (familyAt D.universeLevel s D.index) := by
  rw [D.head_sub _ p] at h ⊢
  unfold Family.familyType at mem
  have pr := Parameters.principal w D.params p mem h
  cases e : D.index <;> rw [e] at pr <;> exact pr

theorem Principal.suffix (w : Ready ds Γ) {o : Option (Term (d+k))} (j : Index d o.isSome n)
    (pr : Principal ds Γ r (resultAt q F P s o))
    (h : Typed ds Γ (.app q (indexed r j) x) A) :
    Typed ds Γ x (indexed F j) ∧ Conv (program ds) (.app .zero (indexed P j) x) A := by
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
    (j : Index d o.isSome n) (rel : Related ds s t) (e : Conv (program ds) F G)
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
      obtain ⟨_,h⟩ := Typed.regular child w.valid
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

def RecursiveCall (D : Family d) (ds : Library d) (Γ : Context (d+n)) (r F P : Term (d+n)) :=
  ∀ i : Index d D.index.isSome n, ∀ x, Typed ds Γ x (indexed F i) →
    Typed ds Γ (.app D.scrut (indexed r i) x) (.app .zero (indexed P i) x)

/-- A recursive field consumes two method arguments. The child and its
recursive answer leave exactly the method type for the remaining fields. -/
private theorem Ready.supplyChild (w : Ready ds Γ) {t : Subst (d+k) (d+n)}
    {F G c r P f : Term (d+n)} {q : Grade} {j : Index d D.index.isSome k}
    {fs : Fields d D.index.isSome (k+1)}
    (rel : Related ds s t) (families : Conv (program ds) F G)
    (child : Typed ds Γ x (j.applyTo F s)) (recs : RecursiveCall D ds Γ r F P)
    (method : Typed ds Γ f (D.method G P c t (.child q j fs))) :
    Typed ds Γ
      (.app (D.fieldGrade q) (.app (D.childGrade q) f x) (.app D.scrut (j.applyTo r s) x))
      (D.method (k := k+1) G P (.app q c x) (Slot.cons x t) fs) := by
  rw [Family.method] at method
  have expectingAnswer := w.apply method child (rel.index j families)
  rw [Term.open_pi,Term.open_app,Term.instantiate_weaken,Term.open_var,
    Term.subst_weaken] at expectingAnswer
  have answer := recs (j.eval s) x (by rw [Index.eval_eq]; exact child)
  rw [Index.eval_eq,Index.eval_eq] at answer
  have remaining := w.apply expectingAnswer answer (.app _ (rel.index j (.refl P)) (.refl x))
  rw [Term.instantiate_weaken] at remaining
  change Typed ds Γ _ ((D.method (n := n+1) _ _ _ _ fs).instantiate x) at remaining
  rw [Family.open_method] at remaining
  exact remaining

/-- First recover the result index from the constructor. Defer the method
application until family injectivity reconciles the two parameter lists. -/
theorem Ready.recover (w : Ready ds Γ) {F : Term (d+k)} {c : Term (d+n)}
    {xs : Args (d+n)} {fs : Fields d D.index.isSome k}
    (pr : Principal ds Γ c ((fs.ctor F).subst s))
    (h : Typed ds Γ (applyArgs c xs) A) (ok : xs.map Prod.fst = fieldGrades fs) :
    ∃ i : Index d D.index.isSome n, Conv (program ds) (indexed (F.subst s) i) A ∧
      ∀ {t : Subst (d+k) (d+n)} {G c' r P f : Term (d+n)}, Related ds s t →
      Conv (program ds) (F.subst s) G → Conv (program ds) c c' →
      RecursiveCall D ds Γ r (F.subst s) P → Typed ds Γ f (D.method G P c' t fs) →
      ∃ Y, Typed ds Γ (supply D r f s fs xs) Y ∧
        Conv (program ds) Y (.app .zero (indexed P i) (applyArgs c xs)) := by
  induction fs generalizing c xs with
  | result i =>
    cases xs with
    | cons => contradiction
    | nil =>
      rw [Fields.ctor,Index.opened] at pr
      refine ⟨i.eval s,by rw [Index.eval_eq]; exact pr.unique h,?_⟩
      intro t G c' r P f rel _ ec _ hf
      rw [Index.eval_eq]
      exact ⟨_,hf,.app _ (rel.index i (.refl P)).symm ec.symm⟩
  | field q a fs ih =>
    cases xs with
    | nil => contradiction
    | cons p xs =>
      obtain ⟨_,x⟩ := p
      obtain ⟨rfl,tail⟩ := List.cons.inj ok
      rw [Fields.ctor,Term.subst] at pr
      have H : Has ds Γ (applyArgs (.app _ c x) xs) := ⟨_,h⟩
      obtain ⟨X,next⟩ := pr.advance w H.head
      rw [Term.open_sub] at next
      obtain ⟨i,resultType,supplyTail⟩ := ih next h tail
      have wk : F.weaken.subst (Slot.cons x s) = F.subst s := by
        rw [Term.weaken,Term.subst_rename]; rfl
      rw [wk] at resultType supplyTail
      refine ⟨i,resultType,?_⟩
      intro t G c' r P f rel eF ec recs hf
      rw [Family.method] at hf
      have M := w.apply hf X (rel.sub a)
      rw [Family.open_method] at M
      exact supplyTail (rel.push (.refl x)) eF (.app _ ec (.refl x)) recs M
  | child q j fs ih =>
    cases xs with
    | nil => contradiction
    | cons p xs =>
      obtain ⟨_,x⟩ := p
      obtain ⟨rfl,tail⟩ := List.cons.inj ok
      rw [Fields.ctor,Term.subst,Index.opened] at pr
      have H : Has ds Γ (applyArgs (.app _ c x) xs) := ⟨_,h⟩
      obtain ⟨X,next⟩ := pr.advance w H.head
      rw [Term.open_sub] at next
      obtain ⟨i,resultType,supplyTail⟩ := ih next h tail
      have wk : F.weaken.subst (Slot.cons x s) = F.subst s := by
        rw [Term.weaken,Term.subst_rename]; rfl
      rw [wk] at resultType supplyTail
      refine ⟨i,resultType,?_⟩
      intro t G c' r P f rel eF ec recs hf
      have remaining := w.supplyChild rel eF X recs hf
      exact supplyTail (rel.push (.refl x)) eF (.app _ ec (.refl x)) recs remaining

end Linea.Core.Mixed
