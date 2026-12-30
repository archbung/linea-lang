import Linea.Core.Recovery
import Linea.Core.UsagePreservation

/-! Preservation for a single loaded library, including under binders.
Typing and payment use the same generated signature. No termination or
positivity premise is needed for finite reduction. -/
namespace Linea.Core
open Dispatch
variable {d n k : Nat} {ds : Library d} {D : Family d} {Γ : Context (d+n)}
  {s : Subst (d+k) (d+n)} {x y A : Term (d+n)}

/-- A recursive field consumes two method arguments. The child and its
recursive answer leave exactly the method type for the remaining fields. -/
private theorem Ready.supplyChild (w : Ready ds Γ) {t : Subst (d+k) (d+n)}
    {F G c r P f : Term (d+n)} {q : Grade} {j : Index d D.index.isSome k}
    {fs : Fields d D.index.isSome (k+1)}
    (rel : Related ds s t) (families : Conv ds F G)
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
    ∃ i : Index d D.index.isSome n, Conv ds (indexed (F.subst s) i) A ∧
      ∀ {t : Subst (d+k) (d+n)} {G c' r P f : Term (d+n)}, Related ds s t →
      Conv ds (F.subst s) G → Conv ds c c' →
      RecursiveCall D ds Γ r (F.subst s) P → Typed ds Γ f (D.method G P c' t fs) →
      ∃ Y, Typed ds Γ (supply D r f s fs xs) Y ∧
        Conv ds Y (.app .zero (indexed P i) (applyArgs c xs)) := by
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

/-- Root dispatch preserves the type in a ready context. Read the selected
method from the eliminator, then use recover on the constructor. Only
after inject relates their parameters can we supply the recursive answers. -/
theorem Ready.iota (w : Ready ds Γ) (h : Typed ds Γ x A) (e : step ds x = some y) :
    Typed ds Γ y A := by
  obtain ⟨r,c,ps,qs,P,ms,j,xs,f,hd,hc,hp,hq,len,ok,pick,rfl,rfl⟩ := decompose e
  let D := r.scheme
  obtain ⟨mem,_,row⟩ := selected hd
  have ctor := List.mem_of_find?_eq_some hc
  have entry : ∀ {z}, z ∈ r.owner.entries → z ∈ ds.entries :=
    fun h => List.mem_flatMap.mpr ⟨_,mem,h⟩
  have elim : (D.elim,D.eliminatorType) ∈ ds.entries := entry row
  have cons : (c.key,D.constructorType c) ∈ ds.entries :=
    entry (.tail _ (List.mem_append_left _ (List.mem_map_of_mem ctor)))
  let s := env D.arity qs
  let t := env D.arity ps
  have p : Fixed s := env_fixed _
  have q : Fixed t := env_fixed _
  have psEq : D.params.values t = ps := D.params.back _ hp
  have qsEq : D.params.values s = qs := D.params.back _ hq
  -- Invert the eliminator with its own parameters ps.
  have B : Has ds Γ (block D ps P ms) := Has.index (Has.fn ⟨_,h⟩)
  unfold block at B
  unfold Family.eliminatorType at elim
  have pr := D.params.principal w q elim (by rw [psEq]; exact B.head.fn)
  rw [psEq,Term.subst] at pr
  have next := (pr.advance w B.head).2
  rw [Family.open_methods] at next
  obtain ⟨base,choose⟩ := next.methods w B len
  have selectedMethod := choose (fun a => a.key.level.val == c.key.level.val) hc pick
  rw [Family.result_eq] at base
  obtain ⟨scrutineeTyped,resultType⟩ := base.suffix w j h
  -- Recover the constructor's index using qs before relating qs to ps.
  have constructorCall : Has ds Γ (applyArgs (many .zero c.key.term qs) xs) := ⟨_,scrutineeTyped⟩
  unfold Family.constructorType Family.constructorBody at cons
  have constructorType := D.params.principal w p cons (by rw [qsEq]; exact constructorCall.head)
  rw [qsEq] at constructorType
  obtain ⟨i,familyAgreement,supplyMethod⟩ := w.recover (D := D) constructorType scrutineeTyped ok
  obtain ⟨parameterAgreement,indexAgreement⟩ := r.owner.inject w.load mem p q familyAgreement
  have constructorAgreement := parameterAgreement.sub (D.head c.key)
  rw [D.head_sub _ p,qsEq] at constructorAgreement
  -- Agreement lets us reuse the eliminator at each child's index.
  have recursiveAnswers : RecursiveCall D ds Γ (block D ps P ms) ((D.head D.key).subst s) P :=
    fun i _ hx => w.recurse i parameterAgreement (parameterAgreement.sub _)
      (r.owner.principal w mem p) base.ty hx
  obtain ⟨_,supplied,motiveType⟩ :=
    supplyMethod parameterAgreement (parameterAgreement.sub _) constructorAgreement
      recursiveAnswers selectedMethod
  obtain ⟨_,targetSorted⟩ := h.regular w.valid
  have atScrutinee :=
    (Conv.app _ (indexAgreement P) (.refl (applyArgs (many .zero c.key.term qs) xs))).trans resultType
  exact .conv supplied targetSorted (motiveType.trans atScrutinee)

theorem HasType.steps (w : Ready ds Γ) (h : Typed ds Γ x A) (e : Steps ds x y) :
    Typed ds Γ y A := by
  induction e with
  | nil => exact h
  | snoc _ r ih => exact w.preserve (fun w => w.iota) ih r

variable {l : Locals d n} {u : Budget n}

/-- Every finite compatible path retains the original expected type and
supplied budget, even for loaded libraries that fail admission. -/
theorem Checks.preserve (ok : ds.load = true) (h : Checks ds.signature (Conv ds) l x A u)
    (e : Steps ds x y) : Checks ds.signature (Conv ds) l y A u :=
  Checks.build
    (valid := h.valid)
    (typed := h.typed.steps (h.valid.ready ok) e)
    (usage := h.usage.steps ok e)

theorem Program.preserve (p : Program d) (h : Checks p.signature (Conv p.families) l x A u)
    (e : Steps p.families x y) : Checks p.signature (Conv p.families) l y A u :=
  h.preserve (Library.loaded p.admitted) e

/-- Two paths following substitution join at the substituted expected
type and the transported allowance. The allowance need not be least. -/
theorem Checks.join {m} {r : Locals d m} {s : Subst (d+n) (d+m)} {M : Matrix n m}
    {a b : Term (d+m)} (ok : ds.load = true) (h : Checks ds.signature (Conv ds) l x A u)
    (v : r.Valid ds.signature (Conv ds)) (p : Fixed s)
    (k : Images ds (l.context ds.signature) (r.context ds.signature) s)
    (pay : Usage.Rows ds.signature s M u) (left : Steps ds (x.subst s) a)
    (right : Steps ds (x.subst s) b) :
    ∃ y, Steps ds a y ∧ Steps ds b y ∧ Checks ds.signature (Conv ds) r y (A.subst s) (M.act u) := by
  obtain ⟨y,g,f⟩ := confluence ok left right
  exact ⟨y,g,f,(h.subst v p k pay).preserve ok (left.trans g)⟩

end Linea.Core
