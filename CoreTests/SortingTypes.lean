import CoreTests.Prelude

/-! A finite typing check for the open templates. Type computation in
these templates only needs β. A failed check gives no negative result. -/
namespace Tests.Sorting.Types
open Linea.Core Checker Tests.Prelude
variable {m n : Nat}

private def applyHead (q : Grade) (f x : Term m) :=
  match f with
  | .lam r _ b => if r = q then b.instantiate x else Term.app q f x
  | _ => .app q f x

private def sweep {m : Nat} : Term m → Term m
  | .var i => .var i
  | .univ i => .univ i
  | .app q f x => applyHead q (sweep f) (sweep x)
  | .lam q a b => .lam q (sweep a) (sweep b)
  | .pi q a b => .pi q (sweep a) (sweep b)

-- Two passes expose enough redexes for these finite comparisons.
-- The proof uses reachability, so it need not show normality.
private def norm (t : Term m) := sweep (sweep t)

-- Reduce the inferred codomain after instantiation. The domain check
-- uses conversion, leaving the original annotations on the binders.
private def infer {m : Nat} (Γ : Context m) : Term m → Option (Term m)
  | .var i => some (Γ i)
  | .univ i => some (.univ (i+1))
  | .pi _ a b => do
    let .univ i ← infer Γ a | none
    let .univ j ← infer (Context.push Γ a) b | none
    return .univ (max i j)
  | .lam q a b => do
    let .univ _ ← infer Γ a | none
    let B ← infer (Context.push Γ a) b
    return .pi q a B
  | .app q f x => do
    let .pi r a b ← infer Γ f | none
    let y ← infer Γ x
    if q = r ∧ norm a = norm y then return sweep (b.instantiate x) else none

private def valid (ds : Library width) : {n : Nat} → Locals width n → Bool
  | _, .empty => true
  | _, .push l a =>
    valid ds l && match infer (l.context ds.signature) a with
      | some (.univ _) => true
      | _ => false

/-- Isolate static comparison to test typed terms that fail payment. -/
def compares (ds : Library width) (l : Locals width n) (t a : T n) : Bool :=
  match infer (l.context ds.signature) a, infer (l.context ds.signature) t with
  | some (.univ _), some b => decide (norm a = norm b)
  | _, _ => false

/-- Accept only formed requests with the stated usage and a successful
β comparison. This is a sufficient check for the fixed templates. -/
def check (ds : Library width) (l : Locals width n) (t a : T n) (u : Budget n) : Bool :=
  ds.admit && valid ds l && Usage.check ds.signature t u && compares ds l t a

variable {ds : Library width} {Γ : Context (width+n)} {a t x : T n}

private theorem headSteps (q : Grade) (f x : T n) :
    Mixed.Steps ds.program (.app q f x) (applyHead q f x) := by
  cases f <;> try exact .nil
  rename_i r a b
  by_cases e : r = q
  · subst r
    rw [applyHead,ite_eq_left rfl]
    exact .snoc .nil .beta
  · rw [applyHead,ite_eq_right e]
    exact .nil

private theorem steps {n : Nat} (t : T n) : Mixed.Steps ds.program t (sweep t) := by
  cases t with
  | var | univ => exact .nil
  | pi q a b =>
    exact ((steps a).map (fun u => Term.pi q u b) (.piL ·)).trans
      ((steps (n := n+1) b).map (Term.pi q (sweep a)) (.piR ·))
  | lam q a b =>
    exact ((steps a).map (fun u => Term.lam q u b) (.lamL ·)).trans
      ((steps (n := n+1) b).map (Term.lam q (sweep a)) (.lamR ·))
  | app q f x =>
    exact ((steps f).map (fun u => Term.app q u x) (.appL ·)).trans
      (((steps x).map (Term.app q (sweep f)) (.appR ·)).trans (headSteps q _ _))
termination_by sizeOf t

private theorem converted (h : norm x = norm a) : Mixed.Conv ds.program x a := by
  have p (u : T n) : Mixed.Conv ds.program u (norm u) :=
    Mixed.Steps.conv ((steps u).trans (steps _))
  exact (p x).trans (h.symm ▸ (p a).symm)

private theorem preserveSteps {b : T n} (w : Mixed.Ready ds Γ)
    (h : Mixed.Typed ds Γ t a) (path : Mixed.Steps ds.program t b) :
    Mixed.Typed ds Γ b a := by
  induction path with
  | nil => exact h
  | snoc _ s ih => exact w.preserve (fun z => z.root) ih s

private theorem inferred {n : Nat} {Γ : Context (width+n)} {a t : T n} (w : Mixed.Ready ds Γ)
    (h : infer Γ t = some a) : Mixed.Typed ds Γ t a := by
  cases t with
  | var | univ =>
    simp only [infer,Option.some.injEq] at h
    subst a
    first | exact .var | exact .univ
  | pi q x y =>
    rw [infer] at h
    obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
    cases b <;> try contradiction
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    cases c <;> cases h
    have hx := inferred w hb
    exact .pi hx (inferred (n := n+1) (w.push hx) hc)
  | lam q x y =>
    rw [infer] at h
    obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
    cases b <;> try contradiction
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have hx := inferred w hb
    have hy := inferred (n := n+1) (w.push hx) hc
    obtain ⟨_,ht⟩ := Mixed.Typed.regular hy (w.push hx).valid
    exact .lam hx ht hy
  | app q f x =>
    rw [infer] at h
    obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
    cases b <;> try contradiction
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> try contradiction
    rename_i eq
    cases h
    obtain ⟨rfl,e⟩ := eq
    have app := w.apply (inferred w hb) (inferred w hc) (converted e.symm)
    obtain ⟨_,ty⟩ := Mixed.Typed.regular app w.valid
    exact .conv app (preserveSteps w ty (steps _)) (steps _).conv
termination_by sizeOf t

private theorem validSound {n : Nat} (ok : ds.load = true) {l : Locals width n}
    (h : valid ds l = true) : Valid ds l := by
  induction l with
  | empty => trivial
  | push l a ih =>
    rw [valid,Bool.and_eq_true] at h
    have v := ih h.1
    obtain ⟨_,p⟩ := h
    split at p <;> try contradiction
    exact ⟨v,_,inferred (Mixed.Ready.ofValid v ok) ‹_›⟩

theorem typed {l : Locals width n} (ok : ds.load = true)
    (v : Valid ds l) (k : compares ds l t a = true) : Typing ds l t a := by
  have w := Mixed.Ready.ofValid v ok
  unfold compares at k
  split at k <;> try contradiction
  rename_i hA ht
  exact .conv (inferred w ht) (inferred w hA) (converted (of_decide_eq_true k).symm)

/-- Replay the positive check in the full five-form judgment. -/
theorem sound {l : Locals width n} {u : Budget n} (h : check ds l t a u = true) :
    Judgment ds l t a u := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨ok,g⟩,pay⟩,k⟩ := h
  have load := Library.loaded ok
  have v := validSound load g
  exact ⟨ok,v,typed load v k,(Usage.check_iff ..).mp pay⟩

end Tests.Sorting.Types
