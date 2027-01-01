import Linea.Core.Semantics.Environments
import Linea.Core.Semantics.Codes
import Linea.Core.LiteralStrengthening

/-! Interpret parameters and ordinary fields in the graph model.
small supplies the universe constraint needed for the family code. -/
namespace Linea.Core.Semantics

namespace GraphBuild
open Operations GraphBase GraphCode
open Domain (D Val Vary H Cont app lam push atom beta)

variable {d n k : Nat} {b : Bool} {g : Val d} {e : Val (d+n)}
  {p : Parameters d n}

def params {n : Nat} : Parameters d n → D → Val n → D
  | .nil, f, _ => f
  | .snoc ps _, f, s => app (params ps f (fun i => s i.succ)) (s 0)

def bind {n : Nat} : Parameters d n → (Val (d+n) → D) → Val d → D
  | .nil, h, g => h g
  | .snoc ps _, h, g => bind ps (fun e => lam fun x => h (push e x)) g

def here (e : Val (d+n)) : Val n := fun j => e (Slot.loc j)

theorem opened {t : Term (d+n)} {f : D} (s : Sorted (den (p.bind t) g))
    (k : ∀ v, Fits g p v → Sorted (den t v) → H (params p f (here v)) (den t v)) :
    H f (den (p.bind t) g) := by
  induction p with
  | nil => exact k _ .nil s
  | snoc ps a ih =>
    apply ih s
    intro v hv hs
    apply piIntro hs
    intro x hx hu
    exact k _ (.snoc hv hx) hu

theorem globalsEq (fit : Fits g p e) (j : Fin d) :
    e (Slot.decl j) = g (Slot.decl (n := 0) j) := by
  induction fit with
  | nil => rfl
  | snoc _ _ ih => rw [Slot.decl_succ]; exact ih

theorem paramsDen (ps : Parameters d k) (t : Term (d+n)) (s : Fin k → Term (d+n)) :
    den (ps.applyTo t s) e = params ps (den t e) (fun j => den (s j) e) := by
  induction ps with
  | nil => rfl
  | snoc ps a ih => rw [Parameters.applyTo,den,ih]; rfl

theorem headDen {F : Family d} {v : Val (d+F.arity)} (fit : Fits g F.params v) (j : Key d) :
    den (F.head j) v = params F.params (g (Slot.decl (n := 0) j.level)) (here v) := by
  rw [Family.head,paramsDen,Key.term,den,globalsEq fit]
  rfl

theorem ignore (ps : Parameters d n) (u : Val n) (f : D) :
    params ps (discard n f) u = f := by
  induction ps generalizing f with
  | nil => rfl
  | @snoc k ps a ih =>
    have eq : Operations.discard (k+1) f = Operations.discard k (lam fun _ => f) := by
      clear ih a ps u
      induction k with
      | zero => rfl
      | succ k ih => rw [Operations.discard,ih]; rfl
    rw [eq, params, ih, beta (.cst _)]

def fork (cs : List (Constructor d b n)) (v : Val (d+n)) :=
  if b then lam (fun i => code cs v i) else code cs v (atom .refl)

def interp (F : Family d) (g : Val d) := bind F.params (fork F.ctors) g

theorem cancel (fit : Fits g p e) {h : Val (d+n) → D}
    (hc : ∀ u : D → Val (d+n), Vary u → Cont (fun x => h (u x))) :
    params p (bind p h g) (here e) = h e := by
  induction fit with
  | nil => rfl
  | @snoc k ps v a x hp hx ih =>
    change app (params ps (bind ps (fun w => lam fun y => h (push w y)) g) (here v)) x = _
    rw [ih (fun _ hu => .abs fun _ => hc _ (hu.more (.cst _)))]
    exact beta (hc _ ((Vary.cst v).more .id)) _

theorem evaluated (laws : Laws) (F : Family d) {v : Val (d+F.arity)}
    (fit : Fits g F.params v) :
    params F.params (interp F g) (here v) = fork F.ctors v := by
  apply cancel fit
  intro u hu
  unfold fork
  split
  · exact .abs fun _ => laws.codeCont _ hu (.cst _)
  · exact laws.codeCont _ hu (.cst _)

end GraphBuild

/-! Interpret the literal formation derivations in the graph model.
Only the slots used by the subject must already be realized. -/
namespace GraphTypes
open GraphBase Operations
open Domain (D Val push H atom node app lam dom fam enter readG domG raiseG piG)

variable {d n k l : Nat} {b : Bool}

def Visible (Γ : Context n) (p : Fin n → Prop) (e : Val n) :=
  ∀ i, p i → H (e i) (den (Γ i) e)

theorem Visible.more {Γ : Context n} {p : Fin n → Prop} {e : Val n}
    {a : Term n} {x : D} {v : Prop} (r : Visible Γ p e)
    (hx : v → H x (den a e)) :
    Visible (Context.push Γ a) (Slot.cons v p) (push e x) := by
  intro i hi
  cases i using Fin.cases with
  | zero =>
    rw [Context.push, Slot.cons_zero, Term.weaken, Operations.rename]
    exact hx hi
  | succ i =>
    rw [Context.push, Slot.cons_succ, Term.weaken, Operations.rename]
    exact r i hi

/-- A literal lambda has no explicit codomain formation premise. The
realizer of its body gives a graph at each inhabited input instead. -/
private theorem lambdaH {e : Val n} {a : Term n} {t c : Term (n+1)}
    {q : Grade} (ha : H (den a e) (atom (.u l)))
    (h : ∀ x, H x (den a e) → H (den t (push e x)) (den c (push e x))) :
    H (den (.lam q a t) e) (den (.pi q a c) e) := by
  have g : Sorted (den (.pi q a c) e) := by
    apply domG (P := Domain.F (dom (den a e)) (fam (lam fun x => den c (push e x))))
    refine .pi rfl (raiseG ha.graph (fun _ _ => trivial)) ?_
    intro x hx
    simp only [fam, lamBeta]
    obtain ⟨_,gc,_⟩ := h x hx
    exact domG gc
  apply (piRead g).mpr
  intro x hx
  rw [den, lamBeta]
  exact h x hx

theorem literal {Γ : Context (d+n)} {p : Fin (d+n) → Prop} {e : Val (d+n)}
    {t a : Term (d+n)} (h : Literal.Derives d Γ t a) (s : Within p t)
    (r : Visible Γ p e) : H (den t e) (den a e) := by
  induction h with
  | var => exact r _ s
  | univ => exact enter (.uni rfl (by exact Nat.lt_succ_self _))
  | pi _ _ ih jh =>
    rw [den, den]
    refine enter (piG (ih s.1 r) ?_)
    intro x hx
    rw [lamBeta]
    exact jh s.2 (r.more fun _ => hx)
  | lam _ _ ih jh =>
    exact lambdaH (ih s.1 r) fun _ hx => jh s.2 (r.more fun _ => hx)
  | app _ _ ih jh =>
    rw [den, discharge]
    exact piApply (ih s.1 r) (jh s.2 r)

variable {ds : Families d} {g : Val d}

/-- Loading checks support and formation of every entry at its own
level. An interpretation of earlier entries suffices to sort its type. -/
theorem slotU (ok : ds.load = true) (i : Fin d) (p : Prior ds.types g i.rev) :
    ∃ j, H (den (ds.types i) g) (atom (.u j)) := by
  obtain ⟨s,j,h⟩ := Families.sorted_entry ok i
  exact ⟨j, literal (n := 0) (d := d) (Literal.derives h) (Within.scope s)
    (fun k hk => p k ((Families.earlier_slot _ _).mp hk))⟩

theorem slot (ok : ds.load = true) (i : Fin d) (p : Prior ds.types g i.rev) :
    Sorted (den (ds.types i) g) := by
  obtain ⟨_,h⟩ := slotU ok i p
  exact raiseG h.graph (fun _ _ => trivial)

theorem opened {Γ : Context d} {f : Fin d} {ps : Parameters d n} {e : Val (d+n)}
    (p : Prior Γ g f) (fit : Fits g ps e) :
    Visible (ps.context Γ) (allowed (fun j => j.val < f.val)) e := by
  induction fit with
  | nil =>
    intro i hi
    apply p
    cases i using Slot.cases (d := d) (n := 0) with
    | l i => exact Fin.elim0 i
    | g i =>
      rw [allowed, Slot.split_decl] at hi
      simp only [Slot.decl, Fin.rev]
      omega
  | snoc _ hx ih =>
    rw [Uses.push]
    exact ih.more fun _ => hx

/-- At a child binder the new argument is completely arbitrary.
Independence hides it while checking the remaining ordinary domains. -/
theorem fields {Γ : Context (d+n)} {p : Fin (d+n) → Prop} {e : Val (d+n)}
    {fs : Fields d b n} {f : Term (d+n)} {i : Nat}
    (h : Literal.Derives d Γ (fs.ctor f) (.univ i)) (le : i ≤ l)
    (s : fs.independent p) (r : Visible Γ p e) : GraphCode.Ordinary l fs e := by
  induction fs generalizing i with
  | result => exact True.intro
  | field _ _ _ ih =>
    rw [Fields.ctor] at h
    cases h with
    | pi ha ht =>
      have small := literal ha s.1 r
      refine ⟨enter (raiseG small.graph ?_), ?_⟩
      · exact fun _ lt => Nat.lt_of_lt_of_le lt (Nat.le_trans (Nat.le_max_left _ _) le)
      · intro x hx
        exact ih ht (Nat.le_trans (Nat.le_max_right _ _) le) s.2 (r.more fun _ => hx)
  | child _ _ _ ih =>
    rw [Fields.ctor] at h
    cases h with
    | pi _ ht =>
      intro x
      exact ih ht (Nat.le_trans (Nat.le_max_right _ _) le) s.2 (r.more fun h => False.elim h)

variable {F : Family d} {e : Val (d+F.arity)}

theorem ordinary (ok : ds.admit = true) (m : F ∈ ds) (p : Prior ds.types g F.key.level)
    (fit : Fits g F.params e) {c : F.Ctor} (mc : c ∈ F.ctors) :
    GraphCode.Ordinary F.universeLevel c.fields e :=
  fields (Literal.derives (Literal.complete (Families.body_level ok m mc))) (Nat.le_refl _)
    (Families.independent ok m mc) (opened p fit)

theorem small (ok : ds.admit = true) (m : F ∈ ds) (p : Prior ds.types g F.key.level)
    (fit : Fits g F.params e) : GraphCode.Small F.universeLevel F.ctors e :=
  fun _ mc => ordinary ok m p fit mc

end GraphTypes

end Linea.Core.Semantics
