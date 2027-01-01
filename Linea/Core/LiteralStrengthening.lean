import Linea.Core.Positivity
import Linea.Core.Support

/-!
Constructor annotations are scoped over all preceding fields. Literal
inference forces a stronger property. Earlier declarations cannot mention
the family, so the type of a recursive child cannot match any domain
available in an annotation. This argument relies on syntactic equality.
-/
namespace Linea.Core

variable {d k n m : Nat} {b : Bool}

/-- Support of an optional index in the current telescope. -/
def Index.supported (p : Fin (d+k) → Prop) : Index d b k → Prop
  | .none => True
  | .atTerm i => Within p i

/-- Each ordinary field extends the allowed slots. The child itself is
excluded from every following domain and index, including the result. -/
def Fields.independent {k} (p : Fin (d+k) → Prop) : Fields d b k → Prop
  | .result i => i.supported p
  | .field _ a rest => Within p a ∧ independent (k := k+1) (Slot.cons True p) rest
  | .child _ i rest => i.supported p ∧ independent (k := k+1) (Slot.cons False p) rest

namespace Literal.Strengthening

-- A child can be returned by a lambda. Track its inaccessible type head
-- through products as well as through the original family application.
private def Blocked {k} (p : Fin k → Prop) : Term k → Prop
  | .var i => ¬ p i
  | .app _ t _ => Blocked p t
  | .pi _ a b => Within p a ∧ Blocked (Slot.cons True p) b
  | _ => False

variable {p : Fin k → Prop} {t a : Term k}

private theorem Blocked.excludes (h : Blocked p t) (e : Within p t) : False := by
  induction t with
  | var => exact h e
  | app _ _ _ ih _ => exact ih h e.1
  | pi _ _ _ _ ih => exact ih h.2 e.2
  | _ => exact h

private theorem Blocked.subst {r : Fin m → Prop} {s : Subst k m}
    (h : Blocked p t) (ok : ∀ i, p i → Within r (s i))
    (bad : ∀ i, ¬ p i → ∃ j, s i = .var j ∧ ¬ r j) :
    Blocked r (t.subst s) := by
  induction t generalizing m with
  | var i =>
    obtain ⟨j,e,hj⟩ := bad i h
    rw [Term.subst,e]
    exact hj
  | app _ _ _ ih _ => exact ih h ok bad
  | pi _ _ _ _ ih =>
    refine ⟨h.1.subst ok, ih h.2 ?_ ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact fun _ => True.intro
      | succ i => exact fun u => (ok i u).rename (s := Fin.succ) (fun _ e => e)
    · intro i u
      cases i using Fin.cases with
      | zero => exact False.elim (u True.intro)
      | succ i =>
        obtain ⟨j,e,hj⟩ := bad i u
        exact ⟨j.succ, congrArg Term.weaken e, hj⟩
  | _ => exact h

private theorem Blocked.weaken (h : Blocked p t) (v : Prop) :
    Blocked (Slot.cons v p) t.weaken := by
  rw [Term.weaken,Term.rename_eq_subst]
  exact h.subst (fun _ e => e) (fun i e => ⟨i.succ,rfl,e⟩)

private def Split (p : Fin k → Prop) (t a : Term k) :=
  (Within p t ∧ Within p a) ∨ Blocked p a

private theorem Split.term (h : Split p t a) (e : Within p a) : Within p t :=
  h.elim And.left (fun u => False.elim (u.excludes e))

private theorem Split.weaken (h : Split p t a) (v : Prop) :
    Split (Slot.cons v p) t.weaken a.weaken := by
  rcases h with ⟨ht,ha⟩ | u
  · exact .inl ⟨ht.rename (fun _ e => e),ha.rename (fun _ e => e)⟩
  · exact .inr (u.weaken v)

private theorem openScope {x : Term k} (hx : Within p x) :
    ∀ i, Slot.cons True p i → Within p (Fin.cases x Term.var i) := by
  intro i
  cases i using Fin.cases
  · exact fun _ => hx
  · exact fun e => e

private def Good (Γ : Context k) (visible p : Fin k → Prop) :=
  ∀ i, visible i → Split p (.var i) (Γ i)

private theorem Good.push {Γ : Context k} {visible : Fin k → Prop}
    (g : Good Γ visible p) {v : Prop} (h : (v ∧ Within p a) ∨ Blocked p a) :
    Good (Context.push Γ a) (Slot.cons True visible) (Slot.cons v p) := by
  intro i e
  cases i using Fin.cases with
  | zero =>
    rcases h with ⟨v,ha⟩ | u
    · exact .inl ⟨v,ha.rename (s := Fin.succ) (fun _ e => e)⟩
    · exact .inr (u.weaken _)
  | succ i => exact (g i e).weaken _

private theorem classify {Γ : Context (d+n)} {visible p : Fin (d+n) → Prop}
    {t a : Term (d+n)} (h : Derives d Γ t a) (g : Good Γ visible p)
    (e : Within visible t) : Split p t a := by
  induction h with
  | var => exact g _ e
  | univ => exact .inl ⟨True.intro,True.intro⟩
  | pi _ _ ih jh =>
    have A := (ih g e.1).term True.intro
    have B := (jh (g.push (.inl ⟨True.intro,A⟩)) e.2).term True.intro
    exact .inl ⟨⟨A,B⟩,True.intro⟩
  | lam _ _ ih jh =>
    have A := (ih g e.1).term True.intro
    rcases jh (g.push (.inl ⟨True.intro,A⟩)) e.2 with ⟨u,v⟩ | w
    · exact .inl ⟨⟨A,u⟩,A,v⟩
    · exact .inr ⟨A,w⟩
  | app _ _ ih jh =>
    have arg := jh g e.2
    rcases ih g e.1 with ⟨u,v⟩ | w
    · have x := arg.term v.1
      exact .inl ⟨⟨u,x⟩,v.2.subst (openScope x)⟩
    · have x := arg.term w.1
      refine .inr (w.2.subst (openScope x) ?_)
      intro i ne
      cases i using Fin.cases with
      | zero => exact False.elim (ne True.intro)
      | succ j => exact ⟨j,rfl,ne⟩

variable {f : Fin d} {Γ : Context (d+n)} {p : Fin (d+n) → Prop}

private abbrev prior (f : Fin d) := fun j : Fin d => j.val < f.val

private theorem fromScope {a : Term (d+n)} (h : inScope (earlier f) a = true) :
    Within (allowed (prior f)) a := by
  have eq : (fun i : Fin (d+n) => earlier f i = true) = allowed (prior f) := by
    funext i
    cases i using Slot.cases (d := d) (n := n) <;>
      simp [earlier,allowed,Slot.split_loc,Slot.split_decl,prior]
  rw [← eq]
  exact Within.scope h

private structure Ready (f : Fin d) (Γ : Context (d+n)) (p : Fin (d+n) → Prop) : Prop where
  good : Good Γ (allowed (prior f)) p
  hidden : ¬ p (Slot.decl f)
  headType : Within p (Γ (Slot.decl f))

private theorem Ready.push {a : Term (d+n)} (g : Ready f Γ p)
    {v : Prop} (h : (v ∧ Within p a) ∨ Blocked p a) :
    Ready (n := n+1) f (Context.push Γ a) (Slot.cons v p) := by
  constructor
  · rw [Uses.push]
    exact g.good.push h
  · rw [Slot.decl_succ]
    exact g.hidden
  · rw [Slot.decl_succ]
    exact g.headType.rename (s := Fin.succ) (fun _ e => e)

private theorem initial {Δ : Context d}
    (h : ∀ i : Fin d, inScope (earlier (k := 0) i.rev) (Δ i) = true) (f : Fin d) :
    Ready (n := 0) f Δ (allowed (prior f)) := by
  have sorted (i : Fin d) (hi : i.rev.val ≤ f.val) :
      Within (allowed (n := 0) (prior f)) (Δ i) := by
    have e := fromScope (n := 0) (h i)
    rw [← Term.rename_id (Δ i)]
    apply e.rename
    intro j u
    cases j using Slot.cases (d := d) (n := 0) with
    | l i => exact Fin.elim0 i
    | g c =>
      rw [allowed,Slot.split_decl] at u
      rw [id_eq,allowed,Slot.split_decl]
      exact Nat.lt_of_lt_of_le u hi
  have rev (i : Fin d) : (Slot.decl (n := 0) i).rev = i := by
    apply Fin.ext
    simp only [Slot.decl,Fin.rev]
    omega
  constructor
  · intro i e
    refine .inl ⟨e,sorted i ?_⟩
    cases i using Slot.cases (d := d) (n := 0) with
    | l i => exact Fin.elim0 i
    | g c =>
      rw [allowed,Slot.split_decl] at e
      rw [rev]
      exact Nat.le_of_lt e
  · rw [allowed,Slot.split_decl]
    exact Nat.lt_irrefl _
  · exact sorted _ (by simp only [rev,Nat.le_refl])

private theorem parameters {Δ : Context d}
    (h : ∀ i : Fin d, inScope (earlier (k := 0) i.rev) (Δ i) = true) (ps : Parameters d k)
    (e : ps.before f = true) :
    Ready (n := k) f (ps.context Δ) (allowed (prior f)) := by
  induction ps with
  | nil => exact initial h f
  | snoc ps a ih =>
    rw [Parameters.before,Bool.and_eq_true] at e
    rw [Uses.push]
    exact (ih e.1).push (.inl ⟨True.intro,fromScope e.2⟩)

-- The family head is unavailable in annotations. Its declared type and
-- every residual type after supplying parameters still have safe support.
private theorem uniformType {t a : Term (d+n)} (u : Uniform f t) (g : Ready f Γ p)
    (h : Derives d Γ t a) : Within p a := by
  induction u generalizing a with
  | head =>
    cases h
    exact g.headType
  | param i _ ih =>
    cases h with
    | app hf hx =>
      have w := ih hf
      have arg := classify hx g.good (by rw [Within,allowed,Slot.split_loc]; trivial)
      exact w.2.subst (openScope (arg.term w.1))

private theorem uniformBlocked {t : Term (d+n)} (u : Uniform f t)
    (e : ¬ p (Slot.decl f)) : Blocked p t := by
  induction u with
  | head => exact e
  | param _ _ ih => exact ih

private theorem index {t : Term (d+n)} {i : Index d b n} {a : Term (d+n)}
    (u : Uniform f t) (g : Ready f Γ p) (e : i.before f = true)
    (h : Derives d Γ (i.applyTo t Term.var) a) : i.supported p := by
  cases i with
  | none => trivial
  | atTerm x =>
    rw [Index.applyTo,Term.subst_var] at h
    cases h with
    | app hf hx => exact (classify hx g.good (fromScope e)).term (uniformType u g hf).1

private theorem fields {t : Term (d+n)} {j} (fs : Fields d b n)
    (u : Uniform f t) (g : Ready f Γ p) (e : fs.before f = true)
    (h : Derives d Γ (fs.ctor t) (.univ j)) : fs.independent p := by
  induction fs generalizing j with
  | result i => exact index u g e h
  | field q a rest ih =>
    rw [Fields.before,Bool.and_eq_true] at e
    rw [Fields.ctor] at h
    cases h with
    | pi ha ht =>
      have x := (classify ha g.good (fromScope e.1)).term True.intro
      exact ⟨x,ih u.weaken (g.push (.inl ⟨True.intro,x⟩)) e.2 ht⟩
  | child q i rest ih =>
    rw [Fields.before,Bool.and_eq_true] at e
    rw [Fields.ctor] at h
    cases h with
    | pi ha ht =>
      have w : Blocked p (i.applyTo t Term.var) := by
        cases i <;> exact uniformBlocked (p := p) (t := t) u g.hidden
      exact ⟨index u g e.1 ha,ih u.weaken (g.push (.inr w)) e.2 ht⟩

end Literal.Strengthening

open Literal.Strengthening in
/-- The support argument only reads the scopes of global types and the
literal constructor derivation. It also applies to mixed contexts. -/
theorem Fields.independent_of_literal {Δ : Context d} {D : Family d} {c : D.Ctor}
    (h : ∀ i : Fin d, Literal.inScope (earlier (k := 0) i.rev) (Δ i) = true)
    (ok : D.annotations = true) (hc : c ∈ D.ctors)
    (body : Literal.Derives d (D.params.context Δ) (D.constructorBody c) (.univ D.universeLevel)) :
    c.fields.independent (allowed (fun j => j.val < D.key.level.val)) := by
  simp only [Family.annotations,Bool.and_eq_true,List.all_eq_true] at ok
  exact fields c.fields (Uniform.params D.params id)
    (parameters h D.params ok.1.1) (ok.2 c hc) body

/-- In every admitted constructor, ordinary field types, child indices and
the result index use only earlier declarations, parameters and preceding
ordinary fields. No separate syntactic restriction on child references is
needed. The conclusion concerns the stored annotations before substitution. -/
theorem Families.independent {ds : Families d} (h : ds.admit = true)
    {D : Family d} (hd : D ∈ ds) {c : D.Ctor} (hc : c ∈ D.ctors) :
    c.fields.independent (allowed (fun j => j.val < D.key.level.val)) :=
  Fields.independent_of_literal (fun i => (sorted_entry (loaded h) i).1)
    (constraints h hd).1 hc (Literal.derives (Literal.complete (body_level h hd hc)))

end Linea.Core
