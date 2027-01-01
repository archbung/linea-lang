import Linea.Core.Mixed.MarkCandidate

/-! Separate the argument reductions from the first root step of a
saturated declaration. This works even when each copy of a parameter,
motive or method follows a different reduction path. -/
namespace Linea.Core.Mixed.Marked
open Dispatch (Args head applyArgs no_lam append)
variable {d n : Nat} {ds : Program d} {j : Fin d} {k : Nat} {q : Grade}
  {f x y : Term (d+n)}

theorem appPath {g : Term (d+n)} (q : Grade) (p : Steps ds f g) (s : Steps ds x y) :
    Steps ds (.app q f x) (.app q g y) :=
  (p.map (fun a => Term.app q a x) Step.appL).trans (s.map (Term.app q g) Step.appR)

/-- Computability of an application from its components and every
reachable root contraction. The outer head cannot be a lambda. -/
theorem application {P : Pred (d+n)} (c : Candidate ds P)
    (sf : StronglyNormalizing ds f) (sx : StronglyNormalizing ds x)
    (shape : ∀ g z, Steps ds f g → Steps ds x z → Safe ds (.app q g z))
    (noBeta : ∀ g, Steps ds f g → ∀ a b, g ≠ .lam q a b)
    (root : ∀ g z u, Steps ds f g → Steps ds x z →
      step ds (.app q g z) = some u → P u) :
    P (.app q f x) := by
  suffices h : ∀ g, Steps ds f g → ∀ z, Steps ds x z → P (.app q g z) from h _ .nil _ .nil
  intro g pg
  have sg := snCandidate.down sf pg
  induction sg with
  | intro g _ ih =>
    intro z pz
    have sz := snCandidate.down sx pz
    induction sz with
    | intro z _ jh =>
      refine c.expand (shape _ _ pg pz) fun y s => ?_
      cases s with
      | root e => exact root _ _ _ pg pz e
      | beta => exact (noBeta _ pg _ _ rfl).elim
      | appL e => exact ih _ e (.snoc pg e) _ pz
      | appR e => exact jh _ e (.snoc pz e)

/-- A declaration whose application count stays fixed along every path. -/
structure Prefix (ds : Program d) (j : Fin d) (k : Nat) (f : Term (d+n)) : Prop where
  sn : StronglyNormalizing ds f
  shape : ∀ g, Steps ds f g → ∃ xs : Args (d+n), g = applyArgs (head j) xs ∧ xs.length = k

def Short (ds : Program d) (j : Fin d) (k : Nat) :=
  ∀ D, lookup ds j = some D → k ≤ D.grades.length

theorem Prefix.head (j : Fin d) : Prefix (n := n) ds j 0 (Dispatch.head j) := by
  have stop : ∀ u : Term (d+n), Step ds (Dispatch.head j) u → False := by
    intro u s
    cases s with | root e => contradiction
  have sn : StronglyNormalizing (n := n) ds (Dispatch.head j) :=
    .intro _ fun u s => (stop u s).elim
  refine ⟨sn,?_⟩
  intro g p
  induction p with
  | nil => exact ⟨[],rfl,rfl⟩
  | snoc _ e ih =>
    obtain ⟨xs,rfl,h⟩ := ih
    rw [List.length_eq_zero_iff.mp h] at e
    exact (stop _ e).elim

theorem Prefix.noBeta (h : Prefix ds j k f) (g : Term (d+n)) (p : Steps ds f g)
    (a b) : g ≠ .lam q a b := by
  obtain ⟨_,rfl,_⟩ := h.shape _ p
  exact no_lam

theorem Prefix.noRoot (h : Prefix ds j k f) (len : Short ds j (k+1))
    {g : Term (d+n)} (p : Steps ds f g) (e : step ds (.app q g x) = some y) : False := by
  obtain ⟨xs,rfl,hx⟩ := h.shape _ p
  have eq : Term.app q (applyArgs (Dispatch.head j) xs) x =
      applyArgs (Dispatch.head j) (xs ++ [(q,x)]) := by rw [append]; rfl
  rw [eq] at e
  obtain ⟨D,u,v⟩ := step_head e
  simp only [List.length_append,List.length_cons,List.length_nil] at v
  have := len D u
  omega

theorem Prefix.split (h : Prefix ds j k f) (len : Short ds j (k+1))
    (p : Steps ds (.app q f x) y) :
    ∃ g z, y = .app q g z ∧ Steps ds f g ∧ Steps ds x z := by
  induction p with
  | nil => exact ⟨_,_,rfl,.nil,.nil⟩
  | snoc _ e ih =>
    obtain ⟨g,z,rfl,pg,pz⟩ := ih
    cases e with
    | beta => exact (h.noBeta _ pg _ _ rfl).elim
    | root e => exact (h.noRoot len pg e).elim
    | appL e => exact ⟨_,_,rfl,.snoc pg e,pz⟩
    | appR e => exact ⟨_,_,rfl,pg,.snoc pz e⟩

theorem Prefix.arg (h : Prefix ds j k f) (len : Short ds j (k+1))
    (q : Grade) (s : StronglyNormalizing ds x) : Prefix ds j (k+1) (.app q f x) := by
  constructor
  · suffices all : ∀ g, Steps ds f g → ∀ z, Steps ds x z →
        StronglyNormalizing ds (.app q g z) from all _ .nil _ .nil
    intro g pg
    have sg := snCandidate.down h.sn pg
    induction sg with
    | intro g _ ih =>
      intro z pz
      have sz := snCandidate.down s pz
      induction sz with
      | intro z _ jh =>
        refine Acc.intro _ fun y e => ?_
        cases e with
        | beta => exact (h.noBeta _ pg _ _ rfl).elim
        | root e => exact (h.noRoot len pg e).elim
        | appL e => exact ih _ e (.snoc pg e) _ pz
        | appR e => exact jh _ e (.snoc pz e)
  · intro y e
    obtain ⟨g,z,rfl,p,_⟩ := h.split len e
    obtain ⟨xs,rfl,hx⟩ := h.shape _ p
    exact ⟨xs ++ [(q,z)],by rw [append]; rfl,by simp [hx]⟩

theorem Prefix.saturated (h : Prefix ds j k f) {D : Code d}
    (e : lookup ds j = some D) (len : k = D.grades.length)
    (g z : Term (d+n)) (p : Steps ds f g) : Safe ds (.app q g z) := by
  obtain ⟨xs,rfl,hx⟩ := h.shape _ p
  have eq : Term.app q (applyArgs (Dispatch.head j) xs) z =
      applyArgs (Dispatch.head j) (xs ++ [(q,z)]) := by rw [append]; rfl
  rw [eq]
  exact .full e (by simp [hx,len])

end Linea.Core.Mixed.Marked
