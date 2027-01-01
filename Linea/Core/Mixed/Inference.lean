import Linea.Core.Mixed.Normalize
import Linea.Core.Mixed.Preservation

/-! Infer a normal type or rule out every type. Only terms already
proved to inhabit a universe reach the normalization method. -/
namespace Linea.Core.Mixed.Checker
variable {d n : Nat} {ds : Library d} {Γ : Context (d+n)} {l : Locals d n}
  {t a b f x : Term (d+n)} {q : Grade}

abbrev Valid (ds : Library d) (l : Locals d n) := l.Valid (signature ds) (Conv (program ds))
abbrev Typing (ds : Library d) (l : Locals d n) (t a : Term (d+n)) :=
  Typed ds (l.context (signature ds)) t a

/-- A method may run out of fuel. It can only return a reachable normal form. -/
abbrev Method (ds : Library d) (M : Type → Type) :=
  ∀ {n} {l : Locals d n} (t : Term (d+n)), Valid ds l →
    (∃ i, Typing ds l t (.univ i)) → M (Result ds t)

inductive Answer (ds : Library d) (l : Locals d n) (t : Term (d+n)) where
  | ok (a : Term (d+n)) (ty : Typing ds l t a) (nf : Marked.Normal (program ds) a)
  | no (refute : ∀ {a}, Typing ds l t a → False)

inductive SortResult (ds : Library d) (l : Locals d n) (t : Term (d+n)) where
  | ok (i : Nat) (ty : Typing ds l t (.univ i))
  | no (refute : ∀ {i}, Typing ds l t (.univ i) → False)

private theorem normalUniv (ds : Library d) (i : Nat) :
    Marked.Normal (program ds) (n := n) (.univ i) := by
  intro y h
  cases h with | root e => contradiction

def sorted (ok : load ds = true) (v : Valid ds l) (r : Answer ds l t) : SortResult ds l t :=
  match r with
  | .no e => .no fun h => e h
  | .ok a h nf =>
    have only : ∀ {i}, Typing ds l t (.univ i) → a = .univ i :=
      fun k => unique ok nf (normalUniv ds _) (Typed.unique (Ready.ofValid v ok) h k)
    match a with
    | .univ i => .ok i h
    | .var _ | .pi .. | .lam .. | .app .. => .no (by
      intro i k
      have := only k
      contradiction)

/-- If the application has any type, joining the inferred function type
with a product forces the same grade. Its normal domain must then equal
the inferred normal argument type. -/
private theorem required (w : Ready ds Γ)
    (hf : Typed ds Γ f a) (nf : Marked.Normal (program ds) a)
    (hx : Typed ds Γ x b) (nx : Marked.Normal (program ds) b)
    {T} (h : Typed ds Γ (.app q f x) T) : ∃ B, a = .pi q b B := by
  obtain ⟨_,_,j,k,_⟩ := h.app_inv
  obtain ⟨_,p,r⟩ := (Typed.unique w hf j).join (disjoint w.load)
  obtain ⟨u,v,eq,dom,_⟩ := pathPi r
  have shape := (nf.stop p).trans eq
  subst a
  have nu : Marked.Normal (program ds) u := fun _ s => nf (.piL s)
  exact ⟨v,by rw [unique w.load nx nu ((Typed.unique w hx k).trans dom)]⟩

variable {M : Type → Type} [Monad M]

private def conclude (m : Method ds M) (ok : load ds = true) (v : Valid ds l)
    (h : Typing ds l t a) : M (Answer ds l t) := do
  have w := Ready.ofValid v ok
  have s := h.regular w.valid
  let u ← m a v s
  return .ok u.val (by
    obtain ⟨_,ha⟩ := s
    exact .conv h (preserve ok v ha u.property.1) u.property.1.conv) u.property.2

private def applyFn (m : Method ds M) (ok : load ds = true) (v : Valid ds l)
    (q : Grade) (a b : Term (d+n)) (hf : Typing ds l f a) (nf : Marked.Normal (program ds) a)
    (hx : Typing ds l x b) (nx : Marked.Normal (program ds) b) : M (Answer ds l (.app q f x)) :=
  have shape : ∀ {A}, Typing ds l (.app q f x) A → ∃ B, a = .pi q b B :=
    fun h => required (Ready.ofValid v ok) hf nf hx nx h
  match a with
  | .pi r u B => do
    if k : r = q ∧ u = b then
      conclude m ok v (by
        rw [k.1,k.2] at hf
        exact (Ready.ofValid v ok).apply hf hx (.refl _))
    else return .no (by
      intro A h
      obtain ⟨_,e⟩ := shape h
      cases e
      exact k ⟨rfl,rfl⟩)
  | .var _ | .univ _ | .lam .. | .app .. => pure (.no (by
    intro A h
    obtain ⟨_,e⟩ := shape h
    contradiction))

/-- Infer on syntax, invoking the selected method on sorted types only. -/
def infer (m : Method ds M) (ok : load ds = true) {n} {l : Locals d n}
    (v : Valid ds l) (t : Term (d+n)) : M (Answer ds l t) :=
  match t with
  | .var _ => conclude m ok v .var
  | .univ _ => pure (.ok _ .univ (normalUniv ds _))
  | .pi _ a b => do
    match sorted ok v (← infer m ok v a) with
    | .no e => return .no (by
      intro _ h
      obtain ⟨_,_,ha,_⟩ := h.pi_inv
      exact e ha)
    | .ok _ ha =>
      have w : Valid ds (l.push a) := ⟨v,_,ha⟩
      match sorted ok w (← infer m ok w b) with
      | .ok _ hb => return .ok _ (.pi ha hb) (normalUniv ds _)
      | .no e => return .no (by
        intro _ h
        obtain ⟨_,_,_,hb⟩ := h.pi_inv
        exact e hb)
  | .lam _ a b => do
    match sorted ok v (← infer m ok v a) with
    | .no e => return .no (by
      intro _ h
      obtain ⟨_,_,ha,_⟩ := h.lam_inv
      exact e ha)
    | .ok _ ha =>
      have w : Valid ds (l.push a) := ⟨v,_,ha⟩
      match ← infer m ok w b with
      | .ok _ hb _ => conclude m ok v (by
        obtain ⟨_,cod⟩ := hb.regular (Ready.ofValid w ok).valid
        exact .lam ha cod hb)
      | .no e => return .no (by
        intro _ h
        obtain ⟨_,_,_,hb,_⟩ := h.lam_inv
        exact e hb)
  | .app q f x => do
    match ← infer m ok v f, ← infer m ok v x with
    | .no e, _ => return .no (by
      intro _ h
      obtain ⟨_,_,hf,_⟩ := h.app_inv
      exact e hf)
    | _, .no e => return .no (by
      intro _ h
      obtain ⟨_,_,_,hx,_⟩ := h.app_inv
      exact e hx)
    | .ok a hf nf, .ok b hx nx => applyFn m ok v q a b hf nf hx nx
termination_by sizeOf t

end Linea.Core.Mixed.Checker
