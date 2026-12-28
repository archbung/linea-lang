import Linea.Core.Normalize
import Linea.Core.Canonical
import Linea.Core.Preservation

/-! Infer a normal type or rule out every type. Only terms already
proved to inhabit a universe reach the normalization method. -/
namespace Linea.Core.Checker
variable {d n : Nat} {ds : Library d} {Γ : Context (d+n)} {l : Locals d n}
  {t a b f x : Term (d+n)} {q : Grade}

private theorem universe_inv {i} (h : Typed ds Γ (.univ i) a) :
    Conv ds (.univ (i+1)) a := by
  generalize e : Term.univ i = t at h
  induction h with
  | univ => cases e; exact .refl _
  | conv _ _ r ih _ => exact (ih e).trans r
  | _ => cases e

private theorem product_inv {B : Term (d+(n+1))} (h : Typed ds Γ (.pi q a B) b) :
    ∃ i j, Typed ds Γ a (.univ i) ∧
      Typed ds (n := n+1) (Context.push Γ a) B (.univ j) ∧ Conv ds (.univ (max i j)) b := by
  generalize e : Term.pi q a B = t at h
  induction h with
  | pi ha hb _ _ => cases e; exact ⟨_,_,ha,hb,.refl _⟩
  | conv _ _ r ih _ =>
    obtain ⟨_,_,ha,hb,k⟩ := ih e
    exact ⟨_,_,ha,hb,k.trans r⟩
  | _ => cases e

/-- Predicative, noncumulative universes make the two sorts of a Π rigid. -/
theorem unique_type (ok : ds.load = true) (h : Typed ds Γ t a) (k : Typed ds Γ t b) :
    Conv ds a b := by
  induction h with
  | var => exact k.var_inv
  | univ => exact universe_inv k
  | conv _ _ e ih _ => exact e.symm.trans (ih k)
  | pi _ _ i j =>
    obtain ⟨_,_,u,v,e⟩ := product_inv k
    cases (i u).univ_inj ok
    cases (j v).univ_inj ok
    exact e
  | lam _ _ _ _ _ i =>
    obtain ⟨_,_,_,body,e⟩ := k.lam_inv
    exact (Conv.pi _ (.refl _) (i body)).trans e
  | app _ _ _ _ _ _ i _ =>
    obtain ⟨_,_,fn,_,e⟩ := k.app_inv
    exact (((i fn).pi_inj ok).2.2.instantiate (.refl _)).trans e

abbrev Valid (ds : Library d) (l : Locals d n) := l.Valid ds.signature (Conv ds)
abbrev Typing (ds : Library d) (l : Locals d n) (t a : Term (d+n)) :=
  Typed ds (l.context ds.signature) t a

/-- A method may run out of fuel. It can only return a reachable normal form. -/
abbrev Method (ds : Library d) (M : Type → Type) :=
  ∀ {n} {l : Locals d n} (t : Term (d+n)), Valid ds l →
    (∃ i, Typing ds l t (.univ i)) → M (Result ds t)

inductive Answer (ds : Library d) (l : Locals d n) (t : Term (d+n)) where
  | ok (a : Term (d+n)) (ty : Typing ds l t a) (nf : Normal ds a)
  | no (refute : ∀ {a}, Typing ds l t a → False)

inductive SortResult (ds : Library d) (l : Locals d n) (t : Term (d+n)) where
  | ok (i : Nat) (ty : Typing ds l t (.univ i))
  | no (refute : ∀ {i}, Typing ds l t (.univ i) → False)

private theorem normalUniv (ds : Library d) (i : Nat) : Normal ds (n := n) (.univ i) := by
  intro y h
  cases h with | root e => contradiction

def sorted (ok : ds.load = true) (r : Answer ds l t) : SortResult ds l t :=
  match r with
  | .no e => .no fun h => e h
  | .ok a h nf =>
    have only : ∀ {i}, Typing ds l t (.univ i) → a = .univ i :=
      fun k => unique ok nf (normalUniv ds _) (unique_type ok h k)
    match a with
    | .univ i => .ok i h
    | .var _ | .pi .. | .lam .. | .app .. => .no (by
      intro i k
      have := only k
      contradiction)

private theorem required (ok : ds.load = true)
    (hf : Typed ds Γ f a) (nf : Normal ds a) (hx : Typed ds Γ x b) (nx : Normal ds b)
    {T} (h : Typed ds Γ (.app q f x) T) : ∃ B, a = .pi q b B := by
  obtain ⟨_,_,j,k,_⟩ := h.app_inv
  obtain ⟨_,p,r⟩ := (unique_type ok hf j).join ok
  obtain ⟨u,v,eq,dom,_⟩ := pathPi r
  have shape := (nf.stop p).trans eq
  subst a
  have nu : Normal ds u := fun _ s => nf (.piL s)
  exact ⟨v,by rw [unique ok nx nu ((unique_type ok hx k).trans dom)]⟩

variable {M : Type → Type} [Monad M]

private def conclude (m : Method ds M) (ok : ds.load = true) (v : Valid ds l)
    (h : Typing ds l t a) : M (Answer ds l t) := do
  have w := Locals.Valid.ready v ok
  have s := h.regular w.valid
  let u ← m a v s
  return .ok u.val (by
    obtain ⟨_,ha⟩ := s
    exact .conv h (ha.steps w u.property.1) u.property.1.conv) u.property.2

private def applyFn (m : Method ds M) (ok : ds.load = true) (v : Valid ds l)
    (q : Grade) (a b : Term (d+n)) (hf : Typing ds l f a) (nf : Normal ds a)
    (hx : Typing ds l x b) (nx : Normal ds b) : M (Answer ds l (.app q f x)) :=
  have shape : ∀ {A}, Typing ds l (.app q f x) A → ∃ B, a = .pi q b B :=
    fun h => required ok hf nf hx nx h
  match a with
  | .pi r u B => do
    if k : r = q ∧ u = b then
      conclude m ok v (by
        rw [k.1,k.2] at hf
        exact (Locals.Valid.ready v ok).apply hf hx (.refl _))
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
def infer (m : Method ds M) (ok : ds.load = true) {n} {l : Locals d n}
    (v : Valid ds l) (t : Term (d+n)) : M (Answer ds l t) :=
  match t with
  | .var _ => conclude m ok v .var
  | .univ _ => pure (.ok _ .univ (normalUniv ds _))
  | .pi _ a b => do
    match sorted ok (← infer m ok v a) with
    | .no e => return .no (by
      intro _ h
      obtain ⟨_,_,ha,_⟩ := h.pi_inv
      exact e ha)
    | .ok _ ha =>
      match sorted ok (← infer m ok (l := l.push a) ⟨v,_,ha⟩ b) with
      | .ok _ hb => return .ok _ (.pi ha hb) (normalUniv ds _)
      | .no e => return .no (by
        intro _ h
        obtain ⟨_,_,_,hb⟩ := h.pi_inv
        exact e hb)
  | .lam _ a b => do
    match sorted ok (← infer m ok v a) with
    | .no e => return .no (by
      intro _ h
      obtain ⟨_,_,ha,_⟩ := h.lam_inv
      exact e ha)
    | .ok _ ha =>
      have w : Valid ds (l.push a) := ⟨v,_,ha⟩
      match ← infer m ok w b with
      | .ok _ hb _ => conclude m ok v (by
        obtain ⟨_,cod⟩ := hb.regular (Locals.Valid.formed w ok)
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

end Linea.Core.Checker
