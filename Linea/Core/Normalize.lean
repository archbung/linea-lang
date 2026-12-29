import Linea.Core.Shape
import Linea.Core.Restriction

/-! One compatible step selector drives both bounded and total normalization. -/
namespace Linea.Core.Checker
variable {d n : Nat} {ds : Library d} {t a b : Term (d+n)}

inductive Pick (ds : Library d) (t : Term (d+n)) where
  | done (normal : Normal ds t)
  | next (u : Term (d+n)) (step : Step ds t u)

private def application (ds : Library d) (q : Grade) (f x : Term (d+n))
    (skip : Dispatch.step ds (.app q f x) = none)
    (hf : Normal ds f) (hx : Normal ds x) : Pick ds (.app q f x) := by
  cases f with
  | lam p a b =>
    by_cases e : q = p
    · subst p
      exact .next _ .beta
    · apply Pick.done
      intro y h
      cases h with
      | root k => rw [skip] at k; contradiction
      | appL k => exact hf k
      | appR k => exact hx k
      | beta => exact e rfl
  | _ =>
    apply Pick.done
    intro y h
    cases h with
    | root k => rw [skip] at k; contradiction
    | appL k => exact hf k
    | appR k => exact hx k

/-- Prefer generated computation. Otherwise visit both children before β,
including annotations, erased arguments and bodies under binders. -/
def pick (ds : Library d) {n} (t : Term (d+n)) : Pick ds t :=
  match t with
  | .var _ | .univ _ => .done (by intro y h; cases h with | root k => contradiction)
  | .pi _ a b =>
    match pick ds a, pick ds (n := n+1) b with
    | .next _ s, _ => .next _ (.piL s)
    | _, .next _ s => .next _ (.piR s)
    | .done ha, .done hb => .done (by
      intro y h
      cases h with
      | root k => contradiction
      | piL s => exact ha s
      | piR s => exact hb s)
  | .lam _ a b =>
    match pick ds a, pick ds (n := n+1) b with
    | .next _ s, _ => .next _ (.lamL s)
    | _, .next _ s => .next _ (.lamR s)
    | .done ha, .done hb => .done (by
      intro y h
      cases h with
      | root k => contradiction
      | lamL s => exact ha s
      | lamR s => exact hb s)
  | .app q f x =>
    match e : Dispatch.step ds (.app q f x) with
    | some _ => .next _ (.root e)
    | none =>
      match pick ds f, pick ds x with
      | .next _ s, _ => .next _ (.appL s)
      | _, .next _ s => .next _ (.appR s)
      | .done hf, .done hx => application ds q f x e hf hx
termination_by sizeOf t

abbrev Result (ds : Library d) (t : Term (d+n)) :=
  {u // Steps ds t u ∧ Normal ds u}

private def prepend (s : Step ds a b) (r : Result ds b) : Result ds a :=
  ⟨r.val,Path.trans (.snoc .nil s) r.property.1,r.property.2⟩

/-- Fuel counts probes per normalization, including the final normality test. -/
def search (ds : Library d) (t : Term (d+n)) : Nat → Option (Result ds t)
  | 0 => none
  | k+1 =>
    match pick ds t with
    | .done h => some ⟨t,.nil,h⟩
    | .next u s => (search ds u k).map (prepend s)

local instance : WellFoundedRelation {t : Term (d+n) // StronglyNormalizing ds t} where
  rel a b := Step ds b.val a.val
  wf := by
    constructor
    rintro ⟨t,h⟩
    induction h with
    | intro _ _ ih =>
      constructor
      rintro ⟨u,_⟩ e
      exact ih u e

/-- Accessibility supplies recursion for the unbounded driver. -/
def normalize (ds : Library d) (t : Term (d+n)) (h : StronglyNormalizing ds t) :
    Result ds t :=
  match pick ds t with
  | .done r => ⟨t,.nil,r⟩
  | .next u s => prepend s (normalize ds u (Acc.inv h s))
termination_by (⟨t,h⟩ : {u : Term (d+n) // StronglyNormalizing ds u})
decreasing_by exact s

theorem unique (ok : ds.load = true) (ha : Normal ds a) (hb : Normal ds b)
    (e : Conv ds a b) : a = b := by
  obtain ⟨_,l,r⟩ := e.join ok
  exact (ha.stop l).trans (hb.stop r).symm

def compare (ok : ds.load = true) (u : Result ds a) (v : Result ds b) :
    Decidable (Conv ds a b) :=
  let l := u.property.1.conv
  let r := v.property.1.conv
  if e : u.val = v.val then .isTrue (by rw [e] at l; exact l.trans r.symm)
  else .isFalse fun h => e (unique ok u.property.2 v.property.2 (l.symm.trans (h.trans r)))

end Linea.Core.Checker
