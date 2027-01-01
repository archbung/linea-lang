import Linea.Core.Mixed.Normalization

/-! Bounded search and total normalization share the compatible step selector
`Marked.reductionCase`. On loaded tables, `unique` identifies any two
convertible normal forms, including in open contexts. -/
namespace Linea.Core.Mixed.Checker
variable {d n : Nat} {ds : Library d} {a b : Term (d+n)}

abbrev Result (ds : Library d) (t : Term (d+n)) :=
  {u // Steps (program ds) t u ∧ Marked.Normal (program ds) u}

private def prepend (s : Step (program ds) a b) (r : Result ds b) : Result ds a :=
  ⟨r.val,Path.trans (.snoc .nil s) r.property.1,r.property.2⟩

/-- Fuel counts probes per normalization, including the final normality test. -/
def search (ds : Library d) (t : Term (d+n)) : Nat → Option (Result ds t)
  | 0 => none
  | k+1 =>
    match Marked.reductionCase (program ds) t with
    | .done h => some ⟨t,.nil,h⟩
    | .next u s => (search ds u k).map (prepend s)

local instance :
    WellFoundedRelation {t : Term (d+n) // Marked.StronglyNormalizing (program ds) t} where
  rel a b := Step (program ds) b.val a.val
  wf := by
    constructor
    rintro ⟨t,h⟩
    induction h with
    | intro _ _ ih =>
      constructor
      rintro ⟨u,_⟩ e
      exact ih u e

/-- Accessibility supplies recursion for the unbounded driver. -/
def normalize (ds : Library d) (t : Term (d+n)) (h : Marked.StronglyNormalizing (program ds) t) :
    Result ds t :=
  match Marked.reductionCase (program ds) t with
  | .done r => ⟨t,.nil,r⟩
  | .next u s => prepend s (normalize ds u (Acc.inv h s))
termination_by (⟨t,h⟩ : {u : Term (d+n) // Marked.StronglyNormalizing (program ds) u})
decreasing_by exact s

theorem unique (ok : load ds = true)
    (ha : Marked.Normal (program ds) a) (hb : Marked.Normal (program ds) b)
    (e : Conv (program ds) a b) : a = b := by
  obtain ⟨_,l,r⟩ := e.join (disjoint ok)
  exact (ha.stop l).trans (hb.stop r).symm

def compare (ok : load ds = true) (u : Result ds a) (v : Result ds b) :
    Decidable (Conv (program ds) a b) :=
  let l := u.property.1.conv
  let r := v.property.1.conv
  if e : u.val = v.val then .isTrue (by rw [e] at l; exact l.trans r.symm)
  else .isFalse fun h => e (unique ok u.property.2 v.property.2 (l.symm.trans (h.trans r)))

end Linea.Core.Mixed.Checker
