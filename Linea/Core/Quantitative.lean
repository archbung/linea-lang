import Linea.Core.Simulation

namespace Linea.Core
open Budget Usage
variable {d n m : Nat} {ds : Families d} {S : Signature d}
  {l : Locals d n} {r : Locals d m} {a b x y : Term (d+n)} {u : Budget n}

/-- The two derivations use the same substitution. The target context must
be valid, and the usage obligation is limited to live local rows. -/
theorem Checks.subst (h : Checks ds.signature (Conv ds) l x a u)
    (v : r.Valid ds.signature (Conv ds)) {s : Subst (d+n) (d+m)}
    (p : Fixed s) (k : Images ds (l.context ds.signature) (r.context ds.signature) s)
    {M : Matrix n m} (pay : Rows ds.signature s M u) :
    Checks ds.signature (Conv ds) r (x.subst s) (a.subst s) (M.act u) :=
  ⟨v, h.2.1.subst p k, h.2.2.subst p pay⟩

theorem Checks.rename (h : Checks ds.signature (Conv ds) l x a u)
    (v : r.Valid ds.signature (Conv ds)) {ρ : Ren (d+n) (d+m)}
    (p : Ren.Fixed ρ) (k : Literal.Respects (l.context ds.signature) (r.context ds.signature) ρ)
    {M : Matrix n m} (rows : VariableRows (fun i => Term.var (ρ i)) M u) :
    Checks ds.signature (Conv ds) r (x.rename ρ) (a.rename ρ) (M.act u) := by
  refine ⟨v, h.2.1.rename p k, ?_⟩
  rw [Term.rename_eq_subst]
  exact h.2.2.variables p.images rows

namespace Usage

theorem Demand.beta {q} {t : Term (d+(n+1))}
    (h : Demand S (.app q (.lam q a t) x) u) : Demand S (t.instantiate x) u := by
  unfold Demand at h
  rw [scan, scan] at h
  obtain ⟨c,e,hf,hx,le⟩ := Paid.split h
  obtain ⟨g,hg,lg⟩ := Paid.unpay hx
  have body : Demand S t (extend q c) := Paid.unbind hf
  apply Paid.widen _ ((fits_self.add lg).trans le)
  apply body.subst (M := Matrix.openWith g) (Subst.preserves_instantiate x)
  intro i nz
  cases i using Fin.cases with
  | zero =>
    have eq : q ≠ .zero := nz
    rw [single_zero]
    change Demand S x (add empty (scale .one g))
    rw [empty_add, scale_one]
    simpa only [ite_eq_right eq, Demand, Paid] using hg eq
  | succ j =>
    rw [single_succ]
    change Demand S (.var (Slot.loc j)) (add (single j) empty)
    rw [add_empty]
    unfold Demand
    rw [scan, Slot.split_loc]
    exact Paid.localVar _

/-- Root preservation alone does not justify reduction in function
position. A successful root must have finished collecting its methods. -/
theorem compatible (root : ∀ {n} {x y : Term (d+n)}, Dispatch.step ds x = some y →
    scan S x = .run (scan S x).out ∧ ∀ {a}, Demand S x a → Demand S y a)
    (e : Step ds x y) (a : Budget n) : Sim Matrix.identity a (scan S x) (scan S y) := by
  induction e with
  | root h =>
    obtain ⟨r,k⟩ := root h
    rw [r]
    exact fun _ pay => k pay
  | @beta q k A t z =>
    rw [scan, scan]
    intro b _ pay
    apply Demand.beta (a := A)
    unfold Demand
    rw [scan, scan]
    exact pay
  | piL | piR | lamL => rw [scan,scan]; exact fun _ h => h
  | lamR _ ih =>
    rw [scan,scan]
    intro b _ pay
    exact Paid.bind ((ih (extend _ b)).out (.refl _) (Paid.unbind pay))
  | appL _ ih => rw [scan,scan]; exact (ih a).advance (Sim.same _).out
  | appR _ ih => rw [scan,scan]; exact (Sim.same _).advance (ih a).out

end Usage
end Linea.Core
