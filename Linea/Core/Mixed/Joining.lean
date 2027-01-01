import Linea.Core.Mixed.Reduction

/-! Raw joining and injectivity for mixed programs. `Conv.join` requires
only disjoint active and producer heads. Parallel reduction follows
Takahashi's diamond argument. Both data and observation contractions
instantiate one scoped arm body with the two graded spines. -/
namespace Linea.Core.Mixed
open Dispatch (Args applyArgs head no_lam head_inj view spine arg parameters)
variable {d n m : Nat}

inductive Par (ds : Program d) : {n : Nat} → Term (d+n) → Term (d+n) → Prop where
  | var : Par ds (.var i) (.var i)
  | univ : Par ds (.univ j) (.univ j)
  | pi {n : Nat} {A A' : Term (d+n)} {B B' : Term (d+(n+1))} {q} :
      Par ds A A' → Par ds B B' → Par ds (.pi q A B) (.pi q A' B')
  | lam {n : Nat} {A A' : Term (d+n)} {B B' : Term (d+(n+1))} {q} :
      Par ds A A' → Par ds B B' → Par ds (.lam q A B) (.lam q A' B')
  | app {n : Nat} {f g x y : Term (d+n)} {q} :
      Par ds f g → Par ds x y → Par ds (.app q f x) (.app q g y)
  | beta {n : Nat} {b e : Term (d+(n+1))} {x y : Term (d+n)} {q a} :
      Par ds b e → Par ds x y → Par ds (.app q (.lam q a b) x) (e.instantiate y)
  | iota : step ds (.app q f x) = some t → Par ds f g → Par ds x y →
      step ds (.app q g y) = some u → Par ds (.app q f x) u

variable {ds : Program d} {a c x y : Term (d+n)} {b e : Term (d+(n+1))}

theorem Par.refl {n : Nat} (t : Term (d+n)) : Par ds t t := by
  cases t with
  | var => exact .var
  | univ => exact .univ
  | pi _ a b => exact .pi (refl a) (refl (n := n+1) b)
  | lam _ a b => exact .lam (refl a) (refl (n := n+1) b)
  | app _ f x => exact .app (refl f) (refl x)
termination_by sizeOf t

private theorem renamed {r : Ren (d+n) (d+m)} (p : Ren.Fixed r) (h : step ds x = some y) :
    step ds (x.rename r) = some (y.rename r) := by
  rw [Term.rename_eq_subst, Term.rename_eq_subst]
  exact step_subst p.images h

theorem Par.rename (h : Par ds a c) {r : Ren (d+n) (d+m)} (p : Ren.Fixed r) :
    Par ds (a.rename r) (c.rename r) := by
  induction h generalizing m with
  | var => exact .var
  | univ => exact .univ
  | pi _ _ ha hb => exact .pi (ha p) (hb p.lift)
  | lam _ _ ha hb => exact .lam (ha p) (hb p.lift)
  | app _ _ ha hb => exact .app (ha p) (hb p)
  | beta _ _ hb hx => rw [Term.rename_instantiate]; exact .beta (hb p.lift) (hx p)
  | iota z _ _ t hf hx => exact .iota (renamed p z) (hf p) (hx p) (renamed p t)

private theorem lifted {s t : Subst (d+n) (d+m)} (h : ∀ j, Par ds (s j) (t j))
    (j : Fin (d+(n+1))) : Par ds (n := m+1) (Subst.lift s j) (Subst.lift t j) := by
  cases j using Fin.cases with
  | zero => exact .var
  | succ j => exact (h j).rename Ren.fixed_succ

theorem Par.subst (h : Par ds a c) {s t : Subst (d+n) (d+m)}
    (p : Fixed s) (q : Fixed t) (r : ∀ j, Par ds (s j) (t j)) :
    Par ds (a.subst s) (c.subst t) := by
  induction h generalizing m with
  | var => exact r _
  | univ => exact .univ
  | pi _ _ ha hb => exact .pi (ha p q r) (hb p.lift q.lift (lifted r))
  | lam _ _ ha hb => exact .lam (ha p q r) (hb p.lift q.lift (lifted r))
  | app _ _ ha hb => exact .app (ha p q r) (hb p q r)
  | beta _ _ hb hx =>
    rw [Term.subst_instantiate]
    exact .beta (hb p.lift q.lift (lifted r)) (hx p q r)
  | iota l _ _ z hf hx =>
    exact .iota (step_subst p l) (hf p q r) (hx p q r) (step_subst q z)

theorem Par.inst (h : Par ds b e) (g : Par ds x y) :
    Par ds (b.instantiate x) (e.instantiate y) := by
  apply h.subst (Subst.preserves_instantiate x) (Subst.preserves_instantiate y)
  intro j
  cases j using Fin.cases with
  | zero => exact g
  | succ => exact .var

variable {j : Fin d} {xs ys zs : Args (d+n)}

theorem Par.spine_inv (H : ∀ (zs : Args (d+n)), zs.length ≤ xs.length →
    ∀ v, step ds (applyArgs (head j) zs) ≠ some v)
    (r : Par ds (applyArgs (head j) xs) y) :
    ∃ ys, y = applyArgs (head j) ys ∧ ArgsRel (Par ds) xs ys := by
  rw [← List.reverse_reverse xs] at H r ⊢
  generalize xs.reverse = rs at H r ⊢
  induction rs generalizing y with
  | nil =>
    change Par ds (.var _) y at r
    cases r
    exact ⟨[],rfl,.nil⟩
  | cons p rs ih =>
    obtain ⟨q,x⟩ := p
    rw [List.reverse_cons] at H r ⊢
    rw [Dispatch.append] at r
    change Par ds (.app q (applyArgs (head j) rs.reverse) x) y at r
    generalize he : applyArgs (head j) rs.reverse = f at r
    cases r with
    | app h g =>
      subst f
      obtain ⟨ys,rfl,w⟩ := ih (fun zs l => H zs (by simp at l ⊢; omega)) h
      exact ⟨ys ++ [(q,_)],by rw [Dispatch.append]; rfl, w.snoc q g⟩
    | beta => exact (no_lam he).elim
    | iota r _ _ _ =>
      subst f
      apply False.elim
      apply H _ (Nat.le_refl _) _
      rw [Dispatch.append]
      exact r

private theorem grades (h : ArgsRel (Par ds) xs ys) : xs.map Prod.fst = ys.map Prod.fst := by
  induction h <;> simp_all

private theorem argAt (h : ArgsRel (Par ds) xs ys) (k : Nat) :
    Par ds (arg xs k) (arg ys k) := by
  induction h generalizing k with
  | nil => exact .univ
  | cons p _ ih => cases k; exact p; exact ih _

/-- Repeated and discarded inputs need no special cases. Every local
in the body is replaced by parallel images from the combined spines. -/
theorem Arm.run_par (arm : Arm d) {us vs : Args (d+n)}
    (h : ArgsRel (Par ds) xs ys) (g : ArgsRel (Par ds) us vs) :
    Par ds (arm.run xs us) (arm.run ys vs) := by
  have both : ArgsRel (Par ds) (xs ++ us) (ys ++ vs) := by
    induction h with
    | nil => exact g
    | cons p _ ih => exact .cons p ih
  unfold run parameters
  apply (Par.refl arm.body).subst (Subst.preserves_ofLocals _ _) (Subst.preserves_ofLocals _ _)
  intro i
  cases i using Slot.cases (d := d) (n := arm.arity) with
  | l i => simp only [Subst.ofLocals_loc]; exact argAt both _
  | g i => simp only [Subst.ofLocals, Slot.split_decl]; exact .var

variable {f g : Term (d+n)} {q u : Grade} {k : Fin d}

private theorem apart (r : step ds (.app q (.lam q a b) x) = some y) : False := by
  rw [step] at r
  simp [view,spine] at r

private theorem rigid (hj : lookup ds j = none) (xs : Args (d+n)) (v) :
    step ds (applyArgs (head j) xs) ≠ some v := by
  intro r
  obtain ⟨_,k,_⟩ := step_head r
  rw [hj] at k
  contradiction

private theorem producer_rigid (H : separated ds = true) {r : Code d} {arm : Arm d}
    (h : Match ds r arm xs ys) : lookup ds arm.key = none := by
  have hr : r ∈ ds := List.mem_of_find?_eq_some h.elim
  have hc : arm ∈ r.arms := List.mem_of_find?_eq_some h.ctor
  have e := List.all_eq_true.mp (List.all_eq_true.mp H r hr) arm hc
  simpa using e

/-- Removing the final argument leaves the operator too short to fire.
Separation keeps the producer head rigid. Thus both graded spines
survive a parallel step, and the same arm still applies. -/
private theorem residual (H : separated ds = true) {t}
    (r : step ds (.app q f x) = some t) (pf : Par ds f g) (px : Par ds x y) :
    ∃ v, step ds (.app q g y) = some v ∧ Par ds t v := by
  obtain ⟨D,c,xs,ys,h,eq,rfl⟩ := parts r
  unfold call at eq
  cases eq
  have short (zs : Args (d+n)) (l : zs.length ≤ xs.length) (v) :
      step ds (applyArgs (head D.key) zs) ≠ some v := by
    intro k
    obtain ⟨_,z,e⟩ := step_head k
    cases Option.some.inj (h.elim.symm.trans z)
    rw [← h.methods, List.length_map] at e
    omega
  have sep := producer_rigid H h
  obtain ⟨us,rfl,l⟩ := pf.spine_inv short
  obtain ⟨vs,rfl,k⟩ := px.spine_inv (fun zs _ => rigid sep zs)
  have match' : Match ds D c us vs :=
    ⟨h.elim,h.ctor,(grades l).symm.trans h.methods,(grades k).symm.trans h.fields⟩
  exact ⟨_,match'.step,c.run_par l k⟩

/-- Join function and argument independently. If one side contracts,
the residual condition contracts the same root after that join. If both
contract, determinism identifies the two resulting targets. -/
theorem Par.diamond (H : separated ds = true) (h : Par ds a c) (e : Par ds a x) : ∃ y, Par ds c y ∧ Par ds x y := by
  induction h with
  | var => cases e; exact ⟨_, .var, .var⟩
  | univ => cases e; exact ⟨_, .univ, .univ⟩
  | pi _ _ ha hb =>
    cases e with
    | pi ga gb =>
      obtain ⟨_, la, ra⟩ := ha ga
      obtain ⟨_, lb, rb⟩ := hb gb
      exact ⟨_, .pi la lb, .pi ra rb⟩
  | lam _ _ ha hb =>
    cases e with
    | lam ga gb =>
      obtain ⟨_, la, ra⟩ := ha ga
      obtain ⟨_, lb, rb⟩ := hb gb
      exact ⟨_, .lam la lb, .lam ra rb⟩
  | app fa fx ha hx =>
    cases e with
    | app ga gx =>
      obtain ⟨_, la, ra⟩ := ha ga
      obtain ⟨_, lx, rx⟩ := hx gx
      exact ⟨_, .app la lx, .app ra rx⟩
    | beta gb gx =>
      cases fa
      obtain ⟨_, la, ra⟩ := ha (.lam (.refl _) gb)
      obtain ⟨_, lx, rx⟩ := hx gx
      cases la
      cases ra
      rename_i _ lb _ rb
      exact ⟨_, .beta lb lx, rb.inst rx⟩
    | iota r gf gx t =>
      obtain ⟨_, lf, rf⟩ := ha gf
      obtain ⟨_, lx, rx⟩ := hx gx
      obtain ⟨_, k, _⟩ := residual H r fa fx
      obtain ⟨_, l, e⟩ := residual H t rf rx
      exact ⟨_, .iota k lf lx l, e⟩
  | beta _ _ hb hx =>
    cases e with
    | app ga gx =>
      cases ga with
      | lam _ gb =>
        obtain ⟨_, lb, rb⟩ := hb gb
        obtain ⟨_, lx, rx⟩ := hx gx
        exact ⟨_, lb.inst lx, .beta rb rx⟩
    | beta gb gx =>
      obtain ⟨_, lb, rb⟩ := hb gb
      obtain ⟨_, lx, rx⟩ := hx gx
      exact ⟨_, lb.inst lx, rb.inst rx⟩
    | iota r _ _ _ => exact (apart r).elim
  | iota r _ _ t hf hx =>
    cases e with
    | beta => exact (apart r).elim
    | app gf gx =>
      obtain ⟨_, lf, rf⟩ := hf gf
      obtain ⟨_, lx, rx⟩ := hx gx
      obtain ⟨_, k, _⟩ := residual H r gf gx
      obtain ⟨_, l, e⟩ := residual H t lf lx
      exact ⟨_, e, .iota k rf rx l⟩
    | iota _ gf gx v =>
      obtain ⟨_, lf, rf⟩ := hf gf
      obtain ⟨_, lx, rx⟩ := hx gx
      obtain ⟨_, k, p⟩ := residual H t lf lx
      obtain ⟨_, l, q⟩ := residual H v rf rx
      rw [Option.some.inj (l.symm.trans k)] at q
      exact ⟨_, p, q⟩

private theorem stepsApp (q : Grade) (h : Steps ds a c) (e : Steps ds x y) :
    Steps ds (.app q a x) (.app q c y) :=
  (h.map (S := Step ds) (fun t => .app q t x) .appL).trans (e.map (Term.app q c) .appR)

theorem Par.steps (h : Par ds a c) : Steps ds a c := by
  induction h with
  | var | univ => exact .nil
  | @pi _ _ _ _ _ j _ _ ha hb =>
    exact (ha.map (S := Step ds) (fun t => .pi j t _) .piL).trans (hb.map (Term.pi j _) .piR)
  | @lam _ _ _ _ _ j _ _ ha hb =>
    exact (ha.map (S := Step ds) (fun t => .lam j t _) .lamL).trans (hb.map (Term.lam j _) .lamR)
  | @app _ _ _ _ _ j _ _ ha hb => exact stepsApp j ha hb
  | @beta _ _ _ _ _ j _ _ _ hb hx =>
    exact (stepsApp j (hb.map (Term.lam j _) .lamR) hx).snoc .beta
  | iota _ _ _ t hf hx =>
    exact (stepsApp _ hf hx).snoc (.root t)

private theorem shape (h : step ds x = some y) : ∃ q f z, x = .app q f z := by
  obtain ⟨_,_,_,_,_,rfl,_⟩ := parts h
  exact ⟨_,_,_,rfl⟩

theorem step_par (h : Step ds a c) : Par ds a c := by
  induction h with
  | beta => exact .beta (.refl _) (.refl _)
  | root r =>
    obtain ⟨_, _, _, rfl⟩ := shape r
    exact .iota r (.refl _) (.refl _) r
  | piL _ ih => exact .pi ih (.refl _)
  | piR _ ih => exact .pi (.refl _) ih
  | lamL _ ih => exact .lam ih (.refl _)
  | lamR _ ih => exact .lam (.refl _) ih
  | appL _ ih => exact .app ih (.refl _)
  | appR _ ih => exact .app (.refl _) ih

private theorem parallel (h : Steps ds a c) : Path (Par ds) a c := h.map id (step_par)

private theorem sequential (h : Path (Par ds) a c) : Steps ds a c := by
  induction h with
  | nil => exact .nil
  | snoc _ g ih => exact ih.trans g.steps

private theorem stripSeparated (H : separated ds = true) (h : Path (Par ds) a c) (e : Par ds a x) :
    ∃ y, Par ds c y ∧ Path (Par ds) x y := by
  induction h with
  | nil => exact ⟨_, e, .nil⟩
  | snoc _ g ih =>
    obtain ⟨_, r, s⟩ := ih
    obtain ⟨_, t, u⟩ := g.diamond H r
    exact ⟨_, t, s.snoc u⟩

private theorem joinSeparated (H : separated ds = true) (h : Path (Par ds) a c) (e : Path (Par ds) a x) :
    ∃ y, Path (Par ds) c y ∧ Path (Par ds) x y := by
  induction e with
  | nil => exact ⟨_, .nil, h⟩
  | snoc _ g ih =>
    obtain ⟨_, r, s⟩ := ih
    obtain ⟨_, t, u⟩ := stripSeparated H s g
    exact ⟨_, r.snoc t, u⟩

theorem confluence (H : separated ds = true) (h : Steps ds a c) (e : Steps ds a x) : ∃ y, Steps ds c y ∧ Steps ds x y := by
  obtain ⟨_, r, s⟩ := joinSeparated H (parallel h) (parallel e)
  exact ⟨_, sequential r, sequential s⟩

theorem Conv.join (H : separated ds = true) (h : Conv ds a c) : ∃ y, Steps ds a y ∧ Steps ds c y := by
  induction h with
  | refl => exact ⟨_, .nil, .nil⟩
  | red r => exact ⟨_, .snoc .nil r, .nil⟩
  | symm _ ih =>
    obtain ⟨_, r, s⟩ := ih
    exact ⟨_, s, r⟩
  | trans _ _ ih jh =>
    obtain ⟨_, r, s⟩ := ih
    obtain ⟨_, t, u⟩ := jh
    obtain ⟨_, v, w⟩ := confluence H s t
    exact ⟨_, r.trans v, u.trans w⟩

theorem pathPi (h : Steps ds (.pi q a b) x) :
    ∃ c e, x = .pi q c e ∧ Conv ds a c ∧ Conv ds b e := by
  induction h with
  | nil => exact ⟨_, _, rfl, .refl _, .refl _⟩
  | snoc _ g ih =>
    obtain ⟨_, _, rfl, ha, hb⟩ := ih
    cases g with
    | root e => obtain ⟨_,_,_,eq⟩ := shape e; cases eq
    | piL e => exact ⟨_, _, rfl, ha.trans (.red e), hb⟩
    | piR e => exact ⟨_, _, rfl, ha, hb.trans (.red e)⟩

theorem Conv.pi_inj (H : separated ds = true) (h : Conv ds (.pi q a b) (.pi u c e)) :
    q = u ∧ Conv ds a c ∧ Conv ds b e := by
  obtain ⟨_, m, n⟩ := h.join H
  obtain ⟨_, _, rfl, h₁, h₂⟩ := pathPi m
  obtain ⟨_, _, e, h₃, h₄⟩ := pathPi n
  cases e
  exact ⟨rfl, h₁.trans h₃.symm, h₂.trans h₄.symm⟩

private theorem chain (e : ArgsRel (Conv ds) xs ys) (h : ArgsRel (Par ds) ys zs) :
    ArgsRel (Conv ds) xs zs := by
  induction e generalizing zs with
  | nil => cases h; exact .nil
  | cons p _ ih =>
    cases h with
    | cons q qs => exact .cons (p.trans q.steps.conv) (ih qs)

private theorem meet (e : ArgsRel (Conv ds) xs zs) (h : ArgsRel (Conv ds) ys zs) :
    ArgsRel (Conv ds) xs ys := by
  induction e generalizing ys with
  | nil => cases h; exact .nil
  | cons p _ ih =>
    cases h with
    | cons q qs => exact .cons (p.trans q.symm) (ih qs)

theorem steps_spine (hj : lookup ds j = none) (e : Steps ds (applyArgs (head j) xs) y) :
    ∃ ys, y = applyArgs (head j) ys ∧ ArgsRel (Conv ds) xs ys := by
  induction e with
  | nil =>
    refine ⟨xs, rfl, ?_⟩
    induction xs with
    | nil => exact .nil
    | cons p _ ih => cases p; exact .cons (.refl _) ih
  | snoc _ s ih =>
    obtain ⟨ys,rfl,l⟩ := ih
    obtain ⟨zs,rfl,r⟩ := (step_par s).spine_inv (fun zs _ => rigid hj zs)
    exact ⟨_, rfl, chain l r⟩

theorem Conv.apps_inj (H : separated ds = true) (hj : lookup ds j = none) (hk : lookup ds k = none)
    (e : Conv ds (applyArgs (head j) xs) (applyArgs (head k) ys)) :
    j = k ∧ ArgsRel (Conv ds) xs ys := by
  obtain ⟨_,l,r⟩ := e.join H
  obtain ⟨_,rfl,p⟩ := steps_spine hj l
  obtain ⟨_,e,q⟩ := steps_spine hk r
  obtain ⟨rfl,rfl⟩ := head_inj e
  exact ⟨rfl,meet p q⟩

end Linea.Core.Mixed
