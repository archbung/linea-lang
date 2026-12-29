import Linea.Core.Parallel

/-! Joining and injectivity over loaded libraries. Parallel reduction
follows the diamond argument of Takahashi, *Parallel Reductions in
λ-Calculus*. The generated rules need an additional residual lemma. -/
namespace Linea.Core
open Dispatch
variable {d n : Nat} {ds : Library d} {a c f g x y : Term (d+n)}
  {b e : Term (d+(n+1))} {q u : Grade} {j k : Fin d} {xs ys zs : Args (d+n)}

private theorem apart (r : step ds (.app q (.lam q a b) x) = some y) : False := by
  rw [step] at r
  simp [view,spine] at r

private theorem rigid (hj : find ds j = none) (xs : Args (d+n)) (v) :
    step ds (applyArgs (head j) xs) ≠ some v := by
  intro r
  obtain ⟨_,k,_⟩ := step_head r
  rw [hj] at k
  contradiction

/-- Even a partially installed table can have disjoint heads. -/
structure Separated (ds : Library d) : Prop where
  rigid : ∀ {D : Family d}, D ∈ ds → ∀ {c : D.Ctor}, c ∈ D.ctors → find ds c.key.level = none

theorem Library.separated (ok : ds.load = true) : Separated ds :=
  ⟨fun {D} hd {_} hc => disjoint ok hd (.tail _
    (List.mem_map_of_mem (f := fun c : D.Ctor => c.key.level) hc))⟩

/-- The operator preceding scrutiny is too short to fire. The constructor
cannot dispatch. Thus parallel reduction leaves both graded spines intact. -/
private theorem residual (ok : Separated ds) {t}
    (r : step ds (.app q f x) = some t) (pf : Par ds f g) (px : Par ds x y) :
    ∃ v, step ds (.app q g y) = some v ∧ Par ds t v := by
  obtain ⟨D,c,xs,ys,h,eq,rfl⟩ := parts r
  unfold call at eq
  cases eq
  have short (zs : Args (d+n)) (l : zs.length ≤ xs.length) (v) :
      step ds (applyArgs (head D.elim.level) zs) ≠ some v := by
    intro k
    obtain ⟨_,z,e⟩ := step_head k
    cases congrArg Rule.owner (Option.some.inj (h.elim.symm.trans z))
    rw [← h.methods, List.length_map] at e
    omega
  have sep := ok.rigid (selected h.elim).1 (List.mem_of_find?_eq_some h.ctor)
  obtain ⟨us,rfl,l⟩ := pf.spine_inv short
  obtain ⟨vs,rfl,k⟩ := px.spine_inv (fun zs _ => rigid sep zs)
  have match' : Match ds D c us vs :=
    ⟨h.elim,h.ctor,l.grades.symm.trans h.methods,k.grades.symm.trans h.fields⟩
  exact ⟨_,match'.step,l.contract_rel D c k⟩

/-- Join function and argument independently. If one side contracts,
the residual condition contracts the same root after that join. If both
contract, determinism identifies the two resulting targets. -/
theorem Par.diamond_of_separated (H : Separated ds) (h : Par ds a c) (e : Par ds a x) : ∃ y, Par ds c y ∧ Par ds x y := by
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

theorem Par.diamond (H : ds.load = true) (h : Par ds a c) (e : Par ds a x) :
    ∃ y, Par ds c y ∧ Par ds x y := h.diamond_of_separated (Library.separated H) e

theorem steps_app (q : Grade) (h : Steps ds a c) (e : Steps ds x y) :
    Steps ds (.app q a x) (.app q c y) :=
  (h.map (S := Step ds) (fun t => .app q t x) .appL).trans (e.map (Term.app q c) .appR)

theorem Par.steps (h : Par ds a c) : Steps ds a c := by
  induction h with
  | var | univ => exact .nil
  | @pi _ _ _ _ _ j _ _ ha hb =>
    exact (ha.map (S := Step ds) (fun t => .pi j t _) .piL).trans (hb.map (Term.pi j _) .piR)
  | @lam _ _ _ _ _ j _ _ ha hb =>
    exact (ha.map (S := Step ds) (fun t => .lam j t _) .lamL).trans (hb.map (Term.lam j _) .lamR)
  | @app _ _ _ _ _ j _ _ ha hb => exact steps_app j ha hb
  | @beta _ _ _ _ _ j _ _ _ hb hx =>
    exact (steps_app j (hb.map (Term.lam j _) .lamR) hx).snoc .beta
  | iota _ _ _ t hf hx =>
    exact (steps_app _ hf hx).snoc (.root t)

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

theorem parallel (h : Steps ds a c) : Path (Par ds) a c := h.map id (step_par)

theorem steps (h : Path (Par ds) a c) : Steps ds a c := by
  induction h with
  | nil => exact .nil
  | snoc _ g ih => exact ih.trans g.steps

private theorem stripSeparated (H : Separated ds) (h : Path (Par ds) a c) (e : Par ds a x) :
    ∃ y, Par ds c y ∧ Path (Par ds) x y := by
  induction h with
  | nil => exact ⟨_, e, .nil⟩
  | snoc _ g ih =>
    obtain ⟨_, r, s⟩ := ih
    obtain ⟨_, t, u⟩ := g.diamond_of_separated H r
    exact ⟨_, t, s.snoc u⟩

private theorem joinSeparated (H : Separated ds) (h : Path (Par ds) a c) (e : Path (Par ds) a x) :
    ∃ y, Path (Par ds) c y ∧ Path (Par ds) x y := by
  induction e with
  | nil => exact ⟨_, .nil, h⟩
  | snoc _ g ih =>
    obtain ⟨_, r, s⟩ := ih
    obtain ⟨_, t, u⟩ := stripSeparated H s g
    exact ⟨_, r.snoc t, u⟩

theorem strip (H : ds.load = true) (h : Path (Par ds) a c) (e : Par ds a x) :
    ∃ y, Par ds c y ∧ Path (Par ds) x y := stripSeparated (Library.separated H) h e

theorem join (H : ds.load = true) (h : Path (Par ds) a c) (e : Path (Par ds) a x) :
    ∃ y, Path (Par ds) c y ∧ Path (Par ds) x y := joinSeparated (Library.separated H) h e

theorem Separated.confluence (H : Separated ds) (h : Steps ds a c) (e : Steps ds a x) : ∃ y, Steps ds c y ∧ Steps ds x y := by
  obtain ⟨_, r, s⟩ := joinSeparated H (parallel h) (parallel e)
  exact ⟨_, steps r, steps s⟩

theorem confluence (H : ds.load = true) (h : Steps ds a c) (e : Steps ds a x) :
    ∃ y, Steps ds c y ∧ Steps ds x y := (Library.separated H).confluence h e

theorem Conv.join_of_separated (H : Separated ds) (h : Conv ds a c) : ∃ y, Steps ds a y ∧ Steps ds c y := by
  induction h with
  | refl => exact ⟨_, .nil, .nil⟩
  | red r => exact ⟨_, .snoc .nil r, .nil⟩
  | symm _ ih =>
    obtain ⟨_, r, s⟩ := ih
    exact ⟨_, s, r⟩
  | trans _ _ ih jh =>
    obtain ⟨_, r, s⟩ := ih
    obtain ⟨_, t, u⟩ := jh
    obtain ⟨_, v, w⟩ := H.confluence s t
    exact ⟨_, r.trans v, u.trans w⟩

theorem Conv.join (H : ds.load = true) (h : Conv ds a c) : ∃ y, Steps ds a y ∧ Steps ds c y :=
  h.join_of_separated (Library.separated H)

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

theorem Conv.pi_inj (H : ds.load = true) (h : Conv ds (.pi q a b) (.pi u c e)) :
    q = u ∧ Conv ds a c ∧ Conv ds b e := by
  obtain ⟨_, m, n⟩ := h.join H
  obtain ⟨_, _, rfl, h₁, h₂⟩ := pathPi m
  obtain ⟨_, _, e, h₃, h₄⟩ := pathPi n
  cases e
  exact ⟨rfl, h₁.trans h₃.symm, h₂.trans h₄.symm⟩

theorem ArgsRel.chain (e : ArgsRel (Conv ds) xs ys) (h : ArgsRel (Par ds) ys zs) :
    ArgsRel (Conv ds) xs zs := by
  induction e generalizing zs with
  | nil => cases h; exact .nil
  | cons p _ ih =>
    cases h with
    | cons q qs => exact .cons (p.trans q.steps.conv) (ih qs)

theorem ArgsRel.meet (e : ArgsRel (Conv ds) xs zs) (h : ArgsRel (Conv ds) ys zs) :
    ArgsRel (Conv ds) xs ys := by
  induction e generalizing ys with
  | nil => cases h; exact .nil
  | cons p _ ih =>
    cases h with
    | cons q qs => exact .cons (p.trans q.symm) (ih qs)

theorem steps_spine (hj : find ds j = none) (e : Steps ds (applyArgs (head j) xs) y) :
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
    exact ⟨_, rfl, l.chain r⟩

theorem Conv.apps_inj (H : ds.load = true) (hj : find ds j = none) (hk : find ds k = none)
    (e : Conv ds (applyArgs (head j) xs) (applyArgs (head k) ys)) :
    j = k ∧ ArgsRel (Conv ds) xs ys := by
  obtain ⟨_,l,r⟩ := e.join H
  obtain ⟨_,rfl,p⟩ := steps_spine hj l
  obtain ⟨_,e,q⟩ := steps_spine hk r
  obtain ⟨rfl,rfl⟩ := head_inj e
  exact ⟨rfl,p.meet q⟩

end Linea.Core
