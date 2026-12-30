import Linea.Core.ErasedPaths
import Linea.Core.Numerals

/-! Parallel reduction on the image of erasure. A saturated eliminator
can fire even if its erased scrutinee was neutral before erasure.
Join these peaks in the runtime relation itself. -/
namespace Linea.Core.Runtime
open Dispatch
variable {d n m : Nat} {ds : Library d} {a c f g x y : Term (d+n)}
  {b e : Term (d+(n+1))} {q : Grade}

private def Masked (q : Grade) (x : Term n) := q = .zero → x = dummy

private inductive Together (ds : Library d) : {n : Nat} → Term (d+n) → Term (d+n) → Prop where
  | var : Together ds (.var i) (.var i)
  | hole : Together ds dummy dummy
  | lam {n : Nat} {b e : Term (d+(n+1))} {q} :
      Together ds b e → Together ds (.lam q dummy b) (.lam q dummy e)
  | app {n : Nat} {f g x y : Term (d+n)} {q} : Masked q x → Together ds f g → Together ds x y →
      Together ds (.app q f x) (.app q g y)
  | beta {n : Nat} {b e : Term (d+(n+1))} {x y : Term (d+n)} {q} :
      Masked q x → Together ds b e → Together ds x y →
      Together ds (.app q (.lam q dummy b) x) (e.instantiate y)
  | iota {n : Nat} {f g x y t u : Term (d+n)} {q} : Masked q x → root ds (.app q f x) = some t →
      Together ds f g → Together ds x y → root ds (.app q g y) = some u →
      Together ds (.app q f x) u

private theorem Masked.next (h : Masked q x) (p : Together ds x y) : Masked q y := by
  intro z
  cases h z
  cases p
  rfl

private theorem app_erased (z : Masked q x) (hf : erase f = f) (hx : erase x = x) :
    erase (.app q f x) = .app q f x := by
  rw [erase,hf,hx]
  split
  · rw [z ‹_›]
  · rfl

private theorem fixedRoot (r : root ds x = some y) : erase y = y := by
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp r
  exact again _

private theorem Together.fixed (p : Together ds x y) : erase x = x ∧ erase y = y := by
  induction p with
  | var | hole => exact ⟨rfl,rfl⟩
  | lam _ ih => simp [erase,ih]
  | app z _ w hf hx => exact ⟨app_erased z hf.1 hx.1,app_erased (z.next w) hf.2 hx.2⟩
  | beta z _ _ hb hx =>
    refine ⟨app_erased z (by simp [erase,hb]) hx.1,?_⟩
    rw [Term.instantiate,subst,hb.2]
    apply congrArg (fun s => Term.subst s _)
    funext i
    cases i using Fin.cases
    · exact hx.2
    · rfl
  | iota z _ _ _ t hf hx => exact ⟨app_erased z hf.1 hx.1,fixedRoot t⟩

private theorem root_subst (ok : ds.admit = true) (r : root ds x = some y)
    (hx : erase x = x) {s : Subst (d+n) (d+m)} (p : Fixed s)
    (hs : ∀ i, erase (s i) = s i) :
    root ds (x.subst s) = some (y.subst s) := by
  obtain ⟨t,h,rfl⟩ := Option.map_eq_some_iff.mp r
  have k := forwardRoot ok (step_subst p h)
  rw [subst,patch_same,hx,subst,funext hs] at k
  exact k

private theorem Together.rename (ok : ds.admit = true) (h : Together ds a c)
    {r : Ren (d+n) (d+m)} (p : Ren.Fixed r) : Together ds (a.rename r) (c.rename r) := by
  have rootRen {n m} {r : Ren (d+n) (d+m)} {x y : Term (d+n)} (p : Ren.Fixed r)
      (e : root ds x = some y) (hx : erase x = x) :
      root ds (x.rename r) = some (y.rename r) := by
    rw [Term.rename_eq_subst,Term.rename_eq_subst]
    exact root_subst ok e hx p.images (fun _ => rfl)
  induction h generalizing m with
  | var => exact .var
  | hole => exact .hole
  | lam _ hb => exact .lam (hb p.lift)
  | app z _ _ hf hx =>
    exact .app (fun eq => by rw [z eq]; rfl) (hf p) (hx p)
  | beta z _ _ hb hx =>
    rw [Term.rename_instantiate]
    exact .beta (fun eq => by rw [z eq]; rfl) (hb p.lift) (hx p)
  | iota z l u v t hf hx =>
    exact .iota (fun eq => by rw [z eq]; rfl)
      (rootRen p l (app_erased z u.fixed.1 v.fixed.1)) (hf p) (hx p)
      (rootRen p t (app_erased (z.next v) u.fixed.2 v.fixed.2))

private theorem Together.subst (ok : ds.admit = true) (h : Together ds a c)
    {s t : Subst (d+n) (d+m)} (p : Fixed s) (q : Fixed t)
    (r : ∀ j, Together ds (s j) (t j)) : Together ds (a.subst s) (c.subst t) := by
  have lift {n m} {s t : Subst (d+n) (d+m)} (r : ∀ j, Together ds (s j) (t j))
      (i : Fin (d+(n+1))) : Together ds (n := m+1) (Subst.lift s i) (Subst.lift t i) := by
    cases i using Fin.cases with
    | zero => exact .var
    | succ j => exact (r j).rename ok Ren.fixed_succ
  induction h generalizing m with
  | var => exact r _
  | hole => exact .hole
  | lam _ hb => exact .lam (hb p.lift q.lift (lift r))
  | app z _ _ hf hx =>
    exact .app (fun eq => by rw [z eq]; rfl) (hf p q r) (hx p q r)
  | beta z _ _ hb hx =>
    rw [Term.subst_instantiate]
    exact .beta (fun eq => by rw [z eq]; rfl) (hb p.lift q.lift (lift r)) (hx p q r)
  | iota z l u v w hf hx =>
    exact .iota (fun eq => by rw [z eq]; rfl)
      (root_subst ok l (app_erased z u.fixed.1 v.fixed.1) p (fun i => (r i).fixed.1))
      (hf p q r) (hx p q r)
      (root_subst ok w (app_erased (z.next v) u.fixed.2 v.fixed.2) q (fun i => (r i).fixed.2))

private theorem Together.inst (ok : ds.admit = true) (h : Together ds b e) (g : Together ds x y) :
    Together ds (b.instantiate x) (e.instantiate y) := by
  apply h.subst ok (Subst.preserves_instantiate x) (Subst.preserves_instantiate y)
  intro j
  cases j using Fin.cases
  · exact g
  · exact .var

private theorem Together.erase_app (q : Grade) (p : Together ds (erase f) (erase g))
    (r : Together ds (erase x) (erase y)) :
    Together ds (erase (.app q f x)) (erase (.app q g y)) := by
  cases q
  · exact .app (fun _ => rfl) p .hole
  · exact .app (by intro; contradiction) p r
  · exact .app (by intro; contradiction) p r

private theorem Together.erased {n : Nat} (x : Term (d+n)) : Together ds (erase x) (erase x) := by
  cases x with
  | var => exact .var
  | univ | pi => exact .hole
  | lam _ _ b => exact .lam (erased (n := n+1) b)
  | app q f z => exact erase_app q (erased f) (erased z)
termination_by sizeOf x

private theorem Together.same (hx : erase x = x) : Together ds x x := by
  simpa only [hx] using (Together.erased (ds := ds) x)

variable {j : Fin d} {xs ys us vs : Args (d+n)}

private theorem action (r : root ds (.app q f x) = some y) :
    ∃ (D : Rule d) (c : D.owner.Ctor) (xs ys : Args (d+n)), Match ds D c xs ys ∧
      q = D.scrut ∧ f = applyArgs (head D.key.level) xs ∧
      (q ≠ .zero → x = applyArgs (head c.key.level) ys) ∧ y = erase (contract D c xs ys) := by
  obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp r
  obtain ⟨D,c,xs,ys,m,e,rfl⟩ := parts h
  cases q <;> simp only [patch,call] at e <;> obtain ⟨z,hf,hx⟩ := Term.app.inj e
  · exact ⟨D,c,xs,ys,m,z,hf,by intro; contradiction,rfl⟩
  · exact ⟨D,c,xs,ys,m,z,hf,fun _ => hx,rfl⟩
  · exact ⟨D,c,xs,ys,m,z,hf,fun _ => hx,rfl⟩

private theorem root_shape (r : root ds x = some y) : ∃ q f z, x = .app q f z := by
  cases x with
  | app => exact ⟨_,_,_,rfl⟩
  | _ => contradiction

private theorem apart (r : root ds (.app q (.lam q dummy b) x) = some y) : False := by
  obtain ⟨_,_,_,_,_,_,h,_⟩ := action r
  exact no_lam h.symm

private theorem head_length (r : root ds (applyArgs (head j) xs) = some y) :
    ∃ D : Rule d, find ds j = some D ∧ xs.length = (elimGrades D.owner).length + 1 := by
  obtain ⟨q,f,z,e⟩ := root_shape r
  rw [e] at r
  obtain ⟨D,c,us,vs,h,rfl,rfl,_⟩ := action r
  have eq : applyArgs (head j) xs = applyArgs (head D.key.level) (us ++ [(D.scrut,z)]) := by
    rw [Dispatch.append]
    exact e
  obtain ⟨rfl,rfl⟩ := head_inj eq
  exact ⟨_,h.elim,by simp [← h.methods]⟩

private theorem Together.spine_inv (H : ∀ (zs : Args (d+n)), zs.length ≤ xs.length →
    ∀ v, root ds (applyArgs (head j) zs) ≠ some v)
    (r : Together ds (applyArgs (head j) xs) y) :
    ∃ ys, y = applyArgs (head j) ys ∧ ArgsRel (Together ds) xs ys := by
  rw [← List.reverse_reverse xs] at H r ⊢
  generalize xs.reverse = rs at H r ⊢
  induction rs generalizing y with
  | nil =>
    change Together ds (.var _) y at r
    cases r
    exact ⟨[],rfl,.nil⟩
  | cons p rs ih =>
    obtain ⟨q,x⟩ := p
    rw [List.reverse_cons] at H r ⊢
    rw [Dispatch.append] at r
    change Together ds (.app q (applyArgs (head j) rs.reverse) x) y at r
    generalize he : applyArgs (head j) rs.reverse = f at r
    cases r with
    | app _ h g =>
      subst f
      obtain ⟨ys,rfl,w⟩ := ih (fun zs l => H zs (by simp at l ⊢; omega)) h
      exact ⟨ys ++ [(q,_)],by rw [Dispatch.append]; rfl, w.snoc q g⟩
    | beta => exact (no_lam he).elim
    | iota _ r _ _ _ =>
      subst f
      apply False.elim
      apply H _ (Nat.le_refl _) _
      rw [Dispatch.append]
      exact r

private abbrev Related (ds : Library d) (x y : Term (d+n)) := Together ds (erase x) (erase y)

private theorem weakenArgs (h : ArgsRel (Together ds) xs ys) :
    ArgsRel (Related ds) xs ys := by
  induction h with
  | nil => exact .nil
  | cons p _ ih =>
    apply ArgsRel.cons _ ih
    unfold Related
    rw [p.fixed.1,p.fixed.2]
    exact p

private theorem grades (h : ArgsRel (Related ds) xs ys) :
    xs.map Prod.fst = ys.map Prod.fst := by
  induction h <;> simp_all

private theorem take (h : ArgsRel (Related ds) xs ys) (k : Nat) :
    ArgsRel (Related ds) (xs.take k) (ys.take k) := by
  induction h generalizing k with
  | nil => simp; exact .nil
  | cons p _ ih => cases k; exact .nil; exact .cons p (ih _)

private theorem drop (h : ArgsRel (Related ds) xs ys) (k : Nat) :
    ArgsRel (Related ds) (xs.drop k) (ys.drop k) := by
  induction h generalizing k with
  | nil => simp; exact .nil
  | cons p r ih => cases k; exact .cons p r; exact ih _

private theorem argAt (h : ArgsRel (Related ds) xs ys) (k : Nat) :
    Related ds (arg xs k) (arg ys k) := by
  induction h generalizing k with
  | nil => exact .hole
  | cons p _ ih => cases k; exact p; exact ih _

private theorem apps (h : ArgsRel (Related ds) xs ys) (p : Related ds x y) :
    Related ds (applyArgs x xs) (applyArgs y ys) := by
  induction h generalizing x y with
  | nil => exact p
  | cons r _ ih => exact ih (Together.erase_app _ p r)

/-- A direct recursive field can appear twice at unrestricted scrutiny.
The index of its recursive call is erased in both contractions. -/
private theorem supply_rel (D : Family d) {k l} (fs : Fields d l k)
    {s t : Subst (d+k) (d+n)} (h : ArgsRel (Related ds) xs ys)
    (r : Related ds a c) (g : Related ds x y) :
    Related ds (supply D a x s fs xs) (supply D c y t fs ys) := by
  induction fs generalizing x y xs ys with
  | result => cases h <;> exact g
  | field _ _ _ ih | child _ ix _ ih =>
    cases h with
    | nil => exact g
    | cons w v =>
      apply ih v
      first
      | exact Together.erase_app _ g w
      | apply Together.erase_app _ (Together.erase_app _ g w)
        apply Together.erase_app _ _ w
        cases ix
        · exact r
        · exact .app (fun _ => rfl) r .hole

private theorem contract_rel (r : Rule d) (c : r.owner.Ctor)
    (h : ArgsRel (Related ds) xs ys) (g : ArgsRel (Related ds) us vs) :
    Related ds (contract r c xs us) (contract r c ys vs) :=
  supply_rel r.scheme c.fields (drop g _) (apps (take h _) .var) (argAt h _)


/-- The partially applied eliminator is too short to fire. A live
constructor head is rigid. With erased scrutiny the same reconstructed
constructor suffices, regardless of changes below the eliminator. -/
private theorem commute (ok : ds.admit = true) {t : Term (d+n)}
    (z : Masked q x) (r : root ds (.app q f x) = some t)
    (pf : Together ds f g) (px : Together ds x y) :
    ∃ v, root ds (.app q g y) = some v ∧ Together ds t v := by
  obtain ⟨D,c,xs,ys,h,rfl,rfl,hx,rfl⟩ := action r
  have short (zs : Args (d+n)) (l : zs.length ≤ xs.length) (v) :
      root ds (applyArgs (head D.key.level) zs) ≠ some v := by
    intro k
    obtain ⟨_,m,e⟩ := head_length k
    cases Option.some.inj (h.elim.symm.trans m)
    rw [← h.methods,List.length_map] at e
    omega
  obtain ⟨us,rfl,l⟩ := pf.spine_inv short
  have target : ∃ vs, ArgsRel (Related ds) ys vs ∧
      (D.scrut ≠ .zero → y = applyArgs (head c.key.level) vs) := by
    by_cases zero : D.scrut = .zero
    · refine ⟨ys,?_,fun ne => (ne zero).elim⟩
      clear px hx h r
      induction ys with
      | nil => exact .nil
      | cons p _ ih => cases p; exact .cons (Together.erased _) ih
    · have sep := (Library.separated (Library.loaded ok)).rigid
        (selected h.elim).1 (List.mem_of_find?_eq_some h.ctor)
      rw [hx zero] at px
      obtain ⟨vs,rfl,k⟩ := px.spine_inv (by
        intro zs _ v e
        obtain ⟨_,finds,_⟩ := head_length e
        rw [sep] at finds
        contradiction)
      exact ⟨vs,weakenArgs k,fun _ => rfl⟩
  obtain ⟨vs,k,hy⟩ := target
  have m := weakenArgs l
  have match' : Match ds D c us vs :=
    ⟨h.elim,h.ctor,(grades m).symm.trans h.methods,(grades k).symm.trans h.fields⟩
  have eq : erase (call D c us vs) = .app D.scrut (applyArgs (head D.key.level) us) y := by
    rw [← app_erased (z.next px) pf.fixed.2 px.fixed.2]
    unfold call
    by_cases e : D.scrut = .zero
    · simp [erase,e]
    · rw [hy e]
  have next := forwardRoot ok match'.step
  rw [eq] at next
  exact ⟨_,next,contract_rel D c m k⟩

/-- Induct on one parallel step and inspect the competing step.
When one fires a rule and the other changes the operands, commute
preserves the root match so dispatch can still fire after joining them. -/
private theorem Together.diamond (ok : ds.admit = true) (h : Together ds a c)
    (e : Together ds a x) : ∃ y, Together ds c y ∧ Together ds x y := by
  induction h with
  | var => cases e; exact ⟨_,.var,.var⟩
  | hole => cases e; exact ⟨_,.hole,.hole⟩
  | lam _ hb =>
    cases e with
    | lam gb =>
      obtain ⟨_,l,r⟩ := hb gb
      exact ⟨_,.lam l,.lam r⟩
  | app z fa fx ha hx =>
    cases e with
    | app _ ga gx =>
      obtain ⟨_,la,ra⟩ := ha ga
      obtain ⟨_,lx,rx⟩ := hx gx
      exact ⟨_,.app (z.next fx) la lx,.app (z.next gx) ra rx⟩
    | beta _ gb gx =>
      cases fa
      obtain ⟨_,la,ra⟩ := ha (.lam gb)
      obtain ⟨_,lx,rx⟩ := hx gx
      cases la
      cases ra
      rename_i lb rb
      exact ⟨_,.beta (z.next fx) lb lx,rb.inst ok rx⟩
    | iota _ r gf gx t =>
      obtain ⟨_,lf,rf⟩ := ha gf
      obtain ⟨_,lx,rx⟩ := hx gx
      obtain ⟨_,leftRoot,_⟩ := commute ok z r fa fx
      obtain ⟨_,joinedRoot,contracted⟩ := commute ok (z.next gx) t rf rx
      exact ⟨_,.iota (z.next fx) leftRoot lf lx joinedRoot,contracted⟩
  | beta z _ fx hb hx =>
    cases e with
    | app _ ga gx =>
      cases ga with
      | lam gb =>
        obtain ⟨_,lb,rb⟩ := hb gb
        obtain ⟨_,lx,rx⟩ := hx gx
        exact ⟨_,lb.inst ok lx,.beta (z.next gx) rb rx⟩
    | beta _ gb gx =>
      obtain ⟨_,lb,rb⟩ := hb gb
      obtain ⟨_,lx,rx⟩ := hx gx
      exact ⟨_,lb.inst ok lx,rb.inst ok rx⟩
    | iota _ r _ _ _ => exact (apart r).elim
  | iota z r _ fx t hf hx =>
    cases e with
    | beta => exact (apart r).elim
    | app _ gf gx =>
      obtain ⟨_,lf,rf⟩ := hf gf
      obtain ⟨_,lx,rx⟩ := hx gx
      obtain ⟨_,rightRoot,_⟩ := commute ok z r gf gx
      obtain ⟨_,joinedRoot,contracted⟩ := commute ok (z.next fx) t lf lx
      exact ⟨_,contracted,.iota (z.next gx) rightRoot rf rx joinedRoot⟩
    | iota _ _ gf gx v =>
      obtain ⟨_,lf,rf⟩ := hf gf
      obtain ⟨_,lx,rx⟩ := hx gx
      obtain ⟨_,leftRoot,leftStep⟩ := commute ok (z.next fx) t lf lx
      obtain ⟨_,rightRoot,rightStep⟩ := commute ok (z.next gx) v rf rx
      rw [Option.some.inj (rightRoot.symm.trans leftRoot)] at rightStep
      exact ⟨_,leftStep,rightStep⟩


private theorem app_fixed (h : erase (.app q f x) = .app q f x) :
    Masked q x ∧ erase f = f ∧ erase x = x := by
  rw [erase] at h
  obtain ⟨_,hf,hx⟩ := Term.app.inj h
  split at hx
  · cases hx
    exact ⟨fun _ => rfl,hf,rfl⟩
  · exact ⟨by intro; contradiction,hf,hx⟩

private theorem parallel_move (h : Move ds x y) (hx : erase x = x) : Together ds x y := by
  induction h with
  | rule r =>
    obtain ⟨_,_,_,rfl⟩ := root_shape r
    obtain ⟨z,hf,hx⟩ := app_fixed hx
    exact .iota z r (.same hf) (.same hx) r
  | beta =>
    obtain ⟨z,hf,hx⟩ := app_fixed hx
    rw [erase] at hf
    exact .beta z (.same (Term.lam.inj hf).2.2) (.same hx)
  | body _ ih =>
    rw [erase] at hx
    exact .lam (ih (Term.lam.inj hx).2.2)
  | left _ ih =>
    obtain ⟨z,hf,hx⟩ := app_fixed hx
    exact .app z (ih hf) (.same hx)
  | right _ _ ih =>
    obtain ⟨z,hf,hx⟩ := app_fixed hx
    exact .app z (.same hf) (ih hx)

private theorem moves_app (z : Masked q x) (p : Together ds x y)
    (hf : Moves ds f g) (hx : Moves ds x y) : Moves ds (.app q f x) (.app q g y) := by
  have l := hf.map (S := Move ds) (fun t => .app q t x) Move.left
  by_cases e : q = .zero
  · rw [z.next p e,← z e]
    exact l
  · exact l.trans (hx.map (Term.app q g) (Move.right e))

private theorem Together.moves (h : Together ds x y) : Moves ds x y := by
  induction h with
  | var | hole => exact .nil
  | @lam _ _ _ q _ ih => exact ih.map (Term.lam q dummy) Move.body
  | app z _ v hf hx => exact moves_app z v hf hx
  | @beta _ _ _ _ _ q z _ v hb hx =>
    exact (moves_app z v (hb.map (Term.lam q dummy) Move.body) hx).snoc .beta
  | iota z _ _ v t hf hx => exact (moves_app z v hf hx).snoc (.rule t)

private theorem parallel_path (p : Moves ds x y) (h : erase x = x) :
    Path (Together ds) x y ∧ erase y = y := by
  induction p with
  | nil => exact ⟨.nil,h⟩
  | snoc _ r ih =>
    have m := parallel_move r ih.2
    exact ⟨ih.1.snoc m,m.fixed.2⟩

private theorem moves_path (h : Path (Together ds) x y) : Moves ds x y := by
  induction h with
  | nil => exact .nil
  | snoc _ r ih => exact ih.trans r.moves

private theorem strip (ok : ds.admit = true) (h : Path (Together ds) a c)
    (e : Together ds a x) : ∃ y, Together ds c y ∧ Path (Together ds) x y := by
  induction h with
  | nil => exact ⟨_,e,.nil⟩
  | snoc _ g ih =>
    obtain ⟨_,r,s⟩ := ih
    obtain ⟨_,t,u⟩ := g.diamond ok r
    exact ⟨_,t,s.snoc u⟩

private theorem joinPaths (ok : ds.admit = true) (h : Path (Together ds) a c)
    (e : Path (Together ds) a x) : ∃ y, Path (Together ds) c y ∧ Path (Together ds) x y := by
  induction e with
  | nil => exact ⟨_,.nil,h⟩
  | snoc _ g ih =>
    obtain ⟨_,r,s⟩ := ih
    obtain ⟨_,t,u⟩ := strip ok s g
    exact ⟨_,r.snoc t,u⟩

/-- Any two finite reductions from an erasure have a common continuation.
No typing or payment premise is needed, and the term may be open. -/
theorem confluence (ok : ds.admit = true) (p : Moves ds (erase a) x)
    (q : Moves ds (erase a) y) : ∃ t, Moves ds x t ∧ Moves ds y t := by
  obtain ⟨_,l,r⟩ := joinPaths ok (parallel_path p (again _)).1 (parallel_path q (again _)).1
  exact ⟨_,moves_path l,moves_path r⟩

theorem stop_eq (nf : ∀ t, ¬ Move ds x t) (p : Moves ds x y) : x = y := by
  induction p with
  | nil => rfl
  | snoc _ e ih => cases ih; exact (nf _ e).elim

/-- Any reached irreducible answer can be reached again from each finite
prefix. This does not constrain the length or choice of that continuation. -/
theorem continuation (ok : ds.admit = true) (p : Moves ds (erase a) x)
    (q : Moves ds (erase a) y) (nf : ∀ t, ¬ Move ds y t) : Moves ds x y := by
  obtain ⟨t,l,r⟩ := confluence ok p q
  exact (stop_eq nf r).symm ▸ l

/-- A paid source convertible to a normal term whose erasure also stops
gives a common destination and the same allowance after every prefix. -/
theorem observation {u : Budget n} (ok : ds.admit = true)
    (pay : Usage.Demand ds.signature a u) (eq : Conv ds a c)
    (normal : Normal ds c) (erased : ∀ t, ¬ Move ds (erase c) t)
    (pre : Moves ds (erase a) x) :
    Moves ds x (erase c) ∧ Usage.Demand ds.signature x u := by
  have load := Library.loaded ok
  obtain ⟨_,p,q⟩ := Conv.join load eq
  rw [← normal.stop q] at p
  exact ⟨continuation ok pre (simulate ok pay p) erased,
    residual load ((demand _).mpr pay) pre⟩

open Checker
variable {z s : Fin d} {k : Nat}

theorem erase_numeral (z s : Fin d) (k : Nat) :
    erase (numeral z s k) = numeral z s k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [numeral,erase,ih]

private theorem numeral_normal (ds : Library d) (z s : Fin d) (k : Nat) :
    Normal ds (n := 0) (numeral z s k) := by
  induction k with
  | zero =>
    intro _ r
    rw [numeral] at r
    cases r with
    | root e => contradiction
  | succ k ih =>
    intro _ r
    rw [numeral] at r
    cases r with
    | appR h => exact ih h
    | appL h => cases h; contradiction
    | root h =>
      obtain ⟨D,c,xs,ys,m,e,_⟩ := parts h
      have hf := (Term.app.inj e).2.1
      have v := view_args D.key.level (n := 0) xs []
      rw [← hf,List.append_nil] at v
      unfold view at v
      simp only [spine] at v
      cases s using Slot.cases (d := d) (n := 0) with
      | l i => exact Fin.elim0 i
      | g j =>
        simp only [Slot.split_decl,Option.some.injEq,Prod.mk.injEq] at v
        have len := congrArg List.length m.methods
        rw [← v.2] at len
        simp [elimGrades] at len
        omega

/-- The successor spine contains no runtime redex. In particular its
first operand alone cannot supply both a motive and a scrutinee. -/
theorem numeral_stops (ds : Library d) (z s : Fin d) (k : Nat) :
    ∀ t, ¬ Move ds (n := 0) (numeral z s k) t := by
  induction k with
  | zero =>
    intro _ r
    rw [numeral] at r
    cases r with
    | rule e => contradiction
  | succ k ih =>
    intro _ r
    rw [numeral] at r
    cases r with
    | right _ h => exact ih _ h
    | left h => cases h; contradiction
    | rule h =>
      obtain ⟨_,e,_⟩ := Option.map_eq_some_iff.mp h
      exact numeral_normal ds z s (k+1) (.root e)

end Linea.Core.Runtime

namespace Linea.Core.Checker.NatShape
open Linea.Core.Runtime Usage
variable {d : Nat} (N : NatShape d) {ds : Library d} {t : Term d} {k : Nat}

/-- Exact success on raw inputs, including continuation to the reported
numeral and the original payment after every finite runtime prefix. -/
theorem run_runtime_iff :
    N.run ds t = some k ↔ Judgment ds .empty t N.typeTerm Budget.empty ∧
      Steps ds (n := 0) t (numeral N.z N.s k) ∧
      ∀ v, Moves ds (n := 0) (erase t) v →
        Moves ds (n := 0) v (numeral N.z N.s k) ∧ Demand ds.signature (n := 0) v Budget.empty := by
  rw [N.run_iff]
  constructor
  · rintro ⟨ok,p,_⟩
    refine ⟨ok,p,fun v pre => ?_⟩
    have path := simulate ok.1 ok.2.2.2 p
    rw [erase_numeral] at path
    exact ⟨continuation ok.1 pre path (numeral_stops ds N.z N.s k),
      residual (Library.loaded ok.1) ((demand _).mpr ok.2.2.2) pre⟩
  · rintro ⟨ok,p,_⟩
    exact ⟨ok,p,numeral_normal ..⟩

/-- For a checked input at an installed Nat family, runtime reachability
alone identifies the answer. No source reduction witness is required. -/
theorem target_iff (mem : N.family ∈ ds) (ok : Judgment ds .empty t N.typeTerm Budget.empty) :
    N.run ds t = some k ↔ Moves ds (n := 0) (erase t) (numeral N.z N.s k) := by
  constructor
  · intro h
    exact (((N.run_runtime_iff).mp h).2.2 _ .nil).1
  · intro path
    obtain ⟨j,hj⟩ := (N.succeeds mem).mpr ok
    have p := (((N.run_runtime_iff).mp hj).2.2 _ path).1
    have e : numeral N.z N.s k = numeral N.z N.s j :=
      stop_eq (numeral_stops ds N.z N.s k) p
    exact hj.trans ((readNumeral N.z N.s j).symm.trans
      ((congrArg (readNat N.z N.s) e.symm).trans (readNumeral ..)))

end Linea.Core.Checker.NatShape
