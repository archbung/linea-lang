import Linea.Core.Mixed.ErasedRoot

/-! Joining open runtime paths for mixed programs. An erased data
scrutinee can enable dispatch even when its source was neutral.
Follow the parallel reduction argument of RuntimeJoin on the image
of erasure. As in Mixed.Joining, use the scoped arm body to handle
data elimination and both kinds of observation uniformly. -/
namespace Linea.Core.Mixed.Runtime
open Linea.Core.Runtime (dummy erase again subst)
open Dispatch (Args applyArgs head no_lam head_inj arg parameters)
variable {d n m : Nat} {ds : Library d} {a c f g x y : Term (d+n)}
  {b e : Term (d+(n+1))} {q : Grade}

/-- A zero-grade argument is always represented by a dummy slot. -/
def Masked (q : Grade) (x : Term n) := q = .zero → x = dummy

/-- Parallel runtime reduction on erased terms. A dispatch step
records both matches, before and after reducing its operands. -/
inductive Together (ds : Library d) : {n : Nat} → Term (d+n) → Term (d+n) → Prop where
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

theorem Masked.next (h : Masked q x) (p : Together ds x y) : Masked q y := by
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

theorem Together.fixed (p : Together ds x y) : erase x = x ∧ erase y = y := by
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

private theorem root_subst (ok : admit ds = true) (r : root ds x = some y)
    (hx : erase x = x) {s : Subst (d+n) (d+m)} (p : Fixed s)
    (hs : ∀ i, erase (s i) = s i) :
    root ds (x.subst s) = some (y.subst s) := by
  obtain ⟨t,h,rfl⟩ := Option.map_eq_some_iff.mp r
  have k := forwardRoot ok (step_subst p h)
  rw [subst,patch_same,hx,subst,funext hs] at k
  exact k

private theorem Together.rename (ok : admit ds = true) (h : Together ds a c)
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

private theorem Together.subst (ok : admit ds = true) (h : Together ds a c)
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

private theorem Together.inst (ok : admit ds = true) (h : Together ds b e) (g : Together ds x y) :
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

theorem Together.same (hx : erase x = x) : Together ds x x := by
  simpa only [hx] using (Together.erased (ds := ds) x)

variable {j : Fin d} {xs ys us vs : Args (d+n)}

private theorem action (r : root ds (.app q f x) = some y) :
    ∃ (D : Code d) (c : Arm d) (xs ys : Args (d+n)), Match (program ds) D c xs ys ∧
      q = D.grade ∧ f = applyArgs (head D.key) xs ∧
      (q ≠ .zero → x = applyArgs (head c.key) ys) ∧ y = erase (c.run xs ys) := by
  obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp r
  obtain ⟨D,c,xs,ys,m,e,rfl⟩ := parts h
  cases q <;> simp only [patch,call] at e <;> obtain ⟨z,hf,hx⟩ := Term.app.inj e
  · exact ⟨D,c,xs,ys,m,z,hf,by intro; contradiction,rfl⟩
  · exact ⟨D,c,xs,ys,m,z,hf,fun _ => hx,rfl⟩
  · exact ⟨D,c,xs,ys,m,z,hf,fun _ => hx,rfl⟩

theorem root_shape (r : root ds x = some y) : ∃ q f z, x = .app q f z := by
  cases x with
  | app => exact ⟨_,_,_,rfl⟩
  | _ => contradiction

private theorem apart (r : root ds (.app q (.lam q dummy b) x) = some y) : False := by
  obtain ⟨_,_,_,_,_,_,h,_⟩ := action r
  exact no_lam h.symm

private theorem head_length (r : root ds (applyArgs (head j) xs) = some y) :
    ∃ D : Code d, lookup (program ds) j = some D ∧ xs.length = D.grades.length + 1 := by
  obtain ⟨q,f,z,e⟩ := root_shape r
  rw [e] at r
  obtain ⟨D,c,us,vs,h,rfl,rfl,_⟩ := action r
  have eq : applyArgs (head j) xs = applyArgs (head D.key) (us ++ [(D.grade,z)]) := by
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

private theorem argAt (h : ArgsRel (Related ds) xs ys) (k : Nat) :
    Related ds (arg xs k) (arg ys k) := by
  induction h generalizing k with
  | nil => exact .hole
  | cons p _ ih => cases k; exact p; exact ih _

/-- Instantiate the erased arm body with parallel images from both
spines. This also covers substitutions into a returned function and
occurrences under binders in the generated action. -/
private theorem run_rel (ok : admit ds = true) (arm : Arm d)
    (h : ArgsRel (Related ds) xs ys) (g : ArgsRel (Related ds) us vs) :
    Related ds (arm.run xs us) (arm.run ys vs) := by
  have both : ArgsRel (Related ds) (xs ++ us) (ys ++ vs) := by
    induction h with
    | nil => exact g
    | cons p _ ih => exact .cons p ih
  have fix (zs : Args (d+n)) :
      Fixed (fun i => erase (parameters (d := d) arm.arity zs i)) := by
    intro j
    simp only [parameters,Subst.ofLocals,Slot.split_decl]
    rfl
  unfold Related Arm.run
  rw [subst,subst]
  apply (Together.erased arm.body).subst ok (fix _) (fix _)
  intro i
  cases i using Slot.cases (d := d) (n := arm.arity) with
  | l i => simp only [parameters,Subst.ofLocals_loc]; exact argAt both _
  | g i => simp only [parameters,Subst.ofLocals,Slot.split_decl]; exact .var

/-- The operator prefix is too short to fire. Separation keeps each
live producer rigid, including a roll or a specialized introduction.
For erased scrutiny keep the same reconstructed data constructor
while reducing the operator arguments. -/
private theorem commute (ok : admit ds = true) {t : Term (d+n)}
    (z : Masked q x) (r : root ds (.app q f x) = some t)
    (pf : Together ds f g) (px : Together ds x y) :
    ∃ v, root ds (.app q g y) = some v ∧ Together ds t v := by
  obtain ⟨D,c,xs,ys,h,rfl,rfl,hx,rfl⟩ := action r
  have short (zs : Args (d+n)) (l : zs.length ≤ xs.length) (v) :
      root ds (applyArgs (head D.key) zs) ≠ some v := by
    intro k
    obtain ⟨_,m,e⟩ := head_length k
    cases Option.some.inj (h.elim.symm.trans m)
    rw [← h.methods,List.length_map] at e
    omega
  obtain ⟨us,rfl,l⟩ := pf.spine_inv short
  have target : ∃ vs, ArgsRel (Related ds) ys vs ∧
      (D.grade ≠ .zero → y = applyArgs (head c.key) vs) := by
    by_cases zero : D.grade = .zero
    · refine ⟨ys,?_,fun ne => (ne zero).elim⟩
      clear px hx h r
      induction ys with
      | nil => exact .nil
      | cons p _ ih => cases p; exact .cons (Together.erased _) ih
    · have sep : lookup (program ds) c.key = none := by
        have hr : D ∈ program ds := List.mem_of_find?_eq_some h.elim
        have hc : c ∈ D.arms := List.mem_of_find?_eq_some h.ctor
        have sep := List.all_eq_true.mp (disjoint (loaded ok)) D hr
        simpa using List.all_eq_true.mp sep c hc
      rw [hx zero] at px
      obtain ⟨vs,rfl,k⟩ := px.spine_inv (by
        intro zs _ v e
        obtain ⟨_,finds,_⟩ := head_length e
        rw [sep] at finds
        contradiction)
      exact ⟨vs,weakenArgs k,fun _ => rfl⟩
  obtain ⟨vs,k,hy⟩ := target
  have m := weakenArgs l
  have match' : Match (program ds) D c us vs :=
    ⟨h.elim,h.ctor,(grades m).symm.trans h.methods,(grades k).symm.trans h.fields⟩
  have eq : erase (call D c us vs) = .app D.grade (applyArgs (head D.key) us) y := by
    rw [← app_erased (z.next px) pf.fixed.2 px.fixed.2]
    unfold call
    by_cases e : D.grade = .zero
    · simp [erase,e]
    · rw [hy e]
  have next := forwardRoot ok match'.step
  rw [eq] at next
  exact ⟨_,next,run_rel ok c m k⟩

/-- Induct on one parallel step and inspect the competing step.
When one fires a rule and the other changes the operands, commute
preserves the root match so dispatch can still fire after joining them. -/
theorem Together.diamond (ok : admit ds = true) (h : Together ds a c)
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

end Linea.Core.Mixed.Runtime
