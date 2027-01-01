import Linea.Core.Mixed.ActionTypedTemplate
import Linea.Core.Mixed.Reach
import Linea.Core.Mixed.RowScope

/-! Bound the declaration dependencies of an emitted introduction.
Only the recursive callback may use the introduction itself. -/
namespace Linea.Core.Mixed
open Dispatch
namespace ArmScope
variable {d n k l : Nat} {b : Bool} {j : Fin d} {p : Fin d → Prop}

private theorem wk {x : Term (d+n)} (h : Uses p x) : Uses (n := n+1) p x.weaken := by
  rw [Uses, Uses.push]
  exact Within.rename h (s := Fin.succ) (fun _ e => e)

private theorem fresh : Uses (n := n+1) p (.var 0) := by
  rw [Uses, Uses.push]
  exact True.intro

private theorem lam {q} {a : Term (d+n)} {t : Term (d+(n+1))}
    (h : Uses p a) (ht : Uses (n := n+1) p t) : Uses p (.lam q a t) := by
  rw [Uses, Uses.push] at ht
  exact ⟨h,ht⟩

private theorem lift {s : Subst (d+k) (d+n)}
    (hs : ∀ i, earlier j i = true → Uses p (s i)) :
    ∀ i, earlier (k := k+1) j i = true → Uses (n := n+1) p (Subst.lift s i) := by
  intro i h
  cases i using Fin.cases with
  | zero => exact fresh
  | succ i =>
    refine wk (hs i ?_)
    cases i using Slot.cases (d := d) (n := k) with
    | l i => simp [earlier,Slot.split_loc]
    | g c =>
      rw [← Slot.decl_succ,earlier,Slot.split_decl] at h
      simpa only [earlier,Slot.split_decl] using h

private theorem params {xs : Args (d+n)} (hx : ∀ a ∈ xs, Uses p a.2)
    (hj : ∀ c : Fin d, c.val < j.val → p c) :
    ∀ i, earlier j i = true → Uses p (parameters k xs i) := by
  intro i hi
  cases i using Slot.cases (d := d) (n := k) with
  | l i =>
    rw [parameters, Subst.ofLocals_loc]
    exact Uses.arg hx _
  | g c =>
    rw [parameters,Subst.ofLocals,Slot.split_decl]
    rw [earlier,Slot.split_decl] at hi
    exact Uses.decl.mpr (hj c (of_decide_eq_true hi))

private theorem actuals {L : Layer d k} {s : Subst (d+k) (d+n)} {X : Term (d+n)}
    (ha : L.args.all (Literal.inScope (earlier j)) = true)
    (hs : ∀ i, earlier j i = true → Uses p (s i)) (hx : Uses p X) :
    ∀ a ∈ L.actuals s X, Uses p a.2 := by
  have fixed : ∀ a ∈ L.args.map (fun t => (Grade.zero, t.subst s)), Uses p a.2 := by
    intro a h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    exact (Within.scope (x := t) (p := earlier j) (List.all_eq_true.mp ha t ht)).subst hs
  intro a h
  simp only [Layer.actuals,List.mem_append,List.mem_singleton] at h
  rcases h with (h|rfl)|h
  · exact fixed a (List.mem_of_mem_take h)
  · exact hx
  · exact fixed a (List.mem_of_mem_drop h)

variable {cat : Catalog d} {B : Receiver d} {I : Intro d}

private theorem layer (ok : receiverOK cat B = true) (lt : B.key.level.val < l)
    {L : Layer d k} (valid : layerOK cat B.key.level b B.level B.intros L = true)
    (need : Demand.mk L.target (L.source I.level) L.carrier ∈ demands B)
    {s : Subst (d+k) (d+n)} {S R g x y : Term (d+n)}
    (hs : ∀ i, earlier B.key.level i = true → Uses (fun c : Fin d => c.val < l) (s i))
    (hS : Uses (fun c : Fin d => c.val < l) S)
    (hR : Uses (fun c : Fin d => c.val < l) R)
    (hg : Uses (fun c : Fin d => c.val < l) g)
    (hx : Uses (fun c : Fin d => c.val < l) x)
    (eq : layerAction b cat I.level L s S R g x = some y) :
    Uses (fun c : Fin d => c.val < l) y := by
  obtain ⟨u,v,resolved,all⟩ := demand_resolved ok need
  have ann := List.all_eq_true.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).2 _ need
  rw [demandOK,resolved] at ann
  have hu := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ann _ (.head _))).2
  unfold resolveDemand at resolved
  obtain ⟨T,ht,rest⟩ := Option.bind_eq_some_iff.mp resolved
  obtain ⟨D,hd,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨r,hr,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨t,ht',e⟩ := Option.bind_eq_some_iff.mp rest
  change some (r,t) = some (u,v) at e
  cases Option.some.inj e
  change resolve cat L.target = some T at ht
  change resolve cat (L.source I.level) = some D at hd
  have mem : u ∈ D.rules := List.mem_of_find?_eq_some hr
  rw [D.owns mem] at hu all
  rw [T.owns (List.mem_of_find?_eq_some ht')] at all
  have dlt : D.key.level.val < l := Nat.lt_trans (all D (.head _) _ (by
    exact List.mem_append_left _ (.head _))) lt
  have tlt : T.key.level.val < l := Nat.lt_trans (all T (.tail _ (.head _)) _ (by
    exact List.mem_append_left _ (.head _))) lt
  have rlt : u.key.level.val < l := Nat.lt_trans (all D (.head _) u.entry
    (List.mem_append_right _ (List.mem_map.mpr ⟨u,mem,rfl⟩))) lt
  have clt : ∀ a ∈ T.ctors, a.key.level.val < l := fun a ha =>
    Nat.lt_trans (all T (.tail _ (.head _)) (a.key,T.constructorType a)
      (List.mem_append_left _ (.tail _ (List.mem_map.mpr ⟨a,ha,rfl⟩)))) lt
  rw [layerOK,ht] at valid
  simp only [Bool.and_eq_true] at valid
  have src := actuals (L := L) valid.1.1.2 hs hS
  have dst := actuals (L := L) valid.1.1.2 hs hR
  have env := params (k := D.arity) (j := D.key.level) src (fun _ h => Nat.lt_trans h dlt)
  have A := Uses.args.mpr ⟨(Uses.decl (j := D.key.level) (p := fun c => c.val < l)).mpr dlt,src⟩
  have C := Uses.args.mpr ⟨(Uses.decl (j := T.key.level) (p := fun c => c.val < l)).mpr tlt,dst⟩
  simp only [layerAction,hd,ht,hr,Option.bind_eq_bind,Option.bind_some] at eq
  obtain ⟨f,hf,out⟩ := Option.bind_eq_some_iff.mp eq
  have fr := Uses.args.mpr ⟨(Uses.decl (j := u.key.level) (p := fun c => c.val < l)).mpr rlt,src⟩
  have h : Uses (fun c : Fin d => c.val < l) f := by
    refine methods env hu dlt clt dst hS hg (Uses.app.mpr ⟨fr,?_⟩) hf
    have ix := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hu).1).2
    cases e : D.index with
    | none => exact lam A (wk C)
    | some a =>
      rw [e] at ix
      exact lam ((Within.scope (x := a) (p := earlier D.key.level) ix).subst env)
        (lam (Uses.app.mpr ⟨wk A,fresh⟩) (wk (Uses.app.mpr ⟨wk C,fresh⟩)))
  cases Option.some.inj out
  refine Uses.app.mpr ⟨?_,hx⟩
  have sel := valid.1.2
  cases e : L.selector with
  | none => exact h
  | some i =>
    rw [e] at sel
    exact ⟨h,(Within.scope (x := i) (p := earlier B.key.level) sel).subst hs⟩

private theorem map (ok : receiverOK cat B = true) (lt : B.key.level.val < l)
    (res : Result d b k) (valid : resultOK cat B.key.level B.level B.intros res = true)
    (need : ∀ a, res.demand I.level = some a → a ∈ demands B)
    {s : Subst (d+k) (d+n)} {S R g x y : Term (d+n)}
    (hs : ∀ i, earlier B.key.level i = true → Uses (fun c : Fin d => c.val < l) (s i))
    (hS : Uses (fun c : Fin d => c.val < l) S)
    (hR : Uses (fun c : Fin d => c.val < l) R)
    (hg : Uses (fun c : Fin d => c.val < l) g)
    (hx : Uses (fun c : Fin d => c.val < l) x)
    (eq : action cat I.level res s S R g x = some y) :
    Uses (fun c : Fin d => c.val < l) y := by
  induction res generalizing n with
  | fixed => cases Option.some.inj eq; exact hx
  | direct i =>
    cases Option.some.inj eq
    exact Uses.app.mpr ⟨Uses.indexed i valid hg hs,hx⟩
  | layer L => exact layer ok lt valid (need _ rfl) hs hS hR hg hx eq
  | request q a rest ih =>
    rw [action] at eq
    obtain ⟨body,h,e⟩ := Option.bind_eq_some_iff.mp eq
    cases Option.some.inj e
    obtain ⟨ha,hr⟩ := Bool.and_eq_true_iff.mp valid
    exact lam ((Within.scope (x := a) (p := earlier B.key.level) ha).subst hs)
      (ih hr need (lift hs) (wk hS) (wk hR) (wk hg) (Uses.app.mpr ⟨wk hx,fresh⟩) h)

private theorem applyParams (ps : Parameters d k) {f : Term (d+n)} (hf : Uses p f)
    {s : Fin k → Term (d+n)} (hs : ∀ i, Uses p (s i)) : Uses p (ps.applyTo f s) := by
  induction ps with
  | nil => exact hf
  | snoc ps a ih => exact ⟨ih (fun i => hs i.succ),hs 0⟩

private theorem under {t : Term (d+k)} (h : Uses p t) :
    Uses (n := depth k b) p (underMethodIndex (d := d) b t) := by
  cases b
  · exact h
  · exact wk h

private theorem contract {m : Method d B.index.isSome (depth B.arity B.index.isSome)}
    (ok : receiverOK cat B = true) (lt : B.key.level.val < l) (li : I.key.level.val < l)
    (hm : m ∈ B.methods) (hi : I ∈ B.intros) {t} (ht : template cat B m.result I = some t)
    {ys : Args (d+n)} (hy : ∀ a ∈ ys, Uses (fun c : Fin d => c.val < l) a.2) (j : Nat) :
    Uses (fun c : Fin d => c.val < l) (introContract B j I t ys) := by
  let P := fun c : Fin d => c.val < l
  have ci : ∀ a ∈ currentIndex B ys, Uses P a.2 := by
    simp only [currentIndex]
    split
    · exact List.forall_mem_singleton.mpr (Uses.arg hy _)
    · simp
  let s := parameters (d := d) (depth B.arity B.index.isSome)
    (ys.take B.arity ++ currentIndex B ys)
  have he : ∀ i, earlier B.key.level i = true → Uses P (s i) := by
    apply params _ (fun _ h => Nat.lt_trans h lt)
    intro a ha
    exact (List.mem_append.mp ha).elim (fun h => hy a (List.mem_of_mem_take h)) (ci a)
  have hv := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 m hm
  refine map (I := I) ok lt m.result (Bool.and_eq_true_iff.mp hv).2 ?_ he (Uses.arg hy _)
    ?_ ?_ ?_ (template_action ht (r := s) (Subst.preserves_ofLocals _ _) rfl rfl j)
  · intro a ha
    exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr
      ⟨I,hi,List.mem_filterMap.mpr ⟨m,hm,ha⟩⟩)
  · apply Within.subst (p := allowed (n := depth B.arity B.index.isSome)
      (fun c : Fin d => c.val < B.key.level.val + 1))
    · apply under
      apply applyParams
      · exact Uses.decl.mpr (Nat.lt_succ_self _)
      · intro i
        simp only [Uses,Within,allowed,Slot.split_loc]
    · intro i h
      cases i using Slot.cases (d := d) (n := depth B.arity B.index.isSome) with
      | l i => exact he _ (by simp [earlier,Slot.split_loc])
      | g c =>
        rw [allowed,Slot.split_decl] at h
        rw [show s (Slot.decl c) = head c from Subst.preserves_ofLocals _ _ c]
        exact Uses.decl.mpr (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ h) lt)
  · exact Uses.args.mpr ⟨Uses.decl.mpr li,fun a h => hy a (List.mem_of_mem_take h)⟩
  · exact Uses.app.mpr ⟨Uses.args.mpr ⟨Uses.arg hy _,ci⟩,Uses.arg hy _⟩

end ArmScope

theorem introArm_scope {d : Nat} {ds : Library d} (ok : load ds = true)
    {B : Receiver d} (hb : Block.codata B ∈ ds)
    {p : Method d B.index.isSome (depth B.arity B.index.isSome) × Nat}
    (hp : p ∈ B.methods.zipIdx) {I : Intro d} (hi : I ∈ B.intros)
    {t} (ht : template (catalog ds) B p.1.result I = some t) :
    Within (allowed (d := d) (n := (introArm B p.2 I t).arity)
      (fun j => j.val < I.key.level.val + 1)) (introArm B p.2 I t).body := by
  have order := block_order (ordered ok) hb
  rw [Block.roles,List.map_cons] at order
  have lt : B.key.level.val < I.key.level.val :=
    (List.pairwise_cons.mp order).1 _ (List.mem_map.mpr
      ⟨(I.key, .intro B.id I.level),List.mem_append_right _ (.tail _
        (List.mem_map.mpr ⟨I,hi,rfl⟩)),rfl⟩)
  unfold introArm producerArm
  apply ArmScope.contract (receiver_formed ok hb).1 (Nat.lt_succ_of_lt lt)
    (Nat.lt_succ_self _) (List.fst_mem_of_mem_zipIdx hp) hi ht
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_drop ha)
  simp only [Uses,Within,allowed,Slot.split_loc]

end Linea.Core.Mixed
