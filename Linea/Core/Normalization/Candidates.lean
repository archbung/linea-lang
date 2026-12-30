import Linea.Core.Checker
import Linea.Core.Reducibility

/-! Why does typing imply termination? fundamental proves computability
under substitutions. realize supplies the identity case for normalizeBoth. -/
namespace Linea.Core.Reducibility.Computability
variable {d n m k i j : Nat} {ds : Library d} {q : Grade}
  {a x t u : Term (d+n)} {b : Term (d+(n+1))}
  {P Q : Pred (d+n)} {r : Ren (d+n) (d+m)}

/-- Each atomic node may request interpretations in any local context. -/
abbrev Subgraph (d : Nat) := ∀ {m : Nat}, Term (d+m) → Pred (d+m) → Prop

/-- The requested interpretations must determine the atomic predicate up
to conversion. They are validated by smaller derivations in Graph.base. -/
structure Atoms (ds : Library d) where
  load : ds.load = true
  atom : ∀ {n}, Term (d+n) → Pred (d+n) → Subgraph d → Prop
  cand : ∀ {n} {t : Term (d+n)} {P R}, atom t P R → Candidate ds P
  unique : ∀ {n} {t : Term (d+n)} {P Q R S}, atom t P R → atom t Q S →
    (∀ {m} {a b : Term (d+m)} {U V}, R a U → S b V → Conv ds a b → U = V) → P = Q
  conv : ∀ {n} {t u : Term (d+n)} {P R}, atom t P R → Conv ds t u → atom u P R
  move : ∀ {n m} {t : Term (d+n)} {P R} {r : Ren (d+n) (d+m)}, atom t P R →
    LocalRen r → ∃ Q, atom (t.rename r) Q R ∧ ∀ x, P x → Q (x.rename r)
  apartU : ∀ {n i} {t : Term (d+n)} {P R}, atom t P R → Conv ds t (.univ i) → False
  apartPi : ∀ {n q} {t a : Term (d+n)} {b : Term (d+(n+1))} {P R},
    atom t P R → Conv ds t (.pi q a b) → False
  stuck : ∀ {n} {t : Term (d+n)}, Safe ds t → Normal ds t → ∃ P, atom t P (fun {_} _ _ => False)

variable {M : Atoms ds} {L K : Nat → Prop}

/-- Relate a type to a predicate on terms. L selects the allowed universe
levels and U supplies their predicates. G.cand proves the candidate laws. -/
inductive Graph (M : Atoms ds) (L : Nat → Prop) (U : ∀ i, L i → ∀ {n}, Pred (d+n)) :
    {n : Nat} → Term (d+n) → Pred (d+n) → Prop where
  | base {n : Nat} {t : Term (d+n)} {P : Pred (d+n)} {R : Subgraph d} :
      M.atom t P R →
      (∀ {m} {a : Term (d+m)} {Q}, R a Q → Graph M L U a Q) → Graph M L U t P
  | univ {n i : Nat} {t : Term (d+n)} : Conv ds t (.univ i) → (h : L i) → Graph M L U t (U i h)
  | pi {n : Nat} {q : Grade} {t a : Term (d+n)} {b : Term (d+(n+1))} {D : Domain d n} {R : Codomain d n} :
      Conv ds t (.pi q a b) →
      (∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → Graph M L U (a.rename r) (D r)) →
      (∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → ∀ x, D r x →
        Graph M L U ((b.rename (Ren.lift r)).instantiate x) (R r x)) →
      Graph M L U t (FunctionAt ds q D R)

def Uni (M : Atoms ds) (i : Nat) : ∀ {n}, Pred (d+n) :=
  fun t => StronglyNormalizing ds t ∧ ∃ P, Graph M (· < i) (fun j _ => Uni M j) t P
termination_by i
abbrev G (M : Atoms ds) (L : Nat → Prop) {n} := @Graph d ds M L (fun j _ => Uni M j) n
abbrev Top (M : Atoms ds) {n} := @G d ds M (fun _ => True) n

/-- The type has an interpretation containing the term. Comp.sn extracts
termination, while the function case also controls application. -/
def Comp (M : Atoms ds) (t a : Term (d+n)) := ∃ P, Top M a P ∧ P t

theorem G.baseOf {R : Subgraph d} (atom : M.atom t P R)
    (children : ∀ {m} {a : Term (d+m)} {Q}, R a Q → G M L a Q) : G M L t P :=
  .base atom children

theorem G.raise (g : G M L t P) (h : ∀ i, L i → K i) : G M K t P := by
  induction g with
  | base a _ ih => exact .base a ih
  | univ e l => exact .univ e (h _ l)
  | pi e _ _ dom cod => exact .pi e dom cod

theorem G.conv (g : G M L t P) (e : Conv ds t u) : G M L u P := by
  cases g with
  | base a sub => exact .base (M.conv a e) sub
  | univ f l => exact .univ (e.symm.trans f) l
  | pi f dom cod => exact .pi (e.symm.trans f) dom cod

theorem G.unique (g : G M L t P) (h : G M L t Q) : P = Q := by
  induction g with
  | base a _ ih =>
    cases h with
    | base b sub => exact M.unique a b fun u v e => ih u (G.conv (sub v) e.symm)
    | univ e _ => exact (M.apartU a e).elim
    | pi e _ _ => exact (M.apartPi a e).elim
  | univ e _ =>
    cases h with
    | base a _ => exact (M.apartU a e).elim
    | univ f _ => cases (e.symm.trans f).univ_inj M.load; rfl
    | pi f _ _ => exact ((e.symm.trans f).univ_pi M.load).elim
  | pi e _ _ di ci =>
    cases h with
    | base a _ => exact (M.apartPi a e).elim
    | univ f _ => exact ((f.symm.trans e).univ_pi M.load).elim
    | pi f dom cod =>
      obtain ⟨rfl,p,s⟩ := (e.symm.trans f).pi_inj M.load
      funext z
      apply propext
      unfold FunctionAt
      refine and_congr_right fun _ => forall_congr' fun m => forall_congr' fun ρ =>
        imp_congr_right fun hρ => forall_congr' fun x => ?_
      have hd := di ρ hρ (G.conv (dom ρ hρ) (p.symm.rename hρ.fixed))
      simp only [← hd]
      refine imp_congr_right fun hx => ?_
      rw [ci ρ hρ x hx (G.conv (cod ρ hρ x (hd ▸ hx))
        ((s.symm.rename hρ.fixed.lift).instantiate (.refl _)))]

theorem uniCandidate (M : Atoms ds) (i : Nat) : Candidate ds (Uni M i (n := n)) := by
  constructor
  · intro x h
    rw [Uni] at h
    exact h.1
  · intro x y h p
    rw [Uni] at h ⊢
    obtain ⟨s,_,g⟩ := h
    exact ⟨snCandidate.down s p,_,G.conv g p.conv⟩
  · intro x h f
    rw [Uni]
    have aux (y) (e : Step ds x y) :
        StronglyNormalizing ds y ∧ ∃ P, G M (· < i) y P := by
      have v := f y e
      rw [Uni] at v
      exact v
    refine ⟨Acc.intro _ (fun y e => (aux y e).1),?_⟩
    cases Checker.pick ds x with
    | done p =>
      obtain ⟨_,a⟩ := M.stuck h p
      exact ⟨_,.base a (fun z => z.elim)⟩
    | next y e =>
      obtain ⟨_,g⟩ := (aux y e).2
      exact ⟨_,G.conv g (.symm (.red e))⟩

theorem G.cand (g : G M L t P) : Candidate ds P := by
  induction g with
  | base a _ _ => exact M.cand a
  | univ => exact uniCandidate M _
  | pi _ _ cod di ci =>
    refine functionCandidate di ci ?_
    intro m ρ hρ x y hx e
    exact G.unique (G.conv (cod ρ hρ x hx) ((Conv.refl _).instantiate (.red e)))
      (cod ρ hρ y ((di ρ hρ).down hx (.snoc .nil e)))

theorem compose {s : Ren (d+m) (d+k)} (p : LocalRen r) (h : LocalRen s) :
    LocalRen (fun i => s (r i)) := by
  refine ⟨fun i => (congrArg s (p.fixed i)).trans (h.fixed i),?_⟩
  intro i
  obtain ⟨j,e⟩ := p.loc i
  obtain ⟨l,f⟩ := h.loc j
  exact ⟨l,(congrArg s e).trans f⟩

theorem G.move (g : G M L t P)
    (low : ∀ {n m i} {x : Term (d+n)} {r : Ren (d+n) (d+m)},
      L i → Uni M i x → LocalRen r → Uni M i (x.rename r))
    (p : LocalRen r) : ∃ Q, G M L (t.rename r) Q ∧ ∀ x, P x → Q (x.rename r) := by
  cases g with
  | base a sub =>
    obtain ⟨_,h,f⟩ := M.move a p
    exact ⟨_,.base h sub,f⟩
  | univ e l => exact ⟨_,.univ (e.rename p.fixed) l,fun _ h => low l h p⟩
  | @pi n q t a b D R e dom cod =>
    refine ⟨_,.pi (D := fun ρ => D (fun i => ρ (r i))) (R := fun ρ => R (fun i => ρ (r i)))
      (e.rename p.fixed) ?_ ?_,fun x h => ⟨p.sn h.1,?_⟩⟩
    · intro k ρ hρ
      rw [Term.rename_rename]
      exact dom _ (compose p hρ)
    · intro k ρ hρ z hz
      rw [Term.rename_rename,← Ren.lift_comp]
      exact cod _ (compose p hρ) z hz
    · intro k ρ hρ z hz
      rw [Term.rename_rename]
      exact h.2 _ (compose p hρ) z hz

theorem moveUni (i : Nat) {n m} {t : Term (d+n)} {r : Ren (d+n) (d+m)} (h : Uni M i t) (p : LocalRen r) : Uni M i (t.rename r) := by
  rw [Uni] at h ⊢
  obtain ⟨s,_,g⟩ := h
  obtain ⟨_,v,_⟩ := G.move g (fun {_ _ j _ _} _ h τ => moveUni j h τ) p
  exact ⟨p.sn s,_,v⟩
termination_by i

theorem Comp.move (h : Comp M t a) (p : LocalRen r) : Comp M (t.rename r) (a.rename r) := by
  obtain ⟨_,g,f⟩ := h
  obtain ⟨_,v,k⟩ := G.move g (fun _ => moveUni _) p
  exact ⟨_,v,k _ f⟩

theorem Comp.read (g : Top M a P) : Comp M t a ↔ P t := by
  constructor
  · rintro ⟨_,h,f⟩
    cases G.unique g h
    exact f
  · exact fun f => ⟨_,g,f⟩

theorem Comp.sn (h : Comp M t a) : StronglyNormalizing ds t := by
  obtain ⟨_,g,f⟩ := h
  exact (G.cand g).sn f

theorem Comp.conv (h : Comp M t a) (e : Conv ds a x) : Comp M t x := by
  obtain ⟨_,g,f⟩ := h
  exact ⟨_,G.conv g e,f⟩

theorem enter (h : StronglyNormalizing ds a) (g : G M (· < i) a P) :
    Comp M a (.univ i) := by
  refine ⟨_,.univ (.refl _) trivial,?_⟩
  change Uni M i a
  rw [Uni]
  exact ⟨h,_,g⟩

theorem Comp.graph (h : Comp M a (.univ i)) : G M (· < i) a (fun x => Comp M x a) := by
  have u := (Comp.read (.univ (.refl _) trivial)).mp h
  change Uni M i a at u
  rw [Uni] at u
  obtain ⟨_,P,g⟩ := u
  have top : Top M a P := G.raise g (fun _ _ => trivial)
  have eq : (fun x => Comp M x a) = P := funext fun _ => propext (Comp.read top)
  exact eq.symm ▸ g

theorem Comp.cand (h : Comp M a (.univ i)) : Candidate ds (fun x => Comp M x a) :=
  G.cand h.graph

def dom (M : Atoms ds) (a : Term (d+n)) : Domain d n :=
  fun r x => Comp M x (a.rename r)
def cod (M : Atoms ds) (b : Term (d+(n+1))) : Codomain d n :=
  fun r x y => Comp M y ((b.rename (Ren.lift r)).instantiate x)

def FamilyAt (M : Atoms ds) (a : Term (d+n)) (b : Term (d+(n+1))) (j : Nat) :=
  ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → ∀ x, dom M a r x →
    Comp M ((b.rename (Ren.lift r)).instantiate x) (.univ j)

theorem piGraph (ha : Comp M a (.univ i)) (hb : FamilyAt M a b j) :
    G M (· < max i j) (.pi q a b) (FunctionAt ds q (dom M a) (cod M b)) :=
  .pi (.refl _)
    (fun _ p => G.raise (Comp.graph (ha.move p)) (fun _ h => Nat.lt_of_lt_of_le h (Nat.le_max_left i j)))
    (fun r p x h => G.raise (hb r p x h).graph (fun _ k => Nat.lt_of_lt_of_le k (Nat.le_max_right i j)))

theorem piComp (ha : Comp M a (.univ i)) (hb : FamilyAt M a b j) :
    Comp M t (.pi q a b) ↔ FunctionAt ds q (dom M a) (cod M b) t :=
  Comp.read (G.raise (piGraph ha hb) (fun _ _ => trivial))

theorem snPi (q : Grade) (ha : StronglyNormalizing ds a) (hb : StronglyNormalizing ds b) :
    StronglyNormalizing ds (.pi q a b) := by
  induction ha generalizing b with
  | intro a _ ih =>
    induction hb with
    | intro b smaller jh =>
      refine Acc.intro _ fun y s => ?_
      cases s with
      | root e => contradiction
      | piL e => exact ih _ e (.intro _ smaller)
      | piR e => exact jh _ e

/-- A substitution fixes the declarations and gives each variable a
computable image at its substituted type. -/
structure Real (M : Atoms ds) (Γ : Context (d+n)) (s : Subst (d+n) (d+m)) : Prop where
  fixed : Fixed s
  images : ∀ i, Comp M (s i) ((Γ i).subst s)

/-- Computability after every such substitution, including under binders. -/
def Sem (M : Atoms ds) (Γ : Context (d+n)) (t a : Term (d+n)) :=
  ∀ {m} {s : Subst (d+n) (d+m)}, Real M Γ s → Comp M (t.subst s) (a.subst s)

variable {Γ : Context (d+n)} {s : Subst (d+n) (d+m)} {y : Term (d+m)}

theorem Real.push (h : Real M Γ s) (v : Comp M y (a.subst s)) :
    Real M (n := n+1) (Context.push Γ a) (Fin.cases y s) := by
  constructor
  · intro c
    rw [Slot.decl_succ]
    exact h.fixed c
  · have e (x : Term (d+n)) : x.weaken.subst (Fin.cases y s) = x.subst s := by
      rw [Term.weaken,Term.subst_rename]
      rfl
    intro i
    cases i using Fin.cases with
    | zero =>
      change Comp M y (a.weaken.subst (Fin.cases y s))
      rw [e]
      exact v
    | succ i =>
      change Comp M (s i) ((Γ i).weaken.subst (Fin.cases y s))
      rw [e]
      exact h.images i

theorem Real.shift {ρ : Ren (d+m) (d+k)} (h : Real M Γ s) (p : LocalRen ρ) :
    Real M Γ (fun i => (s i).rename ρ) := by
  constructor
  · intro c
    exact (congrArg (Term.rename ρ) (h.fixed c)).trans (congrArg Term.var (p.fixed _))
  · intro i
    rw [← Term.rename_subst]
    exact (h.images i).move p

theorem Real.lift (h : Real M Γ s) (v : Comp M (a.subst s) (.univ i)) :
    Real M (n := n+1) (m := m+1) (Context.push Γ a) (Subst.lift s) := by
  refine ⟨h.fixed.lift,?_⟩
  intro j
  cases j using Fin.cases with
  | zero =>
    simp only [Context.push,Slot.cons_zero,Term.subst_weaken]
    exact (Comp.cand (v.move LocalRen.weaken)).loc (0 : Fin (m+1))
  | succ j =>
    simp only [Context.push,Slot.cons_succ,Term.subst_weaken]
    exact (h.images j).move LocalRen.weaken

theorem Sem.family (f : Sem M (n := n+1) (Context.push Γ a) b (.univ j))
    (h : Real M Γ s) : FamilyAt M (a.subst s) (b.subst (Subst.lift s)) j := by
  intro k ρ p z hz
  unfold dom at hz
  rw [Term.rename_subst] at hz
  rw [Term.rename_subst,← Subst.lift_rename,Term.instantiate_lift]
  exact f ((h.shift p).push hz)

/-- Induct on typing with an arbitrary computable substitution. The lambda
case needs both a fresh variable under the binder and an actual computable
argument after renaming. Termination alone gives no application rule. -/
theorem fundamental (M : Atoms ds) (h : Typed ds Γ t a) : Sem M Γ t a := by
  induction h with
  | var => intro m s v; exact v.images _
  | conv _ _ e f _ =>
    intro m s v
    exact (f v).conv (e.subst v.fixed)
  | univ =>
    intro m s v
    refine enter (Acc.intro _ ?_) (.univ (.refl _) (by exact Nat.lt_succ_self _))
    intro y e
    cases e with | root k => contradiction
  | pi _ _ f g =>
    intro m s v
    exact enter (snPi _ (f v).sn (g (v.lift (f v))).sn) (piGraph (f v) (g.family v))
  | lam _ _ _ domainIH familyIH bodyIH =>
    intro m s env
    have domain := domainIH env
    have family : FamilyAt M _ _ _ := familyIH.family env
    have openBody := bodyIH (env.lift domain)
    refine (piComp domain family).mpr ⟨snLam _ domain.sn openBody.sn, ?_⟩
    intro k ρ shift arg computable
    have target := (family ρ shift arg computable).cand
    refine target.beta (shift.sn domain.sn) (shift.lift.sn openBody.sn) (Comp.sn computable) ?_
    unfold dom at computable
    rw [Term.rename_subst] at computable
    have appliedBody := bodyIH ((env.shift shift).push computable)
    simp only [Term.rename_subst, ← Subst.lift_rename, Term.instantiate_lift]
    exact appliedBody
  | app _ _ _ _ domainIH familyIH functionIH argumentIH =>
    intro m s env
    rw [Term.subst_instantiate]
    have action := (piComp (domainIH env) (familyIH.family env)).mp (functionIH env)
    have arg := argumentIH env
    have result := FunctionAt.apply _ action (x := _) (by
      unfold dom
      rw [Term.rename_id]
      exact arg)
    simp only [cod,Ren.lift_id,Term.rename_id] at result
    exact result

def Declarations (M : Atoms ds) :=
  ∀ i : Fin d, Comp M (n := 0) (.var i) (ds.types i)

/-- Start with computable declarations and lift the identity substitution
once per valid local. This lets normalizeBoth recover the original terms. -/
theorem realize {l : Locals d n} (decl : Declarations M) (v : Checker.Valid ds l) :
    Real M (n := n) (m := n) (l.context ds.signature) Term.var := by
  induction l with
  | empty =>
    refine ⟨Subst.preserves_id,fun i => ?_⟩
    rw [Term.subst_var]
    exact decl i
  | push l a ih =>
    obtain ⟨validPrefix,_,domainTyped⟩ := v
    have prefixRealizes := ih validPrefix
    have domainComputable := fundamental M domainTyped prefixRealizes
    have extended := prefixRealizes.lift domainComputable
    rw [Subst.lift_var] at extended
    exact extended

theorem normalizeBoth {l : Locals d n} (decl : Declarations M)
    (v : Checker.Valid ds l) (h : Checker.Typing ds l t a) :
    StronglyNormalizing ds t ∧ StronglyNormalizing ds a := by
  have identityRealizes := realize decl v
  obtain ⟨_, typeIsTyped⟩ := h.regular (Locals.Valid.formed v M.load)
  have termTerminates := (fundamental M h identityRealizes).sn
  have typeTerminates := (fundamental M typeIsTyped identityRealizes).sn
  simpa only [Term.subst_var] using And.intro termTerminates typeTerminates

theorem typedSN (decl : Declarations M) : Checker.TypedSN ds :=
  fun v h => (normalizeBoth decl v h).1

theorem Comp.reflect (h : Comp M t a) : Top M a (fun x => Comp M x a) := by
  obtain ⟨P,g,_⟩ := h
  have eq : (fun x => Comp M x a) = P := funext fun _ => propext (Comp.read g)
  exact eq.symm ▸ g

theorem Comp.action (h : Comp M t (.pi q a b)) :
    FunctionAt ds q (dom M a) (cod M b) t := by
  obtain ⟨_,g,v⟩ := h
  cases g with
  | base e _ => exact (M.apartPi e (.refl _)).elim
  | univ e _ => exact (e.symm.univ_pi M.load).elim
  | pi e d c =>
    obtain ⟨rfl,u,w⟩ := e.pi_inj M.load
    refine ⟨v.1,?_⟩
    intro k ρ p x h
    have arg := (Comp.read (G.conv (d ρ p) (u.symm.rename p.fixed))).mp h
    exact (Comp.read (G.conv (c ρ p x arg)
      ((w.symm.rename p.fixed.lift).instantiate (.refl _)))).mpr (v.2 ρ p x arg)

theorem Comp.apply (h : Comp M t (.pi q a b)) (hx : Comp M x a) :
    Comp M (.app q t x) (b.instantiate x) := by
  have w := FunctionAt.apply _ h.action (x := x) (by
    unfold dom
    rw [Term.rename_id]
    exact hx)
  simpa only [cod,Ren.lift_id,Term.rename_id] using w

/-- A graph for the product suffices to introduce it, even when the
universe levels of its components are not known. -/
theorem introPi (g : Top M (.pi q a b) P)
    (h : FunctionAt ds q (dom M a) (cod M b) t) : Comp M t (.pi q a b) := by
  refine ⟨_,g,?_⟩
  cases g with
  | base e _ => exact (M.apartPi e (.refl _)).elim
  | univ e _ => exact (e.symm.univ_pi M.load).elim
  | pi e d c =>
    obtain ⟨rfl,u,w⟩ := e.pi_inj M.load
    refine ⟨h.1,?_⟩
    intro k ρ p x hx
    have arg := (Comp.read (G.conv (d ρ p) (u.symm.rename p.fixed))).mpr hx
    exact (Comp.read (G.conv (c ρ p x hx)
      ((w.symm.rename p.fixed.lift).instantiate (.refl _)))).mp (h.2 ρ p x arg)

theorem Top.after (g : Top M (.pi q a b) P) (p : LocalRen r) (h : dom M a r y) :
    ∃ S, Top M ((b.rename (Ren.lift r)).instantiate y) S := by
  cases g with
  | base e _ => exact (M.apartPi e (.refl _)).elim
  | univ e _ => exact (e.symm.univ_pi M.load).elim
  | pi e d c =>
    obtain ⟨rfl,u,w⟩ := e.pi_inj M.load
    have arg := (Comp.read (G.conv (d r p) (u.symm.rename p.fixed))).mp h
    exact ⟨_,G.conv (c r p y arg) ((w.symm.rename p.fixed.lift).instantiate (.refl _))⟩

def Restricted (M : Atoms ds) (Γ : Context (d+n)) (s : Subst (d+n) (d+m))
    (p : Fin (d+n) → Bool) := ∀ i, p i = true → Comp M (s i) ((Γ i).subst s)

variable {p : Fin (d+n) → Bool}

theorem Restricted.push (h : Restricted M Γ s p) (v : Comp M y (a.subst s)) :
    Restricted M (n := n+1) (Context.push Γ a) (Fin.cases y s) (Slot.cons true p) := by
  have e (x : Term (d+n)) : x.weaken.subst (Fin.cases y s) = x.subst s := by
    rw [Term.weaken,Term.subst_rename]
    rfl
  intro i h'
  cases i using Fin.cases with
  | zero =>
    change Comp M y (a.weaken.subst (Fin.cases y s))
    rw [e]
    exact v
  | succ i =>
    change Comp M (s i) ((Γ i).weaken.subst (Fin.cases y s))
    rw [e]
    exact h i h'

theorem Restricted.shift {ρ : Ren (d+m) (d+k)} (h : Restricted M Γ s p) (u : LocalRen ρ) :
    Restricted M Γ (fun i => (s i).rename ρ) p := by
  intro i e
  rw [← Term.rename_subst]
  exact (h i e).move u

theorem Restricted.lift (h : Restricted M Γ s p) (v : Comp M (a.subst s) (.univ i)) :
    Restricted M (n := n+1) (m := m+1) (Context.push Γ a) (Subst.lift s)
      (Slot.cons true p) := by
  intro j e
  cases j using Fin.cases with
  | zero =>
    simp only [Context.push,Slot.cons_zero,Term.subst_weaken]
    exact (Comp.cand (v.move LocalRen.weaken)).loc (0 : Fin (m+1))
  | succ j =>
    simp only [Context.push,Slot.cons_succ,Term.subst_weaken]
    exact (h j e).move LocalRen.weaken

/-- Literal inference requires no conversion case, so only the images
actually mentioned in the input need to be computable. -/
theorem literal (h : Literal.Derives d Γ t a)
    (e : Literal.inScope p t = true) (v : Restricted M Γ s p) :
    Comp M (t.subst s) (a.subst s) := by
  induction h generalizing m with
  | var => exact v _ e
  | univ =>
    refine enter (Acc.intro _ ?_) (.univ (.refl _) (by exact Nat.lt_succ_self _))
    intro y r
    cases r with | root k => contradiction
  | pi _ _ f g =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp e
    have A := f ha v
    refine enter (snPi _ A.sn (g hb (v.lift A)).sn) (piGraph A ?_)
    intro k ρ r z hz
    unfold dom at hz
    rw [Term.rename_subst] at hz
    rw [Term.rename_subst,← Subst.lift_rename,Term.instantiate_lift]
    exact g hb ((v.shift r).push hz)
  | @lam n Γ a t b i q _ _ f g =>
    obtain ⟨ha,ht⟩ := Bool.and_eq_true_iff.mp e
    have A := f ha v
    have T := g ht (v.lift A)
    have body {k} (ρ : Ren (d+m) (d+k)) (r : LocalRen ρ) (z)
        (hz : dom M (a.subst s) ρ z) :
        Comp M (((t.subst s.lift).rename ρ.lift).instantiate z)
          (((b.subst s.lift).rename ρ.lift).instantiate z) := by
      unfold dom at hz
      rw [Term.rename_subst] at hz
      simp only [Term.rename_subst,← Subst.lift_rename,Term.instantiate_lift]
      exact g ht ((v.shift r).push hz)
    refine ⟨_,.pi (D := dom M (a.subst s)) (R := cod M (b.subst s.lift)) (.refl _)
      (fun _ r => G.raise (Comp.graph (A.move r)) (fun _ _ => trivial)) (fun ρ r z hz => (body ρ r z hz).reflect),
      snLam _ A.sn T.sn,?_⟩
    intro k ρ r z hz
    have w := body ρ r z hz
    exact (G.cand w.reflect).beta (r.sn A.sn) (r.lift.sn T.sn) (Comp.sn hz) w
  | app _ _ f g =>
    obtain ⟨hf,hx⟩ := Bool.and_eq_true_iff.mp e
    rw [Term.subst_instantiate]
    exact Comp.apply (f hf v) (g hx v)

/-- Establish each slot by its action at the interpreted generated type.
The interpreted type follows from loading and strictly earlier slots. -/
theorem declarationsByLevel (M : Atoms ds)
    (slot : ∀ i : Fin d, ∀ j, Comp M (n := 0) (ds.types i) (.univ j) →
      Comp M (n := 0) (.var i) (ds.types i)) : Declarations M := by
  suffices all : ∀ k, ∀ i : Fin d, i.rev.val < k →
      Comp M (n := 0) (.var i) (ds.types i) from fun i => all d i i.rev.isLt
  intro k
  induction k with
  | zero => exact fun _ lt => (Nat.not_lt_zero _ lt).elim
  | succ k ih =>
    intro i lt
    obtain ⟨ok, j, e⟩ := Library.sorted_entry M.load i
    have v : Restricted M (n := 0) (m := 0) ds.types Term.var (earlier i.rev) := by
      intro l p
      rw [Term.subst_var]
      exact ih l (Nat.lt_of_lt_of_le ((Library.earlier_slot i.rev l).mp p) (Nat.le_of_lt_succ lt))
    have h := literal (Literal.derives (d := d) (n := 0) e) ok v
    rw [Term.subst_var,Term.subst_var] at h
    exact slot i j h

open Dispatch

theorem introAction (g : ∃ P, Top M (.pi q a b) P) (s : StronglyNormalizing ds t)
    (k : ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → ∀ x, Comp M x (a.rename r) →
      (∃ P, Top M ((b.rename (Ren.lift r)).instantiate x) P) →
      Comp M (.app q (t.rename r) x) ((b.rename (Ren.lift r)).instantiate x)) :
    Comp M t (.pi q a b) := by
  obtain ⟨_,g⟩ := g
  exact introPi g ⟨s,fun r p x h => k r p x h (Top.after g p h)⟩

theorem normalVar (j : Fin (d+n)) : Normal ds (.var j) := by
  intro y e
  cases e with | root h => contradiction

theorem normalSN (h : Normal ds t) : StronglyNormalizing ds t :=
  .intro _ (fun _ e => (h e).elim)

end Linea.Core.Reducibility.Computability
