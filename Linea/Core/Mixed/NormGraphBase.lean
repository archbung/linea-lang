import Linea.Core.Mixed.NormGraphNormal

/-! Interpret mixed types by a predicative graph. Atomic nodes request
smaller interpretations and justify their own coherence from agreement
on those requests. Products and universes use the same compiled program
as the atoms and the ordinary interpretation of marked results. -/
namespace Linea.Core.Mixed.Marked
variable {d n m k i j : Nat} {ds : Library d} {q : Grade}
  {a x t u : Term (d+n)} {b : Term (d+(n+1))}
  {P Q : Pred (d+n)} {r : Ren (d+n) (d+m)}

/-- Each atomic node may request interpretations in any local context. -/
abbrev Subgraph (d : Nat) := ∀ {m : Nat}, Term (d+m) → Pred (d+m) → Prop

/-- The requested interpretations must determine the atomic predicate up
to conversion. They are validated by smaller derivations in Graph.base. -/
structure Atoms (ds : Library d) where
  load : load ds = true
  atom : ∀ {n}, Term (d+n) → Pred (d+n) → Subgraph d → Prop
  cand : ∀ {n} {t : Term (d+n)} {P R}, atom t P R → Candidate (program ds) P
  unique : ∀ {n} {t : Term (d+n)} {P Q R S}, atom t P R → atom t Q S →
    (∀ {m} {a b : Term (d+m)} {U V}, R a U → S b V → Conv (program ds) a b → U = V) → P = Q
  conv : ∀ {n} {t u : Term (d+n)} {P R}, atom t P R → Conv (program ds) t u → atom u P R
  move : ∀ {n m} {t : Term (d+n)} {P R} {r : Ren (d+n) (d+m)}, atom t P R →
    LocalRen r → ∃ Q, atom (t.rename r) Q R ∧ ∀ x, P x → Q (x.rename r)
  apartU : ∀ {n i} {t : Term (d+n)} {P R}, atom t P R → Conv (program ds) t (.univ i) → False
  apartPi : ∀ {n q} {t a : Term (d+n)} {b : Term (d+(n+1))} {P R},
    atom t P R → Conv (program ds) t (.pi q a b) → False
  stuck : ∀ {n} {t : Term (d+n)}, Safe (program ds) t → Normal (program ds) t → ∃ P, atom t P (fun {_} _ _ => False)

variable {M : Atoms ds} {L K : Nat → Prop}

/-- Relate a type to a predicate on terms. L selects the allowed universe
levels and U supplies their predicates. G.cand proves the candidate laws. -/
inductive Graph (M : Atoms ds) (L : Nat → Prop) (U : ∀ i, L i → ∀ {n}, Pred (d+n)) :
    {n : Nat} → Term (d+n) → Pred (d+n) → Prop where
  | base {n : Nat} {t : Term (d+n)} {P : Pred (d+n)} {R : Subgraph d} :
      M.atom t P R →
      (∀ {m} {a : Term (d+m)} {Q}, R a Q → Graph M L U a Q) → Graph M L U t P
  | univ {n i : Nat} {t : Term (d+n)} : Conv (program ds) t (.univ i) → (h : L i) → Graph M L U t (U i h)
  | pi {n : Nat} {q : Grade} {t a : Term (d+n)} {b : Term (d+(n+1))} {D : Domain d n} {R : Codomain d n} :
      Conv (program ds) t (.pi q a b) →
      (∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → Graph M L U (a.rename r) (D r)) →
      (∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → ∀ x, D r x →
        Graph M L U ((b.rename (Ren.lift r)).instantiate x) (R r x)) →
      Graph M L U t (FunctionAt (program ds) q D R)

def Uni (M : Atoms ds) (i : Nat) : ∀ {n}, Pred (d+n) :=
  fun t => StronglyNormalizing (program ds) t ∧ ∃ P, Graph M (· < i) (fun j _ => Uni M j) t P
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

theorem G.conv (g : G M L t P) (e : Conv (program ds) t u) : G M L u P := by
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
    | univ f _ => cases (e.symm.trans f).univ_inj (disjoint M.load); rfl
    | pi f _ _ => exact (univPi (disjoint M.load) (e.symm.trans f)).elim
  | pi e _ _ di ci =>
    cases h with
    | base a _ => exact (M.apartPi a e).elim
    | univ f _ => exact (univPi (disjoint M.load) (f.symm.trans e)).elim
    | pi f dom cod =>
      obtain ⟨rfl,p,s⟩ := (e.symm.trans f).pi_inj (disjoint M.load)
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

theorem uniCandidate (M : Atoms ds) (i : Nat) : Candidate (program ds) (Uni M i (n := n)) := by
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
    have aux (y) (e : Step (program ds) x y) :
        StronglyNormalizing (program ds) y ∧ ∃ P, G M (· < i) y P := by
      have v := f y e
      rw [Uni] at v
      exact v
    refine ⟨Acc.intro _ (fun y e => (aux y e).1),?_⟩
    cases reductionCase (program ds) x with
    | done p =>
      obtain ⟨_,a⟩ := M.stuck h p
      exact ⟨_,.base a (fun z => z.elim)⟩
    | next y e =>
      obtain ⟨_,g⟩ := (aux y e).2
      exact ⟨_,G.conv g (.symm (.red e))⟩

theorem G.cand (g : G M L t P) : Candidate (program ds) P := by
  induction g with
  | base a _ _ => exact M.cand a
  | univ => exact uniCandidate M _
  | pi _ _ cod di ci =>
    refine functionCandidate di ci ?_
    intro m ρ hρ x y hx e
    exact G.unique (G.conv (cod ρ hρ x hx) ((Conv.refl _).instantiate (.red e)))
      (cod ρ hρ y ((di ρ hρ).down hx (.snoc .nil e)))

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

theorem Comp.sn (h : Comp M t a) : StronglyNormalizing (program ds) t := by
  obtain ⟨_,g,f⟩ := h
  exact (G.cand g).sn f

theorem Comp.conv (h : Comp M t a) (e : Conv (program ds) a x) : Comp M t x := by
  obtain ⟨_,g,f⟩ := h
  exact ⟨_,G.conv g e,f⟩

theorem enter (h : StronglyNormalizing (program ds) a) (g : G M (· < i) a P) :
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

theorem Comp.cand (h : Comp M a (.univ i)) : Candidate (program ds) (fun x => Comp M x a) :=
  G.cand h.graph

def dom (M : Atoms ds) (a : Term (d+n)) : Domain d n :=
  fun r x => Comp M x (a.rename r)
def cod (M : Atoms ds) (b : Term (d+(n+1))) : Codomain d n :=
  fun r x y => Comp M y ((b.rename (Ren.lift r)).instantiate x)

def PiFamily (M : Atoms ds) (a : Term (d+n)) (b : Term (d+(n+1))) (j : Nat) :=
  ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → ∀ x, dom M a r x →
    Comp M ((b.rename (Ren.lift r)).instantiate x) (.univ j)

theorem piGraph (ha : Comp M a (.univ i)) (hb : PiFamily M a b j) :
    G M (· < max i j) (.pi q a b) (FunctionAt (program ds) q (dom M a) (cod M b)) :=
  .pi (.refl _)
    (fun _ p => G.raise (Comp.graph (ha.move p)) (fun _ h => Nat.lt_of_lt_of_le h (Nat.le_max_left i j)))
    (fun r p x h => G.raise (hb r p x h).graph (fun _ k => Nat.lt_of_lt_of_le k (Nat.le_max_right i j)))

theorem piComp (ha : Comp M a (.univ i)) (hb : PiFamily M a b j) :
    Comp M t (.pi q a b) ↔ FunctionAt (program ds) q (dom M a) (cod M b) t :=
  Comp.read (G.raise (piGraph ha hb) (fun _ _ => trivial))

theorem snPi (q : Grade) (ha : StronglyNormalizing (program ds) a) (hb : StronglyNormalizing (program ds) b) :
    StronglyNormalizing (program ds) (.pi q a b) := by
  induction ha generalizing b with
  | intro a _ ih =>
    induction hb with
    | intro b smaller jh =>
      refine Acc.intro _ fun y s => ?_
      cases s with
      | root e => contradiction
      | piL e => exact ih _ e (.intro _ smaller)
      | piR e => exact jh _ e

theorem Comp.reflect (h : Comp M t a) : Top M a (fun x => Comp M x a) := by
  obtain ⟨P,g,_⟩ := h
  have eq : (fun x => Comp M x a) = P := funext fun _ => propext (Comp.read g)
  exact eq.symm ▸ g

theorem Comp.action (h : Comp M t (.pi q a b)) :
    FunctionAt (program ds) q (dom M a) (cod M b) t := by
  obtain ⟨_,g,v⟩ := h
  cases g with
  | base e _ => exact (M.apartPi e (.refl _)).elim
  | univ e _ => exact (univPi (disjoint M.load) e.symm).elim
  | pi e d c =>
    obtain ⟨rfl,u,w⟩ := e.pi_inj (disjoint M.load)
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
    (h : FunctionAt (program ds) q (dom M a) (cod M b) t) : Comp M t (.pi q a b) := by
  refine ⟨_,g,?_⟩
  cases g with
  | base e _ => exact (M.apartPi e (.refl _)).elim
  | univ e _ => exact (univPi (disjoint M.load) e.symm).elim
  | pi e d c =>
    obtain ⟨rfl,u,w⟩ := e.pi_inj (disjoint M.load)
    refine ⟨h.1,?_⟩
    intro k ρ p x hx
    have arg := (Comp.read (G.conv (d ρ p) (u.symm.rename p.fixed))).mpr hx
    exact (Comp.read (G.conv (c ρ p x hx)
      ((w.symm.rename p.fixed.lift).instantiate (.refl _)))).mp (h.2 ρ p x arg)

theorem Top.after (g : Top M (.pi q a b) P) (p : LocalRen r) (h : dom M a r y) :
    ∃ S, Top M ((b.rename (Ren.lift r)).instantiate y) S := by
  cases g with
  | base e _ => exact (M.apartPi e (.refl _)).elim
  | univ e _ => exact (univPi (disjoint M.load) e.symm).elim
  | pi e d c =>
    obtain ⟨rfl,u,w⟩ := e.pi_inj (disjoint M.load)
    have arg := (Comp.read (G.conv (d r p) (u.symm.rename p.fixed))).mp h
    exact ⟨_,G.conv (c r p y arg) ((w.symm.rename p.fixed.lift).instantiate (.refl _))⟩

theorem introAction (g : ∃ P, Top M (.pi q a b) P) (s : StronglyNormalizing (program ds) t)
    (k : ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → ∀ x, Comp M x (a.rename r) →
      (∃ P, Top M ((b.rename (Ren.lift r)).instantiate x) P) →
      Comp M (.app q (t.rename r) x) ((b.rename (Ren.lift r)).instantiate x)) :
    Comp M t (.pi q a b) := by
  obtain ⟨_,g⟩ := g
  exact introPi g ⟨s,fun r p x h => k r p x h (Top.after g p h)⟩

/-- Ordinary computability for the marked action. Forming a type
requires normalization of its syntax as well as an interpretation. -/
def actual (M : Atoms ds) : Ordinary (program ds) where
  Form A := StronglyNormalizing (program ds) A ∧ ∃ P, Top M A P
  Comp := Comp M
  sn h := h.1
  cand := by
    rintro n A ⟨_,P,g⟩
    have eq : (fun x => Comp M x A) = P := funext fun _ => propext (Comp.read g)
    rw [eq]
    exact G.cand g
  move := by
    rintro n m r A p ⟨h,_,g⟩
    obtain ⟨_,v,_⟩ := G.move g (fun _ => moveUni _) p
    exact ⟨p.sn h,_,v⟩
  rename p h := Comp.move h p
  conv h e := Comp.conv h e
  pi := by
    rintro n q A x B ⟨_,_,g⟩
    exact ⟨Comp.action, introPi g⟩

theorem Comp.form (h : Comp M a (.univ i)) : (actual M).Form a :=
  ⟨h.sn, _, G.raise h.graph (fun _ _ => trivial)⟩

end Linea.Core.Mixed.Marked
