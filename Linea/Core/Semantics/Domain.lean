namespace Linea.Core.Semantics

/-! Graph values are sets of tokens. A continuous operation has finite
evidence for each output token. Universe codes describe predicates on
values, including dependent functions, pairs and equality guards. -/
namespace Domain

inductive Tag where
  | u (i : Nat) | pi | sig | eq | nat | bit | vec | pair | z | s | lit (b : Bool) | refl

inductive Token where
  | mark : Tag → Token
  | left : Token → Token
  | right : Token → Token
  | arrow : List Token → Token → Token

abbrev D := Token → Prop
abbrev Pred := D → Prop
def subD (s : List Token) (x : D) := ∀ t ∈ s, x t
def Open (P : Pred) := ∀ x, P x → ∃ s, subD s x ∧ ∀ y, subD s y → P y
def Cont (f : D → D) := ∀ t, Open fun x => f x t

def app (f a : D) : D := fun t => ∃ s, f (.arrow s t) ∧ subD s a
def lam (f : D → D) : D
  | .arrow s t => f (fun u => u ∈ s) t
  | _ => False

theorem beta {f : D → D} (h : Cont f) (x : D) : app (lam f) x = f x := by
  funext t
  apply propext
  constructor
  · rintro ⟨s,p,q⟩
    obtain ⟨_,i,k⟩ := h t (fun u => u ∈ s) p
    exact k _ (fun u v => q _ (i u v))
  · intro p
    obtain ⟨s,i,k⟩ := h t x p
    exact ⟨s,k _ (fun _ v => v),i⟩

theorem Open.const (p : Prop) : Open (fun _ => p) :=
  fun _ h => ⟨[],by simp [subD],fun _ _ => h⟩
theorem Open.both {P Q : Pred} (p : Open P) (q : Open Q) :
    Open (fun x => P x ∧ Q x) := by
  intro x h
  obtain ⟨s,i,k⟩ := p x h.1
  obtain ⟨t,j,l⟩ := q x h.2
  refine ⟨s ++ t,fun u m => ?_,fun y n => ⟨k y ?_,l y ?_⟩⟩
  · exact (List.mem_append.mp m).elim (i _) (j _)
  · exact fun v w => n v (List.mem_append_left _ w)
  · exact fun v w => n v (List.mem_append_right _ w)
theorem Open.ex {α : Type} {P : α → Pred} (p : ∀ a, Open (P a)) :
    Open (fun x => ∃ a, P a x) := by
  rintro x ⟨a,h⟩
  obtain ⟨s,i,k⟩ := p a x h
  exact ⟨s,i,fun y j => ⟨a,k y j⟩⟩

theorem Cont.id : Cont (fun x => x) :=
  fun t _ h => ⟨[t],by simpa [subD] using h,fun _ k => k t (by simp)⟩
theorem Cont.cst (x : D) : Cont (fun _ => x) := fun _ => .const _
theorem Cont.fin {f : D → D} (h : Cont f) (s : List Token) :
    Open (fun x => subD s (f x)) := by
  induction s with
  | nil => simpa [subD] using Open.const True
  | cons t s ih =>
    simpa [subD] using (h t).both ih
theorem Cont.ap {f g : D → D} (h : Cont f) (k : Cont g) :
    Cont (fun x => app (f x) (g x)) :=
  fun t => Open.ex (fun s => (h (.arrow s t)).both (k.fin s))
theorem Cont.abs {f : D → D → D} (h : ∀ y, Cont (fun x => f x y)) :
    Cont (fun x => lam (f x)) := by
  intro t
  cases t with
  | arrow s t => exact h (fun u => u ∈ s) t
  | _ => exact .const _

def node (k : Tag) (a b : D) : D
  | .mark i => k = i
  | .left t => a t
  | .right t => b t
  | _ => False
def L (w : D) : D := fun t => w (.left t)
def R (w : D) : D := fun t => w (.right t)
def emp : D := fun _ => False
def atom (k : Tag) := node k emp emp

theorem node_eq {k i : Tag} {a b c d : D} :
    node k a b = node i c d ↔ k = i ∧ a = c ∧ b = d := by
  constructor
  · intro e
    exact ⟨(congrFun e (.mark i)).mpr rfl,congrArg L e,congrArg R e⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

theorem Cont.mk {a b : D → D} (k : Tag) (p : Cont a) (q : Cont b) :
    Cont (fun x => node k (a x) (b x)) := by
  intro t
  cases t with
  | left u => exact p u
  | right u => exact q u
  | _ => exact .const _
theorem Cont.l {f : D → D} (p : Cont f) : Cont (fun x => L (f x)) :=
  fun t => p (.left t)
theorem Cont.r {f : D → D} (p : Cont f) : Cont (fun x => R (f x)) :=
  fun t => p (.right t)

def condD (k i : Tag) (w a b : D) : D :=
  fun t => (w (.mark k) ∧ a t) ∨ (w (.mark i) ∧ b t)
theorem Cont.cond {w a b : D → D} (k i : Tag)
    (p : Cont w) (q : Cont a) (r : Cont b) :
    Cont (fun x => condD k i (w x) (a x) (b x)) := by
  intro t x h
  rcases h with u | u
  · obtain ⟨s,j,l⟩ := ((p (.mark k)).both (q t)) x u
    exact ⟨s,j,fun _ m => .inl (l _ m)⟩
  · obtain ⟨s,j,l⟩ := ((p (.mark i)).both (r t)) x u
    exact ⟨s,j,fun _ m => .inr (l _ m)⟩

-- The fold recurs on the left child of each successor.
def diag (f : D → D) := lam (fun u => f (app u u))
def fixD (f : D → D) := app (diag f) (diag f)
def body (z : D) (d : D → D → D) (r w : D) :=
  condD .z .s w z (d w (app r (L w)))
def foldD (z : D) (d : D → D → D) :=
  app (fixD (fun r => lam (body z d r)))
def Bi (d : D → D → D) :=
  ∀ {w r : D → D}, Cont w → Cont r → Cont (fun x => d (w x) (r x))

theorem Cont.fold {z w : D → D} {d : D → D → D → D}
    (p : Cont z) (q : ∀ u v, Cont (fun x => d x u v)) (r : Cont w) :
    Cont (fun x => foldD (z x) (d x) (w x)) := by
  have h : Cont (fun x => diag (fun y => lam (body (z x) (d x) y))) :=
    .abs fun _ => .abs fun _ => .cond _ _ (.cst _) p (q _ _)
  exact (h.ap h).ap r

theorem fold_eq {z w : D} {d : D → D → D} (h : Bi d) :
    foldD z d w = condD .z .s w z (d w (foldD z d (L w))) := by
  let f := fun r => lam (body z d r)
  have e : fixD f = f (fixD f) :=
    beta (f := fun u => f (app u u))
      (.abs fun _ => .cond _ _ (.cst _) (.cst _) (h (.cst _) ((Cont.id.ap .id).ap (.cst _))))
      (diag f)
  refine (congrArg (fun u => app u w) e).trans ?_
  exact beta (f := body z d (fixD f))
    (.cond _ _ .id (.cst _) (h .id ((Cont.cst _).ap Cont.id.l))) w

theorem fold_z {z : D} {d : D → D → D} (h : Bi d) :
    foldD z d (atom .z) = z := by
  rw [fold_eq h]
  funext t
  simp [atom,condD,node]

theorem fold_s {z a b : D} {d : D → D → D} (h : Bi d) :
    foldD z d (node .s a b) = d (node .s a b) (foldD z d a) := by
  rw [fold_eq h]
  funext t
  simp [condD,node]
  rfl

abbrev Val (n : Nat) := Fin n → D
variable {n : Nat}
def push (e : Val n) (x : D) : Val (n+1) := Fin.cases x e
local infixl:70 " ▹ " => push
def cons (k h t : D) := node .s t (node .pair k h)

def Vary (e : D → Val n) := ∀ i, Cont (fun x => e x i)
theorem Vary.cst (e : Val n) : Vary (fun _ => e) := fun _ => .cst _
theorem Vary.more {e : D → Val n} {y : D → D} (h : Vary e) (g : Cont y) :
    Vary (fun x => e x ▹ y x) := by
  intro i
  cases i using Fin.cases with
  | zero => exact g
  | succ i => exact h i

inductive N : Pred where
  | zero : N (atom .z)
  | succ : N k → N (node .s k emp)
inductive V (P : Pred) : D → Pred where
  | nil : V P (atom .z) (atom .z)
  | consD : N k → P h → V P k t → V P (node .s k emp) (cons k h t)

def B (x : D) := ∃ b, x = atom (.lit b)
def I (x y t : D) := x = y ∧ t = atom .refl
def F (P : Pred) (C : D → Pred) (f : D) := ∀ x, P x → C x (app f x)
def S (P : Pred) (C : D → Pred) (w : D) :=
  ∃ x y, P x ∧ C x y ∧ w = node .pair x y

-- A semantic code determines a set. Products quantify over all domain
-- realizers, including those that cannot be named by a term.
inductive Graph (A : Nat → Prop) (U : ∀ i, A i → Pred) : D → Pred → Prop where
  | uni : t = atom (.u i) → (h : A i) → Graph A U t (U i h)
  | nat : t = atom .nat → Graph A U t N
  | bit : t = atom .bit → Graph A U t B
  | eqty : t = node .eq x y → Graph A U t (I x y)
  | vec : t = node .vec a k → Graph A U a P → Graph A U t (V P k)
  | pi {C : D → Pred} : t = node .pi a b → Graph A U a P →
      (∀ x, P x → Graph A U (app b x) (C x)) → Graph A U t (F P C)
  | sig {C : D → Pred} : t = node .sig a b → Graph A U a P →
      (∀ x, P x → Graph A U (app b x) (C x)) → Graph A U t (S P C)

def Uni (i : Nat) : Pred := fun a => ∃ P, Graph (· < i) (fun j _ => Uni j) a P
termination_by i
abbrev G (A : Nat → Prop) := Graph A (fun i _ => Uni i)
abbrev Top := G (fun _ => True)
variable {a b t x y : D} {P Q : Pred} {i j : Nat} {A M : Nat → Prop}

theorem raiseG (g : G A t P) (h : ∀ i, A i → M i) : G M t P := by
  induction g with
  | uni e l => exact .uni e (h _ l)
  | nat e => exact .nat e
  | bit e => exact .bit e
  | eqty e => exact .eqty e
  | vec e _ d => exact .vec e d
  | pi e _ _ d r => exact .pi e d r
  | sig e _ _ d r => exact .sig e d r

set_option maxHeartbeats 500000 in
theorem uniqueG (g : G A t P) (h : G A t Q) : P = Q := by
  induction g generalizing Q <;> subst_vars <;> cases h <;>
    simp only [atom,node_eq,reduceCtorEq,Tag.u.injEq,true_and,and_true,eq_self,false_and] at * <;>
    first | contradiction | rfl | subst_vars; rfl | skip

  case eqty.eqty e => rcases e with ⟨rfl,rfl⟩; rfl
  case vec.vec =>
    rename_i ih _ _ _ g' e
    rcases e with ⟨rfl,rfl⟩
    rw [ih g']
  case pi.pi =>
    rename_i ih jh _ _ _ _ g' f' e
    rcases e with ⟨rfl,rfl⟩
    cases ih g'
    funext t
    apply propext
    exact forall_congr' fun x => imp_congr_right fun v => by rw [jh x v (f' x v)]
  case sig.sig =>
    rename_i ih jh _ _ _ _ g' f' e
    rcases e with ⟨rfl,rfl⟩
    cases ih g'
    funext t
    apply propext
    exact exists_congr fun x => exists_congr fun y => and_congr_right fun v => by
      rw [jh x v (f' x v)]

def H (t a : D) := ∃ P, Top a P ∧ P t
abbrev dom (a : D) := fun x => H x a
abbrev fam (b : D) := fun x => dom (app b x)
theorem readG (g : G A a P) : H t a ↔ P t := by
  have d : Top a P := raiseG g (fun _ _ => trivial)
  constructor
  · rintro ⟨Q,e,h⟩
    cases uniqueG d e
    exact h
  · exact fun h => ⟨_,d,h⟩

theorem enter (g : G (· < i) a P) : H a (atom (.u i)) := by
  refine ⟨_,.uni rfl trivial,?_⟩
  change Uni i a
  rw [Uni]
  exact ⟨_,g⟩

theorem domG (g : G A a P) : G A a (dom a) := by
  have e : dom a = P := funext fun _ => propext (readG g)
  rw [e]; exact g

theorem H.graph (h : H a (atom (.u i))) : G (· < i) a (dom a) := by
  have u := (readG (A := fun _ => True) (.uni rfl trivial)).mp h
  change Uni i a at u
  rw [Uni] at u
  obtain ⟨_,g⟩ := u
  exact domG g

theorem natH : H t (atom .nat) ↔ N t := readG (A := fun _ => True) (.nat rfl)
theorem bitH : H t (atom .bit) ↔ B t := readG (A := fun _ => True) (.bit rfl)
theorem pathH : H t (node .eq x y) ↔ I x y t := readG (A := fun _ => True) (.eqty rfl)

theorem piG (h : H a (atom (.u i))) (k : ∀ x, H x a → H (app b x) (atom (.u j))) :
    G (· < max i j) (node .pi a b) (F (dom a) (fam b)) :=
  .pi rfl (raiseG h.graph (fun _ u => Nat.lt_of_lt_of_le u (Nat.le_max_left _ _)))
    (fun x d => raiseG (k x d).graph (fun _ u => Nat.lt_of_lt_of_le u (Nat.le_max_right _ _)))

theorem sigH (h : H (node .sig a b) (atom (.u i))) :
    H t (node .sig a b) ↔ S (dom a) (fam b) t := by
  have g := h.graph
  generalize dom _ = P at g
  cases g <;> simp only [atom,node_eq,reduceCtorEq,true_and,false_and] at * <;>
    try contradiction
  rename_i d f e
  rcases e with ⟨rfl,rfl⟩
  exact readG (.sig rfl (domG d) fun x v => domG (f x ((readG d).mp v)))

def numeral : Nat → D
  | 0 => atom .z
  | i+1 => node .s (numeral i) emp
theorem injectiveNum (p : numeral i = numeral j) : i = j := by
  induction i generalizing j <;> cases j <;>
    simp only [numeral,atom,node_eq,reduceCtorEq,false_and,eq_self,true_and,and_true] at p
  all_goals first | rfl | contradiction | exact congrArg Nat.succ (by apply_assumption; assumption)

theorem N.repr (h : N x) : ∃ i, x = numeral i := by
  induction h with
  | zero => exact ⟨0,rfl⟩
  | succ _ ih =>
    obtain ⟨i,rfl⟩ := ih
    exact ⟨i+1,rfl⟩

end Domain

end Linea.Core.Semantics
