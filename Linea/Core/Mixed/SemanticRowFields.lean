import Linea.Core.Mixed.SemanticRow
import Linea.Core.Mixed.OfferCodeBase

/-! Read each marked field against a family of predicates. A marked
value never enters the environment of a later predicate. Its replies,
in contrast, enter the local environment of its successor index. -/
namespace Linea.Core.Mixed.Real.Rows
open Semantics Domain Operations GraphBase GraphTypes

variable {d k n u x : Nat} {b r : Bool} {J S g : D} {Y Z : D → D}

def Good (b : Bool) (J i : D) := if b then H i J else i = atom .refl

def SortAt (b : Bool) (J : D) (level : Nat) :=
  if b then node .pi J (lam fun _ => atom (.u level)) else atom (.u level)

def ReplyH (J : D) (Y : D → D) {k} : Reply d b k → Val (d+k) → D → Prop
  | .direct j, e, t => Good b J (GraphCode.index j e) ∧ H t (Y (GraphCode.index j e))
  | .bind _ a rest, e, t => ∀ z, H z (den a e) → ReplyH J Y rest (push e z) (app t z)

def RowH (J : D) (Y : D → D) {k} : ResponseRow d r b k → Val (d+k) → D → D → Prop
  | .result j, e, i, p => i = GraphCode.index j e ∧ p = atom .refl
  | .field _ a rest, e, i, p =>
    ∃ z q, H z (den a e) ∧ RowH J Y rest (push e z) i q ∧ p = pair z q
  | .child _ j rest, e, i, p =>
    ∃ z q, ReplyH J Y j e z ∧ RowH J Y rest (push e emp) i q ∧ p = pair z q

theorem replyMeet {P : Nat → D → D}
    (meet : ∀ i, Good b J i → ∀ z, H z (Y i) ↔ ∀ m, H z (P m i))
    (p : Reply d b k) (e : Val (d+k)) (z : D) :
    ReplyH J Y p e z ↔ ∀ m, ReplyH J (P m) p e z := by
  induction p generalizing z with
  | direct j =>
    constructor
    · exact fun h m => ⟨h.1,(meet _ h.1 _).mp h.2 m⟩
    · exact fun h => ⟨(h 0).1,(meet _ (h 0).1 _).mpr fun m => (h m).2⟩
  | bind q a rest ih =>
    constructor
    · exact fun h m x hx => (ih _ _).mp (h x hx) m
    · exact fun h x hx => (ih _ _).mpr fun m => h m x hx

theorem rowMeet {P : Nat → D → D}
    (meet : ∀ i, Good b J i → ∀ z, H z (Y i) ↔ ∀ m, H z (P m i))
    (row : ResponseRow d r b k) (e : Val (d+k)) (i p : D) :
    RowH J Y row e i p ↔ ∀ m, RowH J (P m) row e i p := by
  induction row generalizing p with
  | result j => exact ⟨fun h _ => h,fun h => h 0⟩
  | field q a rest ih =>
    constructor
    · rintro ⟨z,t,hz,ht,rfl⟩ m
      exact ⟨z,t,hz,(ih _ _).mp ht m,rfl⟩
    · intro h
      obtain ⟨z,t,hz,_,rfl⟩ := h 0
      refine ⟨z,t,hz,(ih _ _).mpr ?_,rfl⟩
      intro m
      obtain ⟨y,s,_,hs,eq⟩ := h m
      obtain ⟨_,rfl,rfl⟩ := node_eq.mp eq
      exact hs
  | child q a rest ih =>
    constructor
    · rintro ⟨z,t,hz,ht,rfl⟩ m
      exact ⟨z,t,(replyMeet meet _ _ _).mp hz m,(ih _ _).mp ht m,rfl⟩
    · intro h
      obtain ⟨z,t,_,_,rfl⟩ := h 0
      have each m : ReplyH J (P m) a e z ∧ RowH J (P m) rest (push e emp) i t := by
        obtain ⟨y,s,hy,hs,eq⟩ := h m
        obtain ⟨_,rfl,rfl⟩ := node_eq.mp eq
        exact ⟨hy,hs⟩
      exact ⟨z,t,(replyMeet meet _ _ _).mpr (fun m => (each m).1),
        (ih _ _).mpr (fun m => (each m).2),rfl⟩

def SmallAt (b : Bool) (J : D) (u : Nat) (Y : D → D) :=
  ∀ i, Good b J i → H (Y i) (atom (.u u))

def Sends (b : Bool) (J g : D) (Y Z : D → D) :=
  ∀ i, Good b J i → ∀ z, H z (Y i) → H (app (atArg b g i) z) (Z i)

/-- Only the marked slot must denote the supplied family. Earlier
marked fields can differ arbitrarily between the valuations. -/
structure Replace (x : Nat) (ok : Fin n → Bool) (e f : Val n)
    (b : Bool) (J : D) (Y : D → D) : Prop where
  agree : GraphStable.Agree (fun i => ok i = true) e f
  slot : ∀ i : Fin n, i.val = x → ∀ j, Good b J j → atArg b (f i) j = Y j

variable {ok : Fin (d+k) → Bool} {p : Fin (d+k) → Prop} {Γ : Context (d+k)}
  {e f : Val (d+k)}

theorem Replace.more (h : Replace x ok e f b J Y) (a c : D) (keep : Bool)
    (same : keep = true → a = c) :
    Replace (x+1) (Slot.cons keep ok) (push e a) (push f c) b J Y := by
  constructor
  · intro i hi
    cases i using Fin.cases with
    | zero => exact same hi
    | succ i => exact h.agree i hi
  · intro i hi
    cases i using Fin.cases with
    | zero => contradiction
    | succ i => exact h.slot i (Nat.succ.inj hi)

/-- Literal visibility intersects two supports. The data declaration
restricts global slots and the marking pass removes the carrier and
prior marked fields. The carrier type still identifies its index domain. -/
structure Scoped (x : Nat) (ok : Fin n → Bool) (p : Fin n → Prop)
    (Γ : Context n) (e : Val n) (b : Bool) (J : D) : Prop where
  visible : Visible Γ (fun i => p i ∧ ok i = true) e
  slot : ∀ i : Fin n, i.val = x → ∃ l, den (Γ i) e = SortAt b J l

theorem Scoped.more {a : Term (d+k)} (h : Scoped x ok p Γ e b J) (z : D)
    (keep : Bool) (hz : keep = true → H z (den a e)) :
    Scoped (x+1) (Slot.cons keep ok) (Slot.cons True p) (Context.push Γ a) (push e z) b J := by
  constructor
  · intro i hi
    cases i using Fin.cases with
    | zero =>
      rw [Context.push, Slot.cons_zero, Term.weaken, Operations.rename]
      exact hz hi.2
    | succ i =>
      rw [Context.push, Slot.cons_succ, Term.weaken, Operations.rename]
      exact h.visible i hi
  · intro i hi
    cases i using Fin.cases with
    | zero => contradiction
    | succ i =>
      rw [Context.push, Slot.cons_succ, Term.weaken, Operations.rename]
      exact h.slot i (Nat.succ.inj hi)

private theorem common {n} {p q : Fin n → Prop} {a : Term n} (h : Within p a)
    (j : Within q a) : Within (fun i => p i ∧ q i) a := by
  induction a with
  | var => exact ⟨h,j⟩
  | univ => trivial
  | app _ _ _ ih kh => exact ⟨ih h.1 j.1,kh h.2 j.2⟩
  | pi _ _ _ ih kh | lam _ _ _ ih kh =>
    refine ⟨ih h.1 j.1,?_⟩
    have eq : (fun i => Slot.cons True p i ∧ Slot.cons True q i) =
        Slot.cons True (fun i => p i ∧ q i) := by
      funext i
      cases i using Fin.cases
      · exact propext ⟨fun _ => trivial,fun _ => ⟨trivial,trivial⟩⟩
      · rfl
    rw [← eq]
    exact kh h.2 j.2

theorem raise {a : D} {l : Nat} (h : H a (atom (.u l))) (le : l ≤ u) :
    H a (atom (.u u)) := enter (raiseG h.graph fun _ lt => Nat.lt_of_lt_of_le lt le)

structure ReplyFacts (J : D) (Y : D → D) (e f : Val (d+k)) (a : Term (d+k))
    (j : Reply d b k) (u : Nat) : Prop where
  small : H (den a f) (atom (.u u))
  decode : ∀ z, H z (den a f) ↔ ReplyH J Y j e z
  act : ∀ {g Z}, Sends b J g Y Z → ∀ z, ReplyH J Y j e z →
    ReplyH J Z j e (MapGraph.reply j f g z)

theorem replyFacts {k x : Nat} {ok : Fin (d+k) → Bool} {p : Fin (d+k) → Prop}
    {Γ : Context (d+k)} {e f : Val (d+k)} {a : Term (d+k)} {j : Reply d b k} {l : Nat}
    (h : position b x ok a = some j)
    (ha : Literal.Derives d Γ a (.univ l)) (le : l ≤ u) (s : Within p a)
    (ctx : Scoped x ok p Γ e b J) (rep : Replace x ok e f b J Y) (hy : SmallAt b J u Y) :
    ReplyFacts J Y e f a j u := by
  cases a with
  | pi q a body =>
    rw [position] at h
    split at h <;> try contradiction
    rename_i fixed
    obtain ⟨tail,good,rfl⟩ := Option.map_eq_some_iff.mp h
    cases ha with
    | pi hd ht =>
      have eq := GraphStable.termEq (Within.scope fixed) rep.agree
      have dom := raise (literal hd (common s.1 (Within.scope fixed)) ctx.visible)
        (Nat.le_trans (Nat.le_max_left _ _) le)
      have ih (z : D) (hz : H z (den a e)) :=
        replyFacts (k := k+1) good ht (Nat.le_trans (Nat.le_max_right _ _) le)
          s.2 (ctx.more z true fun _ => hz) (rep.more z z true fun _ => rfl) hy
      have hu : H (den (.pi q a body) f) (atom (.u u)) := by
        rw [den, ← eq]
        apply enter
        refine .pi (C := fam (lam fun z => den body (push f z))) rfl dom.graph ?_
        intro z hz
        unfold fam
        rw [lamBeta]
        exact (ih z hz).small.graph
      refine ⟨hu,?_,?_⟩
      · intro z
        rw [piRead (a := a) (q := q) (b := body)
          (raiseG hu.graph fun _ _ => trivial), ReplyH, ← eq]
        exact forall_congr' fun t => imp_congr_right fun ht => (ih t ht).decode _
      · intro g Z hg z hz t ht
        rw [MapGraph.reply_apply]
        exact (ih t ht).act hg _ (hz t ht)
  | var i =>
    cases b <;> rw [position] at h <;> try contradiction
    split at h <;> try contradiction
    rename_i hi
    cases h
    have hv : Good false J (atom .refl) := rfl
    have eq : f i = Y (atom .refl) := rep.slot i (Nat.eq_of_beq_eq_true hi) _ hv
    refine ⟨by rw [den,eq]; exact hy _ hv,?_,?_⟩
    · intro z
      rw [den,eq]
      exact ⟨fun h => ⟨hv,h⟩,fun h => h.2⟩
    · exact fun hg _ hz => ⟨hv,hg _ hv _ hz.2⟩
  | app q a t =>
    rw [position.eq_def] at h
    split at h <;> try contradiction
    cases b <;> try contradiction
    dsimp only at h
    split at h <;> try contradiction
    rename_i eq
    obtain ⟨hi,hj⟩ := Bool.and_eq_true_iff.mp eq
    cases h
    rename_i shape
    cases shape
    rename_i i
    obtain ⟨_,hc⟩ := ctx.slot i (Nat.eq_of_beq_eq_true hi)
    generalize he : Term.univ l = A at ha
    cases ha with
    | app hf ht =>
      have hty := Option.some.inj hf.complete
      rw [hty] at hc
      have hv := literal ht (common s.2 (Within.scope hj)) ctx.visible
      rw [den, SortAt, ite_eq_left rfl] at hc
      rw [(node_eq.mp hc).2.1] at hv
      have eq := rep.slot i (Nat.eq_of_beq_eq_true hi) _ hv
      have same := GraphStable.termEq (Within.scope hj) rep.agree
      refine ⟨by rw [den,den,←same]; exact (congrArg (fun t => H t (atom (.u u))) eq).mpr (hy _ hv),?_,?_⟩
      · intro z
        rw [den,den,←same]
        change H z (atArg true (f i) _) ↔ _
        rw [eq]
        exact ⟨fun h => ⟨hv,h⟩,fun h => h.2⟩
      · intro g Z hg z hz
        rw [MapGraph.reply,MapGraph.direct,←same]
        exact ⟨hv,hg _ hv _ hz.2⟩
  | _ => rw [position] at h <;> intros <;> contradiction
termination_by sizeOf a

structure Facts (J : D) (Y : D → D) (e f : Val (d+k)) (xs : Fields d r k)
    (row : ResponseRow d r b k) (u : Nat) : Prop where
  small : GraphCode.Ordinary u xs f
  decode : ∀ C i t, GraphCode.Args C xs f i t ↔ RowH J Y row e i t
  act : ∀ {g Z}, Sends b J g Y Z → ∀ i t, RowH J Y row e i t →
    RowH J Z row e i (pack (MapGraph.fields row f g t))

theorem facts {xs : Fields d r k} {row : ResponseRow d r b k} {l : Nat} {a : Term (d+k)}
    (h : markFields b x ok xs = some row)
    (ha : Literal.Derives d Γ (xs.ctor a) (.univ l)) (le : l ≤ u) (s : xs.independent p)
    (ctx : Scoped x ok p Γ e b J) (rep : Replace x ok e f b J Y) (hy : SmallAt b J u Y) :
    Facts J Y e f xs row u := by
  induction xs generalizing x l with
  | child => contradiction
  | result j =>
    rw [markFields] at h
    split at h <;> try contradiction
    rename_i fixed
    cases h
    have eq : GraphCode.index j e = GraphCode.index j f := by
      cases j with
      | none => rfl
      | atTerm t =>
        exact GraphStable.termEq (Within.scope (p := ok) (x := t) fixed) rep.agree
    refine ⟨trivial,?_,fun _ _ _ ht => ⟨ht.1,rfl⟩⟩
    intro C i t
    rw [GraphCode.Args, RowH, eq]
  | field q t rest ih =>
    rw [Fields.ctor] at ha
    cases ha with
    | pi hd ht =>
      rw [markFields] at h
      have lt := Nat.le_trans (Nat.le_max_right _ _) le
      have ld := Nat.le_trans (Nat.le_max_left _ _) le
      split at h
      · rename_i fixed
        obtain ⟨tail,good,rfl⟩ := Option.map_eq_some_iff.mp h
        have eq := GraphStable.termEq (Within.scope fixed) rep.agree
        have hu := raise (literal hd (common s.1 (Within.scope fixed)) ctx.visible) ld
        have next (z : D) (hz : H z (den t e)) :=
          ih good ht lt s.2 (ctx.more z true fun _ => hz) (rep.more z z true fun _ => rfl)
        refine ⟨?_,?_,?_⟩
        · rw [GraphCode.Ordinary, ← eq]
          exact ⟨hu,fun z hz => (next z hz).small⟩
        · intro C i v
          rw [GraphCode.Args, RowH, ← eq]
          exact exists_congr fun z => exists_congr fun w => and_congr_right fun hz =>
            and_congr_left fun _ => (next z hz).decode C i w
        · intro g Z hg i v hv
          obtain ⟨z,w,hz,hw,rfl⟩ := hv
          exact ⟨z,_,hz,(next z hz).act hg i w hw,rfl⟩
      · obtain ⟨j,hj,he⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨tail,good,he⟩ := Option.bind_eq_some_iff.mp he
        cases he
        have info := replyFacts hj hd ld s.1 ctx rep hy
        have next (z : D) :=
          ih good ht lt s.2 (ctx.more emp false (by simp)) (rep.more emp z false (by simp))
        refine ⟨⟨info.small,fun z _ => (next z).small⟩,?_,?_⟩
        · intro C i v
          rw [GraphCode.Args, RowH]
          exact exists_congr fun z => exists_congr fun w =>
            and_congr (info.decode z) (and_congr_left fun _ => (next z).decode C i w)
        · intro g Z hg i v hv
          obtain ⟨z,w,hz,hw,rfl⟩ := hv
          exact ⟨_,_,info.act hg z hz,(next z).act hg i w hw,rfl⟩

end Linea.Core.Mixed.Real.Rows
