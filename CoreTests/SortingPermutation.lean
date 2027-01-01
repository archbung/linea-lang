import CoreTests.SortingWitness

/-! Internal evidence for permutations of vectors. The relation quantifies
over small indexed relations closed under the four permutation rules.
Only the proofs of the recursive premises have to be supplied linearly.
The data may contain free variables and are passed erased. -/
namespace Tests.Sorting.Code
open Linea.Core Checker Tests.Prelude Budget Template

local infixl:70 " ·₀ " => Term.app Grade.zero
local infixl:70 " ·₁ " => Term.app Grade.one
variable {n m : Nat} (c : Code)

private def shift (j : Nat) (a : T n) : T (n+j) :=
  a.rename fun i => ⟨j + i.val, by omega⟩

private def pi (q : Grade) (a : T n) (b : T (n+1)) : T n := .pi q a b
private def lam (q : Grade) (a : T n) (b : T (n+1)) : T n := .lam q a b

private def rel (r i x y : T n) := r ·₀ i ·₀ x ·₀ y

private def relation (a : T n) : T n :=
  pi .zero nat (pi .zero (vector (shift 1 a) (.var 0))
    (pi .zero (vector (shift 2 a) (.var 1)) (.univ 0)))

private def keepRule (a r : T n) : T n :=
  pi .zero nat <| pi .zero (shift 1 a) <|
  pi .zero (vector (shift 2 a) (.var 1)) <|
  pi .zero (vector (shift 3 a) (.var 2)) <|
  pi .one (rel (shift 4 r) (.var 3) (.var 1) (.var 0)) <|
  let A := shift 5 a
  rel (shift 5 r) (c.succ (.var 4))
    (c.vcons A (.var 4) (.var 3) (.var 2)) (c.vcons A (.var 4) (.var 3) (.var 1))

private def two (a i x y xs : T n) := c.vcons a (c.succ i) x (c.vcons a i y xs)

-- The two elements are supplied in output order.
private def swapRule (a r : T n) : T n :=
  pi .zero nat <| pi .zero (shift 1 a) <| pi .zero (shift 2 a) <|
  pi .zero (vector (shift 3 a) (.var 2)) <|
  let A := shift 4 a
  rel (shift 4 r) (c.succ (c.succ (.var 3)))
    (c.two A (.var 3) (.var 1) (.var 2) (.var 0))
    (c.two A (.var 3) (.var 2) (.var 1) (.var 0))

private def transRule (a r : T n) : T n :=
  pi .zero nat <| pi .zero (vector (shift 1 a) (.var 0)) <|
  pi .zero (vector (shift 2 a) (.var 1)) <|
  pi .zero (vector (shift 3 a) (.var 2)) <|
  pi .one (rel (shift 4 r) (.var 3) (.var 2) (.var 1)) <|
  pi .one (rel (shift 5 r) (.var 4) (.var 2) (.var 1)) <|
  rel (shift 6 r) (.var 5) (.var 4) (.var 2)

private def handlers (bind : ∀ {j}, Grade → T j → T (j+1) → T j)
    (a : T n) (body : T (n+5)) : T n :=
  bind .zero (relation a) <|
  bind .many (rel (.var 0) c.zero (c.vnil (shift 1 a)) (c.vnil (shift 1 a))) <|
  bind .many (c.keepRule (shift 2 a) (.var 1)) <|
  bind .many (c.swapRule (shift 3 a) (.var 2)) <|
  bind .many (transRule (shift 4 a) (.var 3)) body

private def schema : T 4 :=
  c.handlers Term.pi (.var 3) (rel (.var 4) (.var 7) (.var 6) (.var 5))

private def args (a i x y : T n) : Subst (width+4) (width+n) :=
  Template.extend (Template.extend (Template.extend (Template.extend initial a) i) x) y

/-- The permutation type for two vectors of length i with element type a. -/
def permutation (a i x y : T n) : T n := c.schema.subst (args a i x y)

/-- Instantiate the element type with the sorter's key-payload pairs. -/
def perm (a i x y : T n) : T n := c.permutation (c.row a) i x y

-- Apply a recursive proof to the same relation and all four methods.
private def useProof (p : T n) : T n :=
  .app .many (.app .many (.app .many (.app .many (p ·₀ .var 4) (.var 3)) (.var 2)) (.var 1)) (.var 0)

private def element : Locals width 1 := .push .empty (.univ 0)
private def permIndex : Locals width 2 := .push element nat
private def pairVec : Locals width 4 :=
  .push (.push permIndex (vector (.var 1) (.var 0))) (vector (.var 2) (.var 1))
private def keepCtx : Locals width 5 :=
  .push (.push (.push permIndex (.var 1)) (vector (.var 2) (.var 1))) (vector (.var 3) (.var 2))
private def swapCtx : Locals width 5 :=
  .push (.push (.push permIndex (.var 1)) (.var 2)) (vector (.var 3) (.var 2))
private def transCtx : Locals width 5 := .push pairVec (vector (.var 3) (.var 2))

private def nilProof : T 1 := c.handlers Term.lam (.var 0) (.var 3)
private def nilType : T 1 :=
  c.permutation (.var 0) c.zero (c.vnil (.var 0)) (c.vnil (.var 0))

private def keepProof : T 5 :=
  lam .one (c.permutation (.var 4) (.var 3) (.var 1) (.var 0)) <|
  c.handlers Term.lam (.var 5)
    (Term.var 2 ·₀ .var 9 ·₀ .var 8 ·₀ .var 7 ·₀ .var 6 ·₁ useProof (.var 5))

private def keepType : T 5 :=
  pi .one (c.permutation (.var 4) (.var 3) (.var 1) (.var 0)) <|
  c.permutation (.var 5) (c.succ (.var 4))
    (c.vcons (.var 5) (.var 4) (.var 3) (.var 2))
    (c.vcons (.var 5) (.var 4) (.var 3) (.var 1))

private def swapProof : T 5 :=
  c.handlers Term.lam (.var 4) (Term.var 1 ·₀ .var 8 ·₀ .var 7 ·₀ .var 6 ·₀ .var 5)

private def swapType : T 5 :=
  c.permutation (.var 4) (c.succ (c.succ (.var 3)))
    (c.two (.var 4) (.var 3) (.var 1) (.var 2) (.var 0))
    (c.two (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))

private def transProof : T 5 :=
  lam .one (c.permutation (.var 4) (.var 3) (.var 2) (.var 1)) <|
  lam .one (c.permutation (.var 5) (.var 4) (.var 2) (.var 1)) <|
  c.handlers Term.lam (.var 6) (Term.var 0 ·₀ .var 10 ·₀ .var 9 ·₀ .var 8 ·₀ .var 7
    ·₁ useProof (.var 6) ·₁ useProof (.var 5))

private def transType : T 5 :=
  pi .one (c.permutation (.var 4) (.var 3) (.var 2) (.var 1)) <|
  pi .one (c.permutation (.var 5) (.var 4) (.var 2) (.var 1)) <|
  c.permutation (.var 6) (.var 5) (.var 4) (.var 2)

/-- Check just the indexed relation and its four polymorphic introductions.
The checks are independent of the number of elements and the permutation. -/
def permLaws (ds : Library width) : Bool :=
  c.basic ds && Template.check ds pairVec c.schema (.univ 1) &&
  Template.check ds element c.nilProof c.nilType &&
  Template.check ds keepCtx c.keepProof c.keepType &&
  Template.check ds swapCtx c.swapProof c.swapType &&
  Template.check ds transCtx c.transProof c.transType

variable {c} {ds : Library width} {l : Locals width n} {a i x y z p : T n}

private structure Rules (c : Code) (ds : Library width) : Prop where
  basic : c.basic ds = true
  level : Typing ds pairVec c.schema (.univ 1)
  nil : Judgment ds element c.nilProof c.nilType empty
  keep : Judgment ds keepCtx c.keepProof c.keepType empty
  swap : Judgment ds swapCtx c.swapProof c.swapType empty
  trans : Judgment ds transCtx c.transProof c.transType empty

private theorem checkedRules (ok : c.permLaws ds = true) : Rules c ds := by
  simp only [permLaws, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨b,e⟩,h⟩,k⟩,s⟩,t⟩ := ok
  exact ⟨b, (Template.sound e).2.2.1, Template.sound h, Template.sound k, Template.sound s, Template.sound t⟩

private theorem permSubst {s : Subst (width+n) (width+m)} (fix : Fixed s)
    (c : Code) (a i x y : T n) :
    (c.permutation a i x y).subst s =
      c.permutation (a.subst s) (i.subst s) (x.subst s) (y.subst s) := by
  unfold permutation
  rw [Term.subst_subst]
  apply congrArg (fun t => c.schema.subst t)
  funext j
  match j with
  | 0 | 1 | 2 | 3 => rfl
  | ⟨k+4,h⟩ => exact fix (⟨k,by omega⟩ : Fin width).rev

private theorem baseInst (v : Valid ds l)
    (ha : Typing ds l a (.univ 0)) (hi : Typing ds l i nat) :
    Inst ds permIndex l (Template.extend (Template.extend initial a) i) := by
  have e := (Template.start v).push (a := .univ 0) ha
  exact e.push (a := nat) (by rw [nat,e.key]; exact hi)

private theorem pairInst (v : Valid ds l) (ha : Typing ds l a (.univ 0))
    (hi : Typing ds l i nat) (hx : Typing ds l x (vector a i)) (hy : Typing ds l y (vector a i)) :
    Inst ds pairVec l (args a i x y) := by
  have e := baseInst v ha hi
  have k := e.push (a := vector (.var 1) (.var 0)) (x := x)
    (by simp only [vector,Term.subst,e.key]; exact hx)
  exact k.push (a := vector (.var 2) (.var 1))
    (by simp only [vector,Term.subst,k.key]; exact hy)

theorem permutationLevel (ok : c.permLaws ds = true) (v : Valid ds l)
    (ha : Typing ds l a (.univ 0)) (hi : Typing ds l i nat)
    (hx : Typing ds l x (vector a i)) (hy : Typing ds l y (vector a i)) :
    Typing ds l (c.permutation a i x y) (.univ 1) :=
  (pairInst v ha hi hx hy).typed (checkedRules ok).level

-- Apply a linear premise after specializing the data slots.
private theorem supply {f : T n} {A : T m} {B : T (m+1)}
    {s : Subst (width+m) (width+n)}
    (h : Judgment ds l f ((Term.pi .one A B).subst s) empty)
    (hp : Judgment ds l p (A.subst s) empty) :
    Judgment ds l (f ·₁ p) (B.subst (Template.extend s p)) empty := by
  have t := Template.applyTy (r := l) (q := .one) (a := A.subst s) (x := p) (f := f) (Library.loaded h.1) h.2.1
    (b := B.subst (Subst.lift s)) h.2.2.1 hp.2.2.1
  rw [Term.instantiate_lift, ← Slot.cons_eq] at t
  exact ⟨h.1,h.2.1,t,h.2.2.2.app (q := .one) (fun _ => hp.2.2.2)⟩

private def Witness (c : Code) (ds : Library width) (l : Locals width n) (a i x y : T n) :=
  ∃ p, Judgment ds l p (c.permutation a i x y) empty

private theorem Rules.start (h : Rules c ds) (v : Valid ds l) (ha : Typing ds l a (.univ 0)) :
    Witness c ds l a c.zero (c.vnil a) (c.vnil a) := by
  have e := (Template.start v).push (a := .univ 0) ha
  have t := e.proof h.nil
  simp only [nilType,permSubst e.fixed,zero,vnil,Term.subst,e.key] at t
  exact ⟨_,t⟩

private theorem Rules.cons (h : Rules c ds) (v : Valid ds l) (ha : Typing ds l a (.univ 0))
    (hi : Typing ds l i nat) (hx : Typing ds l x a)
    (hy : Typing ds l y (vector a i)) (hz : Typing ds l z (vector a i))
    (proof : Witness c ds l a i y z) :
    Witness c ds l a (c.succ i) (c.vcons a i x y) (c.vcons a i x z) := by
  obtain ⟨p,hp⟩ := proof
  have k := (baseInst v ha hi).push (a := .var 1) hx
  have j := k.push (a := vector (.var 2) (.var 1)) (x := y)
    (by simp only [vector,Term.subst,k.key]; exact hy)
  have e := j.push (a := vector (.var 3) (.var 2)) (x := z)
    (by simp only [vector,Term.subst,j.key]; exact hz)
  have f := e.proof h.keep
  unfold keepType at f
  have t := supply f (p := p) (by rw [permSubst e.fixed]; exact hp)
  have r := e.push (a := c.permutation (.var 4) (.var 3) (.var 1) (.var 0)) (x := p)
    (by rw [permSubst e.fixed]; exact hp.2.2.1)
  simp only [permSubst r.fixed,succ,vcons,Term.subst,r.key] at t
  exact ⟨_,t⟩

private theorem Rules.exchange (h : Rules c ds) (v : Valid ds l) (ha : Typing ds l a (.univ 0))
    (hi : Typing ds l i nat) (hx : Typing ds l x a) (hy : Typing ds l y a)
    (hz : Typing ds l z (vector a i)) :
    Witness c ds l a (c.succ (c.succ i)) (c.two a i y x z) (c.two a i x y z) := by
  have k := ((baseInst v ha hi).push (a := .var 1) hx).push (a := .var 2) hy
  have e := k.push (a := vector (.var 3) (.var 2)) (x := z)
    (by simp only [vector,Term.subst,k.key]; exact hz)
  have t := e.proof h.swap
  simp only [swapType,permSubst e.fixed,two,succ,vcons,Term.subst,e.key] at t
  exact ⟨_,t⟩

private theorem Rules.compose (h : Rules c ds) (v : Valid ds l) (ha : Typing ds l a (.univ 0))
    (hi : Typing ds l i nat) (hx : Typing ds l x (vector a i))
    (hy : Typing ds l y (vector a i)) (hz : Typing ds l z (vector a i))
    (left : Witness c ds l a i x y) (right : Witness c ds l a i y z) :
    Witness c ds l a i x z := by
  obtain ⟨p,hp⟩ := left
  obtain ⟨q,hq⟩ := right
  have k := pairInst v ha hi hx hy
  have e := k.push (a := vector (.var 3) (.var 2)) (x := z)
    (by simp only [vector,Term.subst,k.key]; exact hz)
  have f := e.proof h.trans
  unfold transType at f
  have t := supply f (p := p) (by rw [permSubst e.fixed]; exact hp)
  have r := e.push (a := c.permutation (.var 4) (.var 3) (.var 2) (.var 1)) (x := p)
    (by rw [permSubst e.fixed]; exact hp.2.2.1)
  have u := supply t (p := q) (by rw [permSubst r.fixed]; exact hq)
  have j := r.push (a := c.permutation (.var 5) (.var 4) (.var 2) (.var 1)) (x := q)
    (by rw [permSubst r.fixed]; exact hq.2.2.1)
  rw [permSubst j.fixed] at u
  exact ⟨_,u⟩

variable {α : Type u} (c) in
def encoded (a : T n) (repr : α → T n) : List α → T n
  | [] => c.vnil a
  | x::xs => c.vcons a (c.num xs.length) (repr x) (encoded a repr xs)

variable {α : Type u}

private theorem encodedTyped (h : Rules c ds) (v : Valid ds l)
    (ha : Typing ds l a (.univ 0)) (repr : α → T n) (xs : List α)
    (typed : ∀ z ∈ xs, Typing ds l (repr z) a) :
    Typing ds l (c.encoded a repr xs) (vector a (c.num xs.length)) := by
  induction xs with
  | nil => exact c.nilTyped h.basic v ha
  | cons x xs ih =>
    exact c.consTyped h.basic v ha (c.numTyped h.basic v xs.length)
      (typed x (.head _)) (ih fun z hz => typed z (.tail _ hz))

/-- Any host permutation gives a Core proof between the encodings.
Only the images of elements present in the input need types. Images
need not be distinct, closed or normalized. -/
theorem realize (ok : c.permLaws ds = true) (v : Valid ds l)
    (ha : Typing ds l a (.univ 0)) (repr : α → T n) {xs ys : List α}
    (h : xs.Perm ys) (typed : ∀ z ∈ xs, Typing ds l (repr z) a) :
    ∃ p, Judgment ds l p
      (c.permutation a (c.num xs.length) (c.encoded a repr xs) (c.encoded a repr ys)) empty := by
  have r := checkedRules ok
  have enc := encodedTyped r v ha repr
  induction h with
  | nil => exact r.start v ha
  | cons x h ih =>
    have tail := fun y m => typed y (List.mem_cons_of_mem x m)
    have right := enc _ (fun y m => tail y (h.mem_iff.mpr m))
    rw [← h.length_eq] at right
    rw [encoded, encoded, ← h.length_eq]
    exact r.cons v ha (c.numTyped r.basic v _) (typed x (.head _)) (enc _ tail) right (ih tail)
  | swap x y xs =>
    exact r.exchange v ha (c.numTyped r.basic v xs.length)
      (typed x (.tail _ (.head _))) (typed y (.head _))
      (enc xs (fun z m => typed z (.tail _ (.tail _ m))))
  | trans h k ih ik =>
    have mid := fun z m => typed z (h.mem_iff.mpr m)
    have m := enc _ mid
    have last := enc _ (fun z hz => mid z (k.mem_iff.mpr hz))
    have next := ik mid
    rw [← k.length_eq, ← h.length_eq] at last
    rw [← h.length_eq] at m next
    exact r.compose v ha (c.numTyped r.basic v _) (enc _ typed) m last (ih typed) next

private theorem rowsEncoded (c : Code) (a : T n) (f : Nat → T n) (xs : Rows) :
    c.encoded (c.row a) (c.item a f) xs = c.encode a f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [encoded,encode,ih]; rfl

private theorem convertRight (c : Code) (a i x : T n) (e : Mixed.Conv ds.program y z) :
    Mixed.Conv ds.program (c.permutation a i x y) (c.permutation a i x z) := by
  have k := Mixed.Conv.instantiate (.refl (c.permutation (n := n+1)
    a.weaken i.weaken x.weaken (.var 0))) e
  unfold Term.instantiate at k
  rw [permSubst (Subst.preserves_instantiate y),
    permSubst (Subst.preserves_instantiate z)] at k
  change Mixed.Conv ds.program
    (c.permutation (a.weaken.instantiate y) (i.weaken.instantiate y) (x.weaken.instantiate y) y)
    (c.permutation (a.weaken.instantiate z) (i.weaken.instantiate z) (x.weaken.instantiate z) z) at k
  simpa only [Term.instantiate_weaken] using k

/-- One proof at both right endpoints, the re-encoded list and the
unreduced call. The direction of the host permutation matches the
input-to-output direction of the internal specification. -/
theorem permCertificate (ok : c.permLaws ds = true) (v : Valid ds l)
    (ha : Typing ds l a (.univ 0)) (f : Nat → T n) (xs ys : Rows)
    (pay : ∀ z ∈ xs, Typing ds l (f z.2) a) (h : xs.Perm ys)
    {out : T n} (call : Typing ds l out (c.vec a (c.num xs.length)))
    (go : Mixed.Steps ds.program out (c.encode a f ys)) :
    ∃ p, Judgment ds l p (c.perm a (c.num xs.length) (c.encode a f xs) (c.encode a f ys)) empty ∧
      Judgment ds l p (c.perm a (c.num xs.length) (c.encode a f xs) out) empty := by
  have basic := (checkedRules ok).basic
  have row := c.rowTyped basic v ha
  obtain ⟨p,hp⟩ := realize ok v row (c.item a f) h
    (fun z m => c.recordTyped basic v ha z.1 (pay z m))
  rw [rowsEncoded,rowsEncoded] at hp
  have lev := permutationLevel ok v row (c.numTyped basic v xs.length)
    (c.inputTyped basic v ha f xs pay) call
  exact ⟨p,hp,hp.1,v,.conv hp.2.2.1 lev (convertRight c _ _ _ go.conv.symm),hp.2.2.2⟩

/-- The permutation witness for the sorter's actual result costs no
external uses, even when some payloads are open linear computations. -/
theorem permWitness (ok : c.permLaws ds = true) (v : Valid ds l)
    (ha : Typing ds l a (.univ 0)) (f : Nat → T n) (xs : Rows)
    (pay : ∀ z ∈ xs, Typing ds l (f z.2) a)
    {out : T n} (call : Typing ds l out (c.vec a (c.num xs.length)))
    (go : Mixed.Steps ds.program out (c.encode a f (ordered xs))) :
    ∃ p, Judgment ds l p (c.perm a (c.num xs.length) (c.encode a f xs) out) empty := by
  obtain ⟨p,_,h⟩ := permCertificate ok v ha f xs (ordered xs) pay (correct xs).2.1 call go
  exact ⟨p,h⟩

end Tests.Sorting.Code
