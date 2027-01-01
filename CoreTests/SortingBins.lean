import CoreTests.SortingWitness

/-! Stability observes both lists of payloads. An equal-key exchange
can preserve the order of the keys and the budget while changing one
of the two lists. The internal witness compares the observations. -/
namespace Tests.Sorting.Code
open Linea.Core Checker Tests.Prelude
local infixl:70 " ·₀ " => Term.app Grade.zero
local infixl:70 " ·₁ " => Term.app Grade.one

variable {n : Nat} (c : Code) (b : T 0)

-- The two components use List from the same prelude as the vector.
private def listTy (a : T n) := key 31 ·₀ a
private def blank (a : T n) := key 32 ·₀ a
private def prepend (a x xs : T n) := key 33 ·₀ a ·₁ x ·₁ xs
private def second (a : T n) : T n := .lam .zero (listTy a) (listTy a).weaken

def binsTy (a : T n) := key c.sigma ·₀ listTy a ·₀ second a

private def buckets (a l r : T n) := key c.pack ·₀ listTy a ·₀ second a ·₁ l ·₁ r

private def put (a : T n) (flag : Bool) (x l r : T n) :=
  if flag then c.buckets a l (prepend a x r) else c.buckets a (prepend a x l) r

-- Split the recursive result using Sigma.elim. Once the key is
-- known the handler prepends to exactly one component.
private def collect (a : T n) (flag : Bool) (x : T n) : T n :=
  key 20 ·₀ listTy a ·₀ second a ·₀ (.lam .zero (c.binsTy a) (c.binsTy a).weaken) ·₁
    (.lam .one (listTy a) (.lam .one (listTy a).weaken
      (c.put (n := n+2) a.weaken.weaken flag x.weaken.weaken (.var 1) (.var 0))))

def observeBins (a i xs : T n) := lift b ·₀ a ·₀ i ·₁ xs

def equationsBins (a k t x l r : T n) : List (T n × T n) :=
  (observeBins b a c.zero (c.nil a), c.buckets a (blank a) (blank a)) ::
  [false, true].flatMap fun flag =>
    [(observeBins b a (c.succ k) (c.cons a k (c.record a flag x) t),
       c.collect a flag x ·₁ observeBins b a k t),
     (c.collect a flag x ·₁ c.buckets a l r, c.put a flag x l r)]

def binTests (ds : Library width) :=
  (c.equationsBins b (n := 6) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)).all
    fun p => test ds p.1 p.2

variable {ds : Library width} {c : Code}

private theorem binRules (ok : c.binTests b ds = true) (a k t x l r : T n) :
    Mixed.Conv ds.program (observeBins b a c.zero (c.nil a)) (c.buckets a (blank a) (blank a)) ∧
    ∀ flag,
      Mixed.Conv ds.program (observeBins b a (c.succ k) (c.cons a k (c.record a flag x) t))
        (c.collect a flag x ·₁ observeBins b a k t) ∧
      Mixed.Conv ds.program (c.collect a flag x ·₁ c.buckets a l r) (c.put a flag x l r) := by
  let terms : Fin 6 → T n := Fin.cases a (Fin.cases k (Fin.cases t
    (Fin.cases x (Fin.cases l (Fin.cases r Fin.elim0)))))
  let s := Subst.ofLocals (Nat.le_refl width) terms
  have fixed : Fixed s := Subst.preserves_ofLocals _ _
  have decl (i : Fin width) : s (Slot.decl i) = .var (Slot.decl i) := fixed i
  have decl₂ (i : Fin width) :
      s.lift.lift (Slot.decl (n := 6+2) i) = .var (Slot.decl (n := n+2) i) := fixed.lift.lift i
  let sub := fun p : T 6 × T 6 => (p.1.subst s, p.2.subst s)
  have eq : c.equationsBins b a k t x l r =
      (c.equationsBins b (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)).map sub := by
    simp only [equationsBins, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, sub, observeBins, succ, zero, nil, cons, record, row,
      family, collect, put, buckets, binsTy, listTy, blank, prepend, second, key,
      Bool.false_eq_true, ↓reduceIte, Term.subst_weaken, Term.subst, decl, decl₂,
      Template.lift_fixed _ fixed]
    rfl
  have h : ∀ p ∈ c.equationsBins b a k t x l r, Mixed.Conv ds.program p.1 p.2 := by
    rw [eq]
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact (Template.soundConv (List.all_eq_true.mp ok q hq)).subst fixed
  simp only [equationsBins, List.flatMap_cons, List.flatMap_nil, List.cons_append,
    List.nil_append, List.forall_mem_cons] at h
  obtain ⟨e, off, left, onEq, right, _⟩ := h
  exact ⟨e, fun flag => by cases flag; exact ⟨off,left⟩; exact ⟨onEq,right⟩⟩

private def contents (a : T n) (f : Nat → T n) : Rows → T n
  | [] => blank a
  | x :: xs => prepend a (f x.2) (contents a f xs)

variable (c) in
def expectedBins (a : T n) (f : Nat → T n) (xs : Rows) :=
  c.buckets a (contents a f (block false xs)) (contents a f (block true xs))

private theorem extract (ok : c.binTests b ds = true) (a : T n) (f : Nat → T n) (xs : Rows) :
    Mixed.Conv ds.program (observeBins b a (c.num xs.length) (c.encode a f xs))
      (c.expectedBins a f xs) := by
  induction xs with
  | nil => exact (binRules b ok a a a a a a).1
  | cons z xs ih =>
    obtain ⟨flag,i⟩ := z
    obtain ⟨start,finish⟩ := (binRules b ok a (c.num xs.length) (c.encode a f xs) (f i)
      (contents a f (block false xs)) (contents a f (block true xs))).2 flag
    have step := start.trans ((Mixed.Conv.app .one (.refl _) ih).trans finish)
    cases flag <;> exact step

variable (c)

def observerTy : T 0 :=
  .pi .zero (.univ 0) (.pi .zero nat
    (.pi .one (c.vec (n := 2) (.var 1) (.var 0)) (c.binsTy (n := 3) (.var 2))))

/-- Check the closed observer, its result type, identity introduction
and five open equations. These checks are independent of word length. -/
def binsLaws (ds : Library width) :=
  Template.identity ds && Template.check ds arg (c.binsTy (.var 0)) (.univ 0) &&
  Template.check ds .empty b c.observerTy && c.binTests b ds

variable {l : Locals width n} {a i t : T n}

private theorem observer (ok : c.binsLaws b ds = true) :
    Judgment ds .empty b c.observerTy Budget.empty := by
  simp only [binsLaws, Bool.and_eq_true] at ok
  exact Template.sound ok.1.2

private theorem observeTyped (ok : c.binsLaws b ds = true) (v : Valid ds l)
    (ha : Typing ds l a (.univ 0)) (hi : Typing ds l i nat) (ht : Typing ds l t (c.vec a i)) :
    Typing ds l (observeBins b a i t) (c.binsTy a) := by
  have j := c.observer b ok
  have w := Mixed.Ready.ofValid v (Library.loaded j.1)
  have e := Template.start v
  have p := e.push (a := .univ 0) ha
  have r := indexedInst v ha hi
  have ty : Typing ds l t ((c.vec (.var 1) (.var 0)).subst
      (Template.extend (Template.extend Template.initial a) i)) := by
    simp only [vec, vector, row, family, Term.subst, Term.subst_weaken, r.key]
    exact ht
  have z := r.push ty
  have h := e.typed j.2.2.1
  unfold observerTy at h
  have u := applyAt w h ha
  have k := applyAt w u (x := i) (by rw [nat,p.key]; exact hi)
  have obs := applyAt w k ty
  simp only [binsTy, listTy, second, Term.subst, Term.subst_weaken, z.key] at obs
  unfold observeBins lift
  rw [Term.rename_eq_subst]
  exact obs

/-- Running the observer consumes the vector once. Both the original
input and the result can therefore be observed at their own allowance. -/
theorem checkedBins {u : Budget n} (ok : c.binsLaws b ds = true) (v : Valid ds l)
    (ha : Typing ds l a (.univ 0)) (hi : Typing ds l i nat)
    (h : Judgment ds l t (c.vec a i) u) :
    Judgment ds l (observeBins b a i t) (c.binsTy a) u := by
  have j := Template.closed v (c.observer b ok)
  exact ⟨h.1,v,c.observeTyped b ok v ha hi h.2.2.1,
    linear ((j.2.2.2.erased a).erased i) h.2.2.2⟩

def stableTy (a i input out : T n) :=
  Template.idTy (c.binsTy a) (observeBins b a i out) (observeBins b a i input)

def stableProof (a i input : T n) :=
  Template.refl (c.binsTy a) (observeBins b a i input)

/-- Compare the observations of the call and its input. The result of
each observation is convertible to the pair of original payload lists.
Only erased arguments to reflexivity mention the payloads. -/
theorem stability (basic : c.basic ds = true) (ok : c.binsLaws b ds = true) (v : Valid ds l)
    (ha : Typing ds l a (.univ 0)) (f : Nat → T n) (xs : Rows)
    (pay : ∀ z ∈ xs, Typing ds l (f z.2) a) {out : T n}
    (call : Typing ds l out (c.vec a (c.num xs.length)))
    (go : Mixed.Steps ds.program out (c.encode a f (ordered xs))) :
    Judgment ds l (c.stableProof b a (c.num xs.length) (c.encode a f xs))
      (c.stableTy b a (c.num xs.length) (c.encode a f xs) out) Budget.empty := by
  have hi := c.numTyped basic v xs.length
  have before := c.observeTyped b ok v ha hi (c.inputTyped basic v ha f xs pay)
  have after := c.observeTyped b ok v ha hi call
  simp only [binsLaws, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨idOk,ty⟩,_⟩,eqs⟩ := ok
  have e := (Template.start v).push (a := .univ 0) ha
  have bins : Typing ds l (c.binsTy a) (.univ 0) := by
    have h := e.typed (Template.sound ty).2.2.1
    simpa only [binsTy, listTy, second, Term.subst, Term.subst_weaken, e.key] using! h
  have result := extract b eqs a f (ordered xs)
  obtain ⟨_,perm,ties⟩ := correct xs
  rw [← perm.length_eq, expectedBins, ties false, ties true] at result
  exact Template.witness idOk v bins after before
    ((Mixed.Conv.app .one (.refl _) go.conv).trans (result.trans (extract b eqs a f xs).symm))

end Tests.Sorting.Code
