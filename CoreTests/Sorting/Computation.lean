import CoreTests.Sorting.Rows
import CoreTests.Sorting.Sweeps

/-! Reduce a call on any literal word to the stable partition. Check a
finite set of open equations on the definitions from the source file.
Use substitution and structural induction to remove the search bound
from the word itself. No normalization premise on payloads is needed. -/
namespace Tests.Sorting
open Linea.Core Checker Tests.Prelude
local instance : BEq String := ⟨fun a b => decide (a = b)⟩
local infixl:70 " ·₀ " => Term.app Grade.zero
local infixl:70 " ·₁ " => Term.app Grade.one

structure Code where
  zeroKey : Fin width
  succKey : Fin width
  nilKey : Fin width
  consKey : Fin width
  sigma : Fin width
  pack : Fin width
  bit : Fin width
  off : Fin width
  onKey : Fin width
  insert : T 0
  cmp : T 0
  sort : T 0

/-! ## Extract a concrete program from the surface file -/

def closed (s : Linea.Surface.Source) (name : String) : Option (T 0) := do
  let e ← s.definitions.lookup name
  if h : s.size = width then return (h ▸ e.term : Term width)
  else none

def code (s : Linea.Surface.Source) : Option Code := do
  return ⟨← level "Nat.Zero", ← level "Nat.Succ", ← level "Vec.Nil", ← level "Vec.Cons",
    ← level "Sigma", ← level "Sigma.Pack", ← level "Bit", ← level "Bit.Off", ← level "Bit.On",
    ← closed s "insert",
    ← closed s "byBit", ← closed s "sortBits"⟩

namespace Code
variable {n : Nat} (c : Code)

def lift (t : T 0) : T n := t.rename fun i => Slot.decl i.rev

theorem lift_fixed {m : Nat} (t : T 0) {s : Subst (width+m) (width+n)} (h : Fixed s) :
    (lift t).subst s = lift t := by
  unfold lift
  rw [Term.subst_rename, Term.rename_eq_subst]
  exact congrArg (fun z => t.subst z) (funext fun i => h i.rev)

def key (i : Fin width) : T n := .var (Slot.decl i)
def zero : T n := key c.zeroKey
def succ (k : T n) := key c.succKey ·₁ k
def family (a : T n) : T n := .lam .zero (key c.bit) a.weaken
def row (a : T n) := key c.sigma ·₀ key c.bit ·₀ c.family a
def nil (a : T n) := key c.nilKey ·₀ c.row a
def cons (a k x xs : T n) := key c.consKey ·₀ c.row a ·₀ k ·₁ x ·₁ xs
def record (a : T n) (b : Bool) (x : T n) :=
  key c.pack ·₀ key c.bit ·₀ c.family a ·₁ key (if b then c.onKey else c.off) ·₁ x
def ins (a k xs x : T n) :=
  (Term.app .many (lift c.insert ·₀ c.row a) (lift c.cmp ·₀ a)) ·₀ k ·₁ xs ·₁ x
def run (a k xs : T n) := lift c.sort ·₀ a ·₀ k ·₁ xs

/-! ## Finite premises for any Code -/

-- These are nine finite open equations. The two keys are literal.
-- The type, length, two payloads and vector tail are unknown.
def equations (a k x y t : T n) : List (T n × T n) :=
  let keys := [false,true]
  (c.run a c.zero (c.nil a), c.nil a) :: keys.flatMap fun b =>
    let u := c.record a b x
    (c.run a (c.succ k) (c.cons a k u t), c.ins a k (c.run a k t) u) ::
    (c.ins a c.zero (c.nil a) u, c.cons a c.zero u (c.nil a)) ::
    keys.map fun d =>
      let v := c.record a d y
      (c.ins a (c.succ k) (c.cons a k v t) u,
        if b && !d then c.cons a (c.succ k) v (c.ins a k t u)
        else c.cons a (c.succ k) u (c.ins a k t v))

private def searchTest (ds : Library width) (x y : T n) : Bool :=
  if ok : ds.load then
    match search ds x 128, search ds y 128 with
    | some l, some r => @decide (Mixed.Conv ds.program x y) (Checker.compare ok l r)
    | _, _ => false
  else false

def test (ds : Library width) (x y : T n) : Bool :=
  Sweeps.test ds 8 x y || searchTest ds x y

def laws (ds : Library width) :=
  (c.equations (n := 5) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)).all
    fun p => test ds p.1 p.2

variable {ds : Library width} {c : Code}

theorem sound {x y : T n} (h : test ds x y = true) : Mixed.Conv ds.program x y := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact Sweeps.test_sound h
  unfold searchTest at h
  split at h
  · split at h
    · rename_i l r _ _
      exact @of_decide_eq_true (Mixed.Conv ds.program x y) (Checker.compare ‹_› l r) h
    · contradiction
  · contradiction

/-! ## From five locals to every literal key list -/

private def images (a k x y t : T n) : Fin 5 → T n :=
  Fin.cases a (Fin.cases k (Fin.cases x (Fin.cases y (Fin.cases t Fin.elim0))))

-- Instantiate an equation checked on five distinct locals. No probe
-- bound or normalization premise is needed on the supplied terms.
private theorem allLaws (ok : c.laws ds = true) (a k x y t : T n) :
    ∀ p ∈ c.equations a k x y t, Mixed.Conv ds.program p.1 p.2 := by
  let s := Subst.ofLocals (Nat.le_refl width) (images a k x y t)
  let f := fun p : T 5 × T 5 => (p.1.subst s, p.2.subst s)
  have fixed : Fixed s := Subst.preserves_ofLocals _ _
  have decl (i : Fin width) : s (Slot.decl i) = .var (Slot.decl i) := fixed i
  have e : c.equations a k x y t =
      (c.equations (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)).map f := by
    simp only [equations, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, f, run, zero, nil, cons, ins, succ, record, row, family, Term.subst_weaken, key, Term.subst, decl,
      Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_eq_true,
      ↓reduceIte, lift_fixed _ fixed]
    rfl
  rw [e]
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact (sound (List.all_eq_true.mp ok q hq)).subst fixed

private theorem rules (ok : c.laws ds = true) (a k x y t : T n) :
    Mixed.Conv ds.program (c.run a c.zero (c.nil a)) (c.nil a) ∧
    ∀ b, let u := c.record a b x
      Mixed.Conv ds.program (c.run a (c.succ k) (c.cons a k u t)) (c.ins a k (c.run a k t) u) ∧
      Mixed.Conv ds.program (c.ins a c.zero (c.nil a) u) (c.cons a c.zero u (c.nil a)) ∧
      ∀ d, let v := c.record a d y
        Mixed.Conv ds.program (c.ins a (c.succ k) (c.cons a k v t) u)
          (if b && !d then c.cons a (c.succ k) v (c.ins a k t u)
           else c.cons a (c.succ k) u (c.ins a k t v)) := by
  have h := allLaws ok a k x y t
  simp only [equations, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.forall_mem_cons] at h
  obtain ⟨e, s₀, i₀, p₀₀, p₀₁, s₁, i₁, p₁₀, p₁₁, _⟩ := h
  refine ⟨e, ?_⟩
  intro b
  cases b
  · exact ⟨s₀, i₀, fun d => by cases d; exact p₀₀; exact p₀₁⟩
  · exact ⟨s₁, i₁, fun d => by cases d; exact p₁₀; exact p₁₁⟩

variable (c) in
def num : Nat → T n
  | 0 => c.zero
  | m+1 => c.succ (num m)

variable (c) (a : T n) (p : Nat → T n)

def item (x : Row) := c.record a x.1 (p x.2)

def encode : Rows → T n
  | [] => c.nil a
  | x::xs => c.cons a (c.num xs.length) (c.item a p x) (encode xs)

private theorem pushLength (x : Row) (xs : Rows) : (push x xs).length = xs.length + 1 := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    rw [push]
    split <;> simp only [List.length_cons, ih]

private theorem insertion (ok : c.laws ds = true) (x : Row) (xs : Rows) :
    Mixed.Conv ds.program (c.ins a (c.num xs.length) (c.encode a p xs) (c.item a p x))
      (c.encode a p (push x xs)) := by
  induction xs generalizing x with
  | nil => exact ((rules ok a a (p x.2) a a).2 x.1).2.1
  | cons y ys ih =>
    have h := ((rules ok a (c.num ys.length) (p x.2) (p y.2) (c.encode a p ys)).2 x.1).2.2 y.1
    apply h.trans
    rw [push]
    split
    · rw [encode, pushLength]
      exact .app .one (.refl _) (ih x)
    · rw [encode, pushLength]
      exact .app .one (.refl _) (ih y)

/-- Given the nine open laws, sorting converts to stable partition.
The keys and vector shape are literal. The payload map p may supply
open terms, with no termination or typing hypothesis. -/
theorem computes (ok : c.laws ds = true) (xs : Rows) :
    Mixed.Conv ds.program (c.run a (c.num xs.length) (c.encode a p xs))
      (c.encode a p (ordered xs)) := by
  induction xs with
  | nil => exact (rules ok a a a a a).1
  | cons x xs ih =>
    have h := ((rules ok a (c.num xs.length) (p x.2) a (c.encode a p xs)).2 x.1).1
    apply h.trans
    refine .trans (.app .one (.app .one (.refl _) ih) (.refl _)) ?_
    rw [← insertOrdered, (correct xs).2.1.length_eq]
    exact c.insertion a p ok x (ordered xs)

/-! ## From conversion to directed reduction

For reduces, also require loading and inert constructor heads. First
use variables for the payloads so the target cannot step. -/

open Dispatch

private structure Inert (ds : Library width) (t : T n) : Prop where
  normal : Mixed.Marked.Normal ds.program t
  head : ∀ xs, ∃ ys i, view t xs = some (i,ys) ∧ Mixed.lookup ds.program i = none
  rigid : ∀ q a b, t ≠ .lam q a b

private theorem inertKey {i : Fin width} (h : Mixed.lookup ds.program i = none) :
    Inert ds (key (n := n) i) where
  normal := by intro _ e; cases e with | root k => contradiction
  head xs := ⟨xs, i, by simp only [key, view, spine, Slot.split_decl], h⟩
  rigid := by intro _ _ _ e; cases e

private theorem Inert.app {t u : T n} (h : Inert ds t)
    (k : Mixed.Marked.Normal ds.program u) (q : Grade) :
    Inert ds (.app q t u) where
  normal := by
    intro _ e
    cases e with
    | root r =>
      obtain ⟨vs,i,v,f⟩ := h.head []
      rw [Mixed.step,v] at r
      cases w : view (d := width) u [] with
      | none => rw [w] at r; contradiction
      | some z => cases z; simp [w,f] at r
    | appL r => exact h.normal r
    | appR r => exact k r
    | beta => exact h.rigid _ _ _ rfl
  head xs := h.head ((q,u)::xs)
  rigid := by intro _ _ _ e; cases e

def inert (ds : Library width) : Bool :=
  [c.zeroKey,c.succKey,c.nilKey,c.consKey,c.sigma,c.pack,c.bit,c.off,c.onKey].all
    fun i => (Mixed.lookup ds.program i).isNone

private theorem normalVar (i : Fin (width+n)) : Mixed.Marked.Normal ds.program (.var i) := by
  intro _ e
  cases e with | root k => contradiction

private theorem normalOutput (h : c.inert ds = true)
    (i : Fin (width+n)) (p : Nat → Fin (width+n)) (xs : Rows) :
    Mixed.Marked.Normal ds.program (c.encode (.var i) (fun j => .var (p j)) xs) := by
  simp only [inert, List.all_cons, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨z,s,e,k,r,u,b,f,t,_⟩ := h
  have fam : Mixed.Marked.Normal ds.program (c.family (.var i)) := by
    intro y step
    cases step with
    | root k => contradiction
    | lamL k => exact (inertKey b).normal k
    | lamR k => exact normalVar (n := n+1) i.succ k
  have bit := (inertKey (n := n) b).normal
  have row := (((inertKey r).app bit .zero).app fam .zero).normal
  have count (m : Nat) : Mixed.Marked.Normal ds.program (c.num (n := n) m) := by
    induction m with
    | zero => exact (inertKey z).normal
    | succ m ih => exact ((inertKey s).app ih .one).normal
  induction xs with
  | nil => exact ((inertKey e).app row .zero).normal
  | cons x xs ih =>
    have lit : Mixed.lookup ds.program (if x.1 then c.onKey else c.off) = none := by
      split <;> assumption
    have item := (((((inertKey u).app bit .zero).app fam .zero).app
      (inertKey lit).normal .one).app (normalVar (p x.2)) .one).normal
    exact (((((inertKey k).app row .zero).app (count xs.length) .zero).app item .one).app ih .one).normal

/-- Open payload variables give a normal target. Joining and stopping
there gives a directed reduction. Substitution then allows arbitrary
payloads, even when their own reductions would not terminate. -/
theorem reduces (ok : c.laws ds = true) (loaded : ds.load = true)
    (h : c.inert ds = true) (i : Fin (width+n)) (p : Nat → Fin (width+n)) (xs : Rows)
    {t : T n} (matchesCall : Mixed.Conv ds.program t (c.run (.var i) (c.num xs.length)
      (c.encode (.var i) (fun j => .var (p j)) xs)))
    {s : Subst (width+n) (width+m)} (fixed : Fixed s) :
    let v := c.encode (.var i) (fun j => .var (p j))
    Mixed.Steps ds.program (t.subst s)
      ((v (ordered xs)).subst s) := by
  have eq := c.computes (.var i) (fun j => .var (p j)) ok xs
  obtain ⟨w, left, right⟩ := Mixed.join_loaded loaded (matchesCall.trans eq)
  have endAt := (c.normalOutput h i p (ordered xs)).stop right
  subst w
  exact left.subst fixed

end Code
end Tests.Sorting
