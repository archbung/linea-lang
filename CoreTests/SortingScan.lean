import CoreTests.SortingWitness

/-! The scan returns the original vector paired with a flag. Check its
equations on distinct open variables, then substitute arbitrary payloads
and induct on the vector. The order witness costs no linear resources. -/
namespace Tests.Sorting
open Linea.Core Checker Tests.Prelude Code
local infixl:70 " ·₀ " => Term.app Grade.zero
local infixl:70 " ·₁ " => Term.app Grade.one

structure Scan where
  term : T 0
  continuation : Bool → Bool → T 4

namespace Scan

def verdict (p b k : Bool) := decide (p.toNat ≤ b.toNat) && k

def accepts (p : Bool) : Rows → Bool
  | [] => true
  | (b,_)::xs => verdict p b (accepts b xs)

private theorem acceptsIff (p : Bool) (xs : Rows) :
    accepts p xs = true ↔ xs.Pairwise (fun a b => a.1.toNat ≤ b.1.toNat) ∧
      ∀ x ∈ xs, p.toNat ≤ x.1.toNat := by
  induction xs generalizing p with
  | nil => simp [accepts]
  | cons x xs ih =>
    obtain ⟨b,y⟩ := x
    rw [accepts, verdict, Bool.and_eq_true, decide_eq_true_eq, ih b, List.pairwise_cons]
    constructor
    · rintro ⟨le,s,h⟩
      refine ⟨⟨h,s⟩,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le
      exact Nat.le_trans le (h _ hx)
    · rintro ⟨⟨u,s⟩,h⟩
      exact ⟨h _ (.head _),s,u⟩

theorem faithful (xs : Rows) :
    accepts false xs = true ↔ xs.Pairwise (fun a b => a.1.toNat ≤ b.1.toNat) :=
  (acceptsIff false xs).trans ⟨And.left, fun h => ⟨h, fun _ _ => Nat.zero_le _⟩⟩

variable {n : Nat} (s : Scan) (c : Code)

private def call (term : T 0) (a i t : T n) (p : Bool) :=
  lift term ·₀ a ·₀ i ·₁ t ·₁ key (if p then c.onKey else c.off)

def observe (a i t : T n) (p : Bool) := call c s.term a i t p

def report (a i : T n) (k : Bool) (t : T n) := c.record (c.vec a i) k t

/-- Guess a continuation by reducing an open cons case. The equations
check that it receives the recursive answer and rebuilds the vector for
each possible flag. The proof never relies on how the guess was made. -/
def guess (term : T 0) (c : Code) (ds : Library width) (p b : Bool) : T 4 :=
  let a : T 4 := .var 0
  let i : T 4 := .var 1
  let u := c.cons a i (c.record a b (.var 2)) (.var 3)
  let lhs := call c term a (c.succ i) u p
  match search ds lhs 128 with
  | some ⟨.app .one f _, _⟩ => f
  | _ => lhs

/-- Two empty cases and three equations per previous and current key. -/
def pairs : List (T 4 × T 4) :=
  let a : T 4 := .var 0
  let i : T 4 := .var 1
  let t : T 4 := .var 3
  [false,true].flatMap fun p =>
    (s.observe c a c.zero (c.nil a) p, report c a c.zero true (c.nil a)) ::
    [false,true].flatMap fun b =>
      let u := c.cons a i (c.record a b (.var 2)) t
      let f := s.continuation p b
      (s.observe c a (c.succ i) u p, f ·₁ s.observe c a i t b) ::
      [false,true].map fun k =>
        (f ·₁ report c a i k t, report c a (c.succ i) (verdict p b k) u)

def equations (ds : Library width) := (s.pairs c).all fun p => test ds p.1 p.2

variable {s c} {ds : Library width}

private theorem both {P : Bool → Bool} (h : [false,true].all P = true) (b : Bool) :
    P b = true := List.all_eq_true.mp h _ (by cases b <;> simp)

private theorem ends (ok : s.equations c ds = true) (a : T n) (p : Bool) :
    Mixed.Conv ds.program (s.observe c a c.zero (c.nil a) p)
      (report c a c.zero true (c.nil a)) := by
  unfold equations pairs at ok
  rw [List.all_flatMap] at ok
  have h := both ok p
  rw [List.all_cons] at h
  have e := Code.sound (Bool.and_eq_true_iff.mp h).1
  let σ := Subst.ofLocals (Nat.le_refl width) (fun _ : Fin 4 => a)
  have fixed : Fixed σ := Subst.preserves_ofLocals _ _
  have decl (i : Fin width) : σ (Slot.decl i) = .var (Slot.decl i) := fixed i
  have h := e.subst fixed
  simp only [observe,call, report, vec, vector, nil, record, row, family, zero, key,
    Term.subst, Term.subst_weaken, decl, Code.lift_fixed _ fixed] at h
  exact h

private theorem advance (ok : s.equations c ds = true) (a i x t : T n) (p b k : Bool)
    (ih : Mixed.Conv ds.program (s.observe c a i t b) (report c a i k t)) :
    let u := c.cons a i (c.record a b x) t
    Mixed.Conv ds.program (s.observe c a (c.succ i) u p)
      (report c a (c.succ i) (verdict p b k) u) := by
  unfold equations pairs at ok
  rw [List.all_flatMap] at ok
  have h := both ok p
  rw [List.all_cons,List.all_flatMap] at h
  have j := both (Bool.and_eq_true_iff.mp h).2 b
  rw [List.all_cons,List.all_map] at j
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp j
  let σ := Subst.ofLocals (Nat.le_refl width)
    (Fin.cases a (Fin.cases i (Fin.cases x (Fin.cases t Fin.elim0))))
  have fixed : Fixed σ := Subst.preserves_ofLocals _ _
  have decl (j : Fin width) : σ (Slot.decl j) = .var (Slot.decl j) := fixed j
  have left := (Code.sound l).subst fixed
  have right := (Code.sound (both r k)).subst fixed
  simp only [observe,call, report, vec, vector, cons, record, row, family, succ, key,
    Term.subst, Term.subst_weaken, decl, Code.lift_fixed _ fixed] at left right
  exact left.trans ((Mixed.Conv.app .one (.refl _) ih).trans right)

private theorem evaluate (ok : s.equations c ds = true) (a : T n) (f : Nat → T n)
    (xs : Rows) (p : Bool) :
    let i := c.num xs.length
    let t := c.encode a f xs
    Mixed.Conv ds.program (s.observe c a i t p) (report c a i (accepts p xs) t) := by
  induction xs generalizing p with
  | nil => exact ends ok a p
  | cons z xs ih =>
    obtain ⟨b,x⟩ := z
    exact advance ok a (c.num xs.length) (f x) (c.encode a f xs) p b _ (ih b)

variable (s c)

private def context : Locals width 3 :=
  .push Code.indexed (c.vec (.var 1) (.var 0))

def typed (ds : Library width) :=
  Template.check ds (context c) (s.observe c (.var 2) (.var 1) (.var 0) false)
    (c.row (c.vec (.var 2) (.var 1))) (Budget.single 0)

/-- Finite obligations on scan and equality. The open vector test
charges only the vector. None of the checks depends on input length. -/
def laws (ds : Library width) := Template.identity ds && s.typed c ds && s.equations c ds

def holds (a i t : T n) :=
  Template.idTy (c.row (c.vec a i)) (s.observe c a i t false) (report c a i true t)

def witness (a i t : T n) :=
  Template.refl (c.row (c.vec a i)) (report c a i true t)

variable {c} {l : Locals width n} {a i out : T n}

private theorem observeTyped (ok : s.typed c ds = true)
    (v : Valid ds l) (ha : Typing ds l a (.univ 0)) (hi : Typing ds l i nat)
    (ht : Typing ds l out (c.vec a i)) :
    Typing ds l (s.observe c a i out false) (c.row (c.vec a i)) := by
  have p := indexedInst v ha hi
  have z := p.push (a := c.vec (.var 1) (.var 0)) (x := out) (by
    simp only [vec,vector,row,family,Term.subst,Term.subst_weaken,p.key]
    exact ht)
  have k := z.typed (Template.sound ok).2.2.1
  simp only [observe,call,vec,vector,row,family,Term.subst,Term.subst_weaken,z.key,
    z.lift] at k
  exact k

/-- The actual scan returns the same vector. Its flag is On exactly
for pairwise ordered keys, by `faithful`. No payload typing is needed. -/
theorem observes (ok : s.laws c ds = true) (a : T n) (f : Nat → T n) (xs : Rows) :
    let i := c.num xs.length
    let t := c.encode a f xs
    Mixed.Conv ds.program (s.observe c a i t false) (report c a i (accepts false xs) t) :=
  evaluate (Bool.and_eq_true_iff.mp ok).2 a f xs false

private theorem observesAt (ok : s.laws c ds = true) (a : T n) (f : Nat → T n) (xs : Rows)
    (go : Mixed.Steps ds.program out (c.encode a f xs)) :
    Mixed.Conv ds.program (s.observe c a (c.num xs.length) out false)
      (report c a (c.num xs.length) (accepts false xs) out) :=
  .trans (.app .one (.app .one (.refl _) go.conv) (.refl _))
    ((s.observes ok a f xs).trans (.app .one (.refl _) go.conv.symm))

/-- Attach the proof to any expression reducing to a sorted encoding.
The original expression occurs on both sides of the internal equality. -/
theorem certify (basic : c.basic ds = true) (ok : s.laws c ds = true)
    (v : Valid ds l) (ha : Typing ds l a (.univ 0)) (f : Nat → T n) (xs : Rows)
    (call : Typing ds l out (c.vec a (c.num xs.length)))
    (go : Mixed.Steps ds.program out (c.encode a f xs))
    (sorted : xs.Pairwise (fun x y => x.1.toNat ≤ y.1.toNat)) :
    Judgment ds l (witness c a (c.num xs.length) out)
      (s.holds c a (c.num xs.length) out) Budget.empty := by
  have e := s.observesAt ok a f xs go
  rw [(faithful xs).mpr sorted] at e
  simp only [laws,Bool.and_eq_true] at ok
  obtain ⟨⟨idOk,obs⟩,_⟩ := ok
  have hi := c.numTyped basic v xs.length
  have vecTy := c.vecTyped basic v ha hi
  exact Template.witness idOk v (c.rowTyped basic v vecTy)
    (s.observeTyped obs v ha hi call) (c.recordTyped basic v vecTy true call) e

theorem checked (basic : c.basic ds = true) (ok : s.laws c ds = true)
    (v : Valid ds l) (ha : Typing ds l a (.univ 0)) (f : Nat → T n) (xs : Rows)
    (call : Typing ds l out (c.vec a (c.num xs.length)))
    (go : Mixed.Steps ds.program out (c.encode a f (ordered xs))) :
    Judgment ds l (witness c a (c.num xs.length) out)
      (s.holds c a (c.num xs.length) out) Budget.empty := by
  rw [(correct xs).2.1.length_eq] at call ⊢
  exact s.certify basic ok v ha f (ordered xs) call go (correct xs).1

open Dispatch

private theorem flag (load : ds.load = true) (idHead : Mixed.lookup ds.program 22 = none)
    (pairHead : Mixed.lookup ds.program c.pack = none) (distinct : c.off ≠ c.onKey) (b : Bool)
    (h : Mixed.Conv ds.program
      (Template.idTy (c.row (c.vec a i)) (report c a i b out) (report c a i true out))
      (Template.idTy (c.row (c.vec a i)) (report c a i true out) (report c a i true out))) :
    b = true := by
  let ty := c.row (c.vec a i)
  let y := report c a i true out
  have idArgs := (Mixed.Conv.apps_inj (Mixed.disjoint load) idHead idHead
    (xs := [(.zero,ty),(.zero,report c a i b out),(.zero,y)])
    (ys := [(.zero,ty),(.zero,y),(.zero,y)]) h).2
  have e : Mixed.Conv ds.program (report c a i b out) y := by
    cases idArgs with | cons _ p =>
      cases p with | cons h _ => exact h
  cases b
  · have pairArgs := (Mixed.Conv.apps_inj (Mixed.disjoint load) pairHead pairHead
      (xs := [(.zero,key c.bit),(.zero,c.family (c.vec a i)),(.one,key c.off),(.one,out)])
      (ys := [(.zero,key c.bit),(.zero,c.family (c.vec a i)),(.one,key c.onKey),(.one,out)]) e).2
    have normal (j : Fin width) : Mixed.Marked.Normal ds.program (key (n := n) j) := by
      intro _ step
      cases step with | root r => contradiction
    cases pairArgs with | cons _ p =>
      cases p with | cons _ p =>
        cases p with | cons u _ =>
          have k := Mixed.Checker.unique load (normal c.off) (normal c.onKey) u
          exact False.elim (distinct (head_inj (n := n) (i := c.off) (j := c.onKey)
            (xs := []) (ys := []) k).1)
  · rfl

/-- The converse also needs rigid Id and Pack heads, so conversion
determines their arguments, and distinct Off and On declarations. With
these prelude facts the proposed proof works exactly for sorted words. -/
theorem exactProof (basic : c.basic ds = true) (ok : s.laws c ds = true)
    (idHead : Mixed.lookup ds.program 22 = none) (pairHead : Mixed.lookup ds.program c.pack = none)
    (distinct : c.off ≠ c.onKey)
    (v : Valid ds l) (ha : Typing ds l a (.univ 0)) (f : Nat → T n) (xs : Rows)
    (call : Typing ds l out (c.vec a (c.num xs.length)))
    (go : Mixed.Steps ds.program out (c.encode a f xs)) :
    Typing ds l (witness c a (c.num xs.length) out) (s.holds c a (c.num xs.length) out) ↔
      xs.Pairwise (fun x y => x.1.toNat ≤ y.1.toNat) := by
  refine ⟨fun h => ?_, fun hs => (s.certify basic ok v ha f xs call go hs).2.2.1⟩
  have idOk := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have vecTy := c.vecTyped basic v ha (c.numTyped basic v xs.length)
  have r := c.recordTyped basic v vecTy true call
  have p := Template.witness idOk v (c.rowTyped basic v vecTy) r r (.refl _)
  have load := Library.loaded p.1
  have q := s.observesAt ok a f xs go
  apply (faithful xs).mp
  apply flag (a := a) (i := c.num xs.length) (out := out) load idHead pairHead distinct
  exact .trans (.app .zero (.app .zero (.refl _) q.symm) (.refl _))
    (Mixed.Typed.unique (Mixed.Ready.ofValid v load) h p.2.2.1)

end Scan

def scan (s : Linea.Surface.Source) : Option Scan := do
  let t ← closed s "scan"
  let c ← code s
  return ⟨t, Scan.guess t c families⟩

end Tests.Sorting
