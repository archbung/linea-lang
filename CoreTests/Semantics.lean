import Linea.Core.DeclarationEquality
import CoreTests.Prelude
import Linea.Core
import Linea.Core.Mixed.LibraryFacts
import Linea.Core.Mixed.RealDataSound

namespace SemanticTests
open Tests.Prelude (width)
open Linea.Core.Semantics
open Linea.Core.Mixed.Marked (Declared)

namespace NumericIndex
open Linea.Core Linea.Core.Checker

def fam : Family 3 where
  key := ⟨0, 0⟩
  arity := 0
  params := .nil
  index := some (.univ 0)
  universeLevel := 1
  ctors := [⟨⟨1, 1⟩, .field .zero (.univ 0)
    (.field .one (.var 0) (.result (.atTerm (.var 1))))⟩]
  elim := ⟨2, 2⟩

def ds : Library 3 := Library.ofFamilies [fam]

theorem admitted : ds.admit = true := by decide +kernel

def T {n : Nat} (A : Term (3+n)) : Term (3+n) := .app .zero fam.key.term A

-- Γ = A:U₀, x:A, B:U₀
def src : Locals 3 3 := .push (.push (.push .empty (.univ 0)) (.var 0)) (.univ 0)
def pack : Term (3+3) := .app .one (.app .zero (.var (Slot.decl (n := 3) 1)) (.var 2)) (.var 1)
def srcUse : Budget 3 := fun j => if j = 1 then .one else .zero

-- Δ = B:U₀, w:T B
def dst : Locals 3 2 := .push (.push .empty (.univ 0)) (T (.var 0))
def motive : Term (3+2) :=
  .lam .zero (.univ 0) (.lam .zero (T (n := 3) (.var 0)) (.pi .zero (.univ 0) (.var 2)))
def method : Term (3+2) :=
  .lam .zero (.univ 0) (.lam .one (.var 0) (.lam .zero (.univ 0) (.var 1)))
def unpack : Term (3+2) :=
  .app .zero (.app .one (.app .zero (.app .one (.app .zero fam.elim.term motive) method)
    (.var 1)) (.var 0)) (.var 1)
def dstUse : Budget 2 := fun j => if j = 0 then .one else .zero

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem pack_judgment : Judgment ds src pack (T (.var 2)) srcUse :=
  accepted (r := tryCheck ds 12 src pack (T (.var 2)) srcUse) (by decide +kernel)

theorem unpack_judgment : Judgment ds dst unpack (.var 1) dstUse :=
  accepted (r := tryCheck ds 12 dst unpack (.var 1) dstUse) (by decide +kernel)

def replace : Fin 2 → Term (3+3) := Slot.cons pack (fun _ => .var 0)

def applied := unpack.subst (Subst.ofLocals (Nat.le_refl 3) replace)

-- Raw dispatch ignores B and exposes A,x to the method.
theorem equation : Mixed.Conv ds.program applied (.var 1) := by
  let m := method.subst (Subst.ofLocals (Nat.le_refl 3) replace)
  let rhs : Term (3+3) := .app .one (.app .zero m (.var 2)) (.var 1)
  have fire : Mixed.Step ds.program applied (.app .zero rhs (.var 0)) := .appL (.root rfl)
  exact (Mixed.Conv.red fire).trans ((Mixed.Conv.red (.appL (.appL .beta))).trans
    ((Mixed.Conv.red (.appL .beta)).trans (.red .beta)))

end NumericIndex

namespace GraphControl
open Domain

def U := atom (.u 0)

namespace Finite
def A := node .eq emp emp
def B := node .eq (atom .z) emp

theorem A_sm : H A U := enter (.eqty rfl)
theorem B_sm : H B U := enter (.eqty rfl)
theorem refl_A : H (atom .refl) A := pathH.mpr ⟨rfl, rfl⟩
theorem no_B (v) : ¬ H v B := by
  intro h
  have e : atom .z = emp := (pathH.mp h).1
  exact (congrFun e (.mark .z)).mp rfl

end Finite
end GraphControl

namespace GraphChecks
open Linea.Core Operations GraphCode
open Domain (D H atom Val app L R numeral enter raiseG)
open NumericIndex (fam)
open GraphControl (U)
open GraphControl.Finite (A B A_sm B_sm refl_A no_B)

def packet : fam.Ctor := ⟨⟨1,1⟩,.field .zero (.univ 0)
    (.field .one (.var 0) (.result (.atTerm (.var 1))))⟩

theorem small (e : Val 3) : Small 1 fam.ctors e := by
  intro c hc
  change c ∈ [packet] at hc
  rw [List.mem_singleton] at hc
  subst c
  refine ⟨enter (.uni rfl (by decide)), ?_⟩
  intro a ha
  change H a U at ha
  exact ⟨enter (raiseG ha.graph (fun _ h => by omega)),fun _ _ => trivial⟩

def value (k a x : D) := pair k (pair (atom .refl) (tag 0 (pack [a,x])))

theorem shape (e : Val 3) (b k a x : D) :
    H (value k a x) (code fam.ctors e b) ↔ k = numeral 1 ∧ b = a ∧ H a U ∧ H x a := by
  rw [decode (small e)]
  constructor
  · rintro ⟨c,j,p,hj,ha,eq⟩
    change [packet][j]? = some c at hj
    cases j with
    | succ j => simp at hj
    | zero =>
      change some packet = some c at hj
      cases hj
      obtain ⟨a',_,ha',⟨x',_,hx',⟨hb,rfl⟩,rfl⟩,rfl⟩ := ha
      have ea : a = a' := congrArg (fun w => L (R (R (R w)))) eq
      have ex : x = x' := congrArg (fun w => L (R (R (R (R w))))) eq
      subst a'
      subst x'
      exact ⟨congrArg L eq,hb,ha',hx'⟩
  · rintro ⟨hk,hb,ha,hx⟩
    subst k
    subst b
    exact ⟨packet,0,pack [a,x],rfl,⟨a,_,ha,⟨x,_,hx,⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩

theorem actual (e : Val 3) (b a x : D) :
    H (app (app (ctor fam packet) a) x) (code fam.ctors e b) ↔ b = a ∧ H a U ∧ H x a := by
  have hw : app (app (ctor fam packet) a) x = value (numeral 1) a x :=
    bundled [a,x] (makeCont packet.fields (pos fam packet))
  rw [hw,shape]
  simp

theorem controls (e : Val 3) :
    H (app (app (ctor fam packet) A) (atom .refl)) (code fam.ctors e A) ∧
    ¬ H (app (app (ctor fam packet) A) (atom .refl)) (code fam.ctors e B) ∧
    ¬ H (value (numeral 2) A (atom .refl)) (code fam.ctors e A) := by
  refine ⟨(actual _ _ _ _).mpr ⟨rfl,A_sm,refl_A⟩,?_,?_⟩
  · intro h
    exact no_B _ (((actual _ _ _ _).mp h).1.symm ▸ refl_A)
  · intro h
    have bad : 2 = 1 := Domain.injectiveNum ((shape _ _ _ _ _).mp h).1
    contradiction

open NumericIndex (ds admitted equation unpack_judgment pack_judgment)
open Domain (push)

abbrev g := Mixed.Real.vals ds

theorem real : Real ds.types g := Mixed.Real.real admitted

theorem familyAt (b : D) : app (g 2) b = code fam.ctors g b := by
  have hf : g 2 = GraphBuild.interp fam g :=
    Mixed.Real.family admitted (F := fam) ⟨_,.head _,rfl⟩
  rw [hf]
  exact GraphBuild.forkRead laws fam.ctors g b

theorem shared (b a x : D) :
    H (app (app (g 1) a) x) (app (g 2) b) ↔ b = a ∧ H a U ∧ H x a := by
  have hc : g 1 = ctor fam packet :=
    Mixed.Real.constructor (Library.loaded admitted) (F := fam) ⟨_,.head _,rfl⟩ (c := packet) (.head _)
  rw [hc,familyAt,actual]

theorem raw (b a x : D) :
    den NumericIndex.applied (push (push (push g a) x) b) = x :=
  Mixed.Graph.conversion (Library.loaded admitted)
    ((((Mixed.Real.pinned (ds := ds) (codes := Mixed.Real.codes ds)).push a).push x).push b) equation

theorem typedPack (a x b : D) (ha : H a U) (hx : H x a) (hb : H b U) :
    H (den NumericIndex.pack (push (push (push g a) x) b)) (app (g 2) a) :=
  Mixed.Real.fundamental (Library.loaded admitted) pack_judgment.2.2.1
    ((((Mixed.Real.pinned (ds := ds) (codes := Mixed.Real.codes ds)).push a).push x).push b)
    (((real.push (a := .univ 0) ha).push (a := .var 0) hx).push (a := .univ 0) hb)

theorem typedUnpack (b w : D) (hb : H b U) (hw : H w (app (g 2) b)) :
    H (den NumericIndex.unpack (push (push g b) w)) b :=
  Mixed.Real.fundamental (Library.loaded admitted) unpack_judgment.2.2.1
    (((Mixed.Real.pinned (ds := ds) (codes := Mixed.Real.codes ds)).push b).push w)
    ((real.push (a := .univ 0) hb).push (a := NumericIndex.T (.var 0)) hw)

theorem separates :
    let w := app (app (g 1) A) (atom .refl)
    H w (app (g 2) A) ∧
    H (den NumericIndex.unpack (push (push g A) w)) A ∧
    ¬ H w (app (g 2) B) ∧
    den NumericIndex.applied (push (push (push g A) (atom .refl)) B) = atom .refl ∧
    ¬ H (atom .refl) B := by
  have hw := (shared A A (atom .refl)).mpr ⟨rfl,A_sm,refl_A⟩
  refine ⟨hw,typedUnpack _ _ A_sm hw,?_,raw _ _ _,no_B _⟩
  intro h
  exact no_B _ (((shared _ _ _).mp h).1.symm ▸ refl_A)

end GraphChecks

/-! A shared-valuation replay of the two-child constructor from
CoreTests/LiteralStrengthening. The second child and result use f x,
where f is introduced after the first child. -/
namespace GraphTree
open Linea.Core GraphCode GraphBuild GraphStable Operations
open Domain (D H app atom node emp lam L R Val push beta numeral Cont)

def tip : Constructor 4 true 1 :=
  ⟨⟨1,1⟩, .field .one (.var 0) (.result (.atTerm (.var 0)))⟩

def branch : Constructor 4 true 1 :=
  ⟨⟨2,2⟩, .field .one (.var 0) (.child .one (.atTerm (.var 0))
    (.field .many (.pi .one (.var 2) (.var 3))
      (.child .zero (.atTerm (.app .one (.var 0) (.var 2)))
        (.result (.atTerm (.app .one (.var 1) (.var 3)))))))⟩

def tree : Family 4 :=
  ⟨⟨0,0⟩,1,.snoc .nil (.univ 0), some (.var 0),0,[tip,branch],⟨3,3⟩,.one,[]⟩

def ds : Library 4 := Library.ofFamilies [tree]

theorem admitted : ds.admit = true := by decide +kernel

def g : Val 4 := Mixed.Real.vals ds
def atIndex (A i : D) : D := app (app (g (Slot.decl (n := 0) tree.key.level)) A) i
def E (A : D) := push g A

variable {A : D} (ha : H A (atom (.u 0)))

theorem small (ha : H A (atom (.u 0))) : Small 0 tree.ctors (E A) := by
  apply Mixed.Real.small (g := g) (a := ⟨⟨0, []⟩,tree⟩) admitted (.head _)
  · exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  · exact .snoc .nil ha

include ha in
theorem evaluatedAt (i : D) : atIndex A i = code tree.ctors (E A) i := by
  have fit : GraphBase.Fits g tree.params (E A) := .snoc .nil ha
  have head : g (Slot.decl (n := 0) tree.key.level) = interp tree g :=
    Mixed.Real.family admitted (F := tree) ⟨_,.head _,rfl⟩
  rw [atIndex, head]
  have eq : app (interp tree g) A = lam (code tree.ctors (E A)) := evaluated laws tree fit
  rw [eq]
  exact beta (laws.codeCont tree.ctors (.cst (E A)) .id) _

def leaf (i : D) := make tip.fields 0 (pair i (atom .refl))
def forkAt (x l f r : D) := make branch.fields 1 (pair x (pair l (pair f (pair r (atom .refl)))))

def arrow (A : D) := node .pi A (lam fun _ => A)

inductive Tree (A : D) : D → D → Prop where
  | leaf {i} : H i A → Tree A i (GraphTree.leaf i)
  | fork {x l f r} : H x A → Tree A x l → H f (arrow A) →
      Tree A (app f x) r → Tree A (app f x) (forkAt x l f r)

private theorem layer {C : D → D → Prop} (child : ∀ i w, C i w → Tree A i w)
    (c : Constructor 4 true 1) (j : Nat) (i p : D)
    (sel : tree.ctors[j]? = some c) (args : Args C c.fields (E A) i p) :
    Tree A i (make c.fields j p) := by
  match j with
  | 0 =>
    have hc : tip = c := Option.some.inj sel
    subst c
    obtain ⟨x,q,hx,⟨hi,hq⟩,rfl⟩ := args
    subst i q
    exact .leaf hx
  | 1 =>
    have hc : branch = c := Option.some.inj sel
    subst c
    obtain ⟨x,q,hx,⟨l,t,hl,⟨f,u,hf,⟨r,v,hr,⟨hi,hv⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := args
    subst i v
    exact .fork (f := f) (x := x) hx (child _ _ hl) hf (child _ _ hr)
  | k+2 => contradiction

include ha in
theorem decode (i w : D) : H w (atIndex A i) ↔ Tree A i w := by
  rw [evaluatedAt ha]
  constructor
  · exact laws.inductionOn (small ha) (Tree A) (layer fun _ _ h => h.2) i w
  · intro t
    induction t with
    | @leaf x hx =>
      exact (laws.decode (small ha) _ _).mpr
        ⟨tip,0,_,rfl,⟨x,_,hx,⟨rfl,rfl⟩,rfl⟩,rfl⟩
    | @fork x l f r hx _ hf _ hl hr =>
      exact (laws.decode (small ha) _ _).mpr
        ⟨branch,1,_,rfl,⟨x,_,hx,⟨l,_,hl,⟨f,_,hf,⟨r,_,hr,⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩

theorem arrowH {f : D} (ha : H A (atom (.u 0))) :
    H f (arrow A) ↔ ∀ x, H x A → H (app f x) A := by
  have cod : ∀ x, H x A → H (app (lam fun _ => A) x) (atom (.u 0)) := by
    intro x _
    rw [beta (.cst _)]
    exact ha
  simpa only [arrow,Domain.F, Domain.dom, Domain.fam, beta (.cst _)] using
    (Domain.readG (t := f) (Domain.piG ha cod))

def spine (x : D) : Nat → D
  | 0 => leaf x
  | k+1 => forkAt x (leaf x) (lam id) (spine x k)

theorem countSpine (x : D) (k : Nat) : L (spine x k) = numeral (2*k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change plus (plus (numeral 1) (numeral 1)) (L (spine x k)) = _
    rw [GraphCode.plusNum, ih, GraphCode.plusNum]
    congr 1
    omega

include ha in
theorem depth {x : D} (hx : H x A) (k : Nat) :
    H (spine x k) (atIndex A x) ∧ L (spine x k) = numeral (2*k+1) := by
  refine ⟨(decode ha _ _).mpr ?_,countSpine _ _⟩
  induction k with
  | zero => exact .leaf hx
  | succ k ih =>
    have hf : H (lam id) (arrow A) := (arrowH ha).mpr fun x h => by
      rw [beta (f := id) .id]
      exact h
    have eq : app (lam id) x = x := beta .id x
    have hr : Tree A (app (lam id) x) (spine x k) := eq.symm ▸ ih
    have t := Tree.fork hx (.leaf hx) hf hr
    rw [eq] at t
    exact t

theorem distinct {x : D} {j k : Nat} (h : spine x j = spine x k) : j = k := by
  have eq := congrArg L h
  rw [countSpine, countSpine] at eq
  have := Domain.injectiveNum eq
  omega

theorem leafIndex {i x : D} (h : Tree A i (leaf x)) : i = x := by
  generalize eq : leaf x = w at h
  cases h with
  | leaf => exact (congrArg (fun z => L (R (R (R z)))) eq).symm
  | fork =>
    have bad : atom (.lit false) = atom (.lit true) :=
      congrArg (fun z => L (R (R z))) eq
    simp [atom,Domain.node_eq] at bad

theorem secondChild {x l f r i : D} (h : Tree A i (forkAt x l f r)) :
    Tree A (app f x) r ∧ i = app f x := by
  generalize eq : forkAt x l f r = w at h
  cases h with
  | leaf =>
    have bad : atom (.lit true) = atom (.lit false) :=
      congrArg (fun z => L (R (R z))) eq
    simp [atom,Domain.node_eq] at bad
  | @fork y a u t _ _ _ ht =>
    have ex : x = y := congrArg (fun z => L (R (R (R (R z))))) eq
    have ef : f = u := congrArg (fun z => L (R (R (R (R (R (R z))))))) eq
    have er : r = t := congrArg (fun z => L (R (R (R (R (R (R (R z)))))))) eq
    rw [ex,ef,er]
    exact ⟨ht,rfl⟩

include ha in
/-- A constant f can make the two indices unequal. Substituting the first
child at the second position would violate the result of decoding. -/
theorem changed {x y : D} (hx : H x A) (hy : H y A) (ne : y ≠ x) :
    H (forkAt x (leaf x) (lam fun _ => y) (leaf y)) (atIndex A y) ∧
    ¬ H (forkAt x (leaf x) (lam fun _ => y) (leaf x)) (atIndex A y) := by
  rw [decode ha,decode ha]
  constructor
  · have hf : H (lam fun _ => y) (arrow A) := (arrowH ha).mpr fun _ _ => by
      rw [beta (.cst _)]
      exact hy
    have eq : app (lam fun _ => y) x = y := beta (.cst _) x
    have hr : Tree A (app (lam fun _ => y) x) (leaf y) := by
      rw [eq]
      exact .leaf hy
    have t := Tree.fork hx (.leaf hx) hf hr
    rw [eq] at t
    exact t
  · intro h
    exact ne ((secondChild h).2.trans (leafIndex (secondChild h).1))

theorem bits :
    let x := atom (.lit false)
    let y := atom (.lit true)
    (∀ k, H (spine x k) (atIndex (atom .bit) x)) ∧
    H (forkAt x (leaf x) (lam fun _ => y) (leaf y)) (atIndex (atom .bit) y) ∧
    ¬ H (forkAt x (leaf x) (lam fun _ => y) (leaf x)) (atIndex (atom .bit) y) := by
  have h : H (atom .bit) (atom (.u 0)) := Domain.enter (.bit rfl)
  have hx : H (atom (.lit false)) (atom .bit) := Domain.bitH.mpr ⟨false,rfl⟩
  have hy : H (atom (.lit true)) (atom .bit) := Domain.bitH.mpr ⟨true,rfl⟩
  exact ⟨fun k => (depth h hx k).1,changed h hx hy (by simp [atom,Domain.node_eq])⟩

end GraphTree

namespace Bridge
open Linea.Core Linea.Core.Mixed.Canonical Linea.Core.Dispatch
variable {d n : Nat} {ds : Library d} {D : Family d}

theorem observe {x : Term d} {xs : Args d} (ok : ds.load = true) (mem : Declared ds D)
    (typed : Mixed.Typed ds (n := 0) ds.types x (applyArgs (head D.key.level) xs))
    (sn : Mixed.Marked.StronglyNormalizing ds.program (n := 0) x) :
    ∃ y, Mixed.Steps ds.program (n := 0) x y ∧ Mixed.Marked.Normal ds.program (n := 0) y ∧ Value D (n := 0) y := by
  obtain ⟨y,p,h⟩ := Checker.normalize ds (n := 0) x sn
  have v : Checker.Valid ds .empty := trivial
  have shape := Mixed.Canonical.classify ok (Mixed.preserve ok v typed p) rfl HEq.rfl h
  exact ⟨y,p,h,(shape.output ok (mem.family ok)).value ok mem⟩

theorem noEmpty {x : Term d} {xs : Args d} (ok : ds.load = true) (mem : Declared ds D)
    (empty : D.ctors = []) (sn : Checker.TypedSN ds) :
    ¬ Mixed.Typed ds (n := 0) ds.types x (applyArgs (head D.key.level) xs) := by
  intro h
  obtain ⟨_,_,_,c,hc,_⟩ := observe ok mem h (sn (l := .empty) trivial h)
  rw [empty] at hc
  cases hc

theorem weakenTrack {z qs} {x : Term (d+n)} (h : Track ds x z qs) :
    Track ds (n := n+1) x.weaken z qs := by
  cases h with
  | sort => exact .sort
  | @spine _ _ us _ _ _ slot eq =>
    rw [Term.weaken,Term.rename_eq_subst,apply_subst,head,Term.subst,Ren.fixed_succ]
    exact .spine slot (by rw [replace,List.map_map]; exact eq)

theorem weakenClass {x a : Term (d+n)} (h : Class ds x a) :
    Class ds (n := n+1) x.weaken a.weaken := by
  cases h with
  | lam e => exact .lam (e.rename Ren.fixed_succ)
  | spine tr sh e => exact .spine (weakenTrack tr) sh.weaken (e.rename Ren.fixed_succ)

theorem classifyWith {Γ : Context (d+n)} {x A : Term (d+n)} (ok : ds.load = true)
    (h : Mixed.Typed ds Γ x A) (good : ∀ i, Class ds (.var i) (Γ i))
    (nf : Mixed.Marked.Normal ds.program x) : Class ds x A := by
  induction h with
  | var => exact good _
  | univ | pi => exact .spine .sort .sort (.refl _)
  | lam => exact .lam (.refl _)
  | conv _ _ e ih _ => exact (ih good nf).conv e
  | app _ _ _ _ _ _ ih jh =>
    exact Class.apply ok (ih good (fun _ r => nf (.appL r))) (jh good (fun _ r => nf (.appR r))) nf

def ctx (d i : Nat) : Locals d 1 := .push .empty (.univ i)

theorem goodAt (ok : ds.load = true) (i : Nat) (j : Fin (d+1)) :
    Class ds (n := 1) (.var j) ((ctx d i).context ds.signature j) := by
  cases j using Fin.cases with
  | zero => exact .spine .sort .sort (.refl _)
  | succ j => exact weakenClass (globalSlot ok j)

theorem impossible {x : Term (d+1)} (ok : ds.load = true)
    (h : Class ds (n := 1) x (.var 0)) : False := by
  have normal : Mixed.Marked.Normal ds.program (n := 1) (.var 0) := by
    intro y e
    cases e with | root e => contradiction
  have clash {q a b} (e : Mixed.Conv ds.program (n := 1) (.pi q a b) (.var 0)) : False := by
    obtain ⟨_,p,r⟩ := e.join (Mixed.disjoint ok)
    obtain ⟨_,_,rfl,_⟩ := Mixed.pathPi p
    cases normal.stop r
  cases h with
  | lam e => exact clash e
  | spine tr sh e =>
    cases sh with
    | more | input => exact clash e
    | @sort _ i =>
      obtain ⟨_,p,r⟩ := e.join (Mixed.disjoint ok)
      have nf : Mixed.Marked.Normal ds.program (n := 1) (.univ i) := by
        intro y st
        cases st with | root e => contradiction
      cases (normal.stop r).trans (nf.stop p).symm
    | output =>
      obtain ⟨_,p,r⟩ := e.join (Mixed.disjoint ok)
      obtain ⟨_,eq,_⟩ := Mixed.steps_spine (tr.output.rigid ok) p
      have bad := congrArg (fun t => view (d := d) (n := 1) t []) ((normal.stop r).trans eq)
      rw [view_args] at bad
      contradiction

theorem noBottom (ok : ds.load = true) (sn : Checker.TypedSN ds) (i : Nat) (q : Grade)
    (t : Term d) : ¬ Mixed.Typed ds (n := 0) ds.types t (.pi q (.univ i) (.var 0)) := by
  intro ht
  have v : Checker.Valid ds (ctx d i) := ⟨trivial,i+1,.univ⟩
  have app : Checker.Typing ds (ctx d i) (.app q t.weaken (.var 0)) (.var 0) :=
    HasType.app (b := .var 0) .univ (.var (i := 0)) (ht.weaken (.univ i)) (.var (i := 0))
  obtain ⟨_,p,nf⟩ := Checker.normalize ds _ (sn v app)
  exact impossible ok (classifyWith ok (Mixed.preserve ok v app p) (goodAt ok i) nf)

end Bridge

namespace Observations
open Linea.Core Linea.Core.Dispatch

variable {d : Nat} {ds : Library d} {D : Family d} {t u f A B : Term d} {xs : Args d}

abbrev Closed (ds : Library d) := Checker.Typing ds (n := 0) .empty
abbrev NF (ds : Library d) := Mixed.Marked.Normal ds.program (n := 0)
abbrev Eqv (ds : Library d) := Mixed.Conv ds.program (n := 0)
abbrev spine (j : Fin d) (xs : Args d) := applyArgs (head (n := 0) j) xs

/-- Invert a constructor at its generated telescope. Each argument is checked
at the original domain after substituting all earlier actual arguments.
At the end the result must convert to the requested type. -/
inductive Read (ds : Library d) (P : Term d → Term d → Prop) (U : Term d) :
    Term d → Args d → Prop where
  | done {A : Term d} : Eqv ds A U → Read ds P U A []
  | more {t A : Term d} {q} {b : Term (d+1)} {xs} :
      Closed ds t A → NF ds t → P t A → Read ds P U (b.instantiate t) xs →
      Read ds P U (.pi q A b) ((q,t)::xs)

variable {P : Term d → Term d → Prop}

private theorem bound {x : Term d} {q : Grade} (h : (q,x) ∈ xs)
    (nf : NF ds (applyArgs f xs)) :
    NF ds x ∧ sizeOf x < sizeOf (applyArgs f xs) := by
  have le (g : Term d) (ys : Args d) (z : NF ds (applyArgs g ys)) :
      NF ds g ∧ sizeOf g ≤ sizeOf (applyArgs g ys) := by
    induction ys generalizing g with
    | nil => exact ⟨z,Nat.le_refl _⟩
    | cons p ys ih =>
      obtain ⟨n,s⟩ := ih (.app p.1 g p.2) z
      exact ⟨fun _ r => n (.appL r), Nat.le_trans (by simp; omega) s⟩
  induction xs generalizing f with
  | nil => contradiction
  | cons p xs ih =>
    rcases List.mem_cons.mp h with h|h
    · subst p
      obtain ⟨n,s⟩ := le (.app q f x) xs nf
      exact ⟨fun _ r => n (.appR r),Nat.lt_of_lt_of_le (by simp; omega) s⟩
    · exact ih (f := .app p.1 f p.2) h nf

private theorem invert {qs : List Grade} (ok : ds.load = true)
    (pr : Mixed.Principal ds (n := 0) ds.types f A)
    (sh : Canonical.Shape (n := 0) (.data D) qs A)
    (ty : Closed ds (applyArgs f xs) B) (gr : xs.map Prod.fst = qs)
    (args : ∀ q x, (q,x) ∈ xs → NF ds x ∧ ∀ a, Closed ds x a → P x a) :
    Read ds P B A xs := by
  induction xs generalizing f A qs with
  | nil => exact .done (pr.unique ty)
  | cons p xs ih =>
    obtain ⟨q,x⟩ := p
    subst qs
    cases sh with
    | more sh =>
      have w : Mixed.Ready ds (n := 0) ds.types :=
        Mixed.Ready.ofValid (l := .empty) (ds := ds) trivial ok
      have ht : Mixed.Has ds (n := 0) ds.types (applyArgs (.app q f x) xs) := ⟨_,ty⟩
      obtain ⟨hx,next⟩ := pr.advance w ht.head
      obtain ⟨n,k⟩ := args q x (.head _)
      exact .more hx n (k _ hx) (ih next (sh.sub (Subst.preserves_instantiate (d := d) (n := 0) x))
        ty rfl (fun _ _ m => args _ _ (.tail _ m)))

def Layer (ds : Library d) (D : Family d) (P : Term d → Term d → Prop) (t A : Term d) :=
  ∃ c ∈ D.ctors, ∃ ys, t = spine c.key.level ys ∧
    ys.map Prod.fst = ctorGrades D c ∧ Read ds P A (D.constructorType c) ys

theorem layer (ok : ds.load = true) (mem : Declared ds D)
    (h : Closed ds t (spine D.key.level xs)) (nf : NF ds t)
    (children : ∀ x : Term d, sizeOf x < sizeOf t → NF ds x → ∀ a, Closed ds x a → P x a) :
    Layer ds D P t (spine D.key.level xs) := by
  have val := ((Mixed.Canonical.classify ok h rfl HEq.rfl nf).output ok
    (mem.family ok)).value ok mem
  obtain ⟨c,hc,ys,rfl,gr⟩ := val
  have entry : (c.key,D.constructorType c) ∈ ds.entries :=
    by
      obtain ⟨a,ha,rfl⟩ := mem
      exact List.mem_flatMap.mpr ⟨_,ha,List.mem_append_left _ (.tail _ (List.mem_map.mpr ⟨c,hc,rfl⟩))⟩
  have pr : Mixed.Principal ds (n := 0) ds.types (head c.key.level) (D.constructorType c) := by
    have typed : ds.types (Slot.decl (n := 0) c.key.level) = _ := Mixed.entry (Mixed.ordered ok) entry
    rw [← typed]
    exact ⟨.var,fun k => k.var_inv⟩
  refine ⟨c,hc,ys,rfl,gr,?_⟩
  apply invert ok pr (Canonical.Shape.bind _ (Canonical.constructor c.fields (Canonical.base D))) h gr
  intro q x m
  obtain ⟨norm,small⟩ := bound m nf
  exact ⟨norm,children x small norm⟩

/-- Induct over all normal data arguments, including erased ones.
The motive can ask for a different family at each child. -/
theorem inductionOnData (ok : ds.load = true)
    (rule : ∀ E, Declared ds E → ∀ (x : Term d) ys,
      Layer ds E (fun u _ => ∀ F, Declared ds F → ∀ zs, Closed ds u (spine F.key.level zs) →
        P u (spine F.key.level zs)) x (spine E.key.level ys) → P x (spine E.key.level ys))
    {D : Family d} {t : Term d} {xs : Args d}
    (mem : Declared ds D) (h : Closed ds t (spine D.key.level xs)) (nf : NF ds t) :
    P t (spine D.key.level xs) := by
  apply rule D mem _ _
  apply layer ok mem h nf
  intro x small norm _ _ F m zs ty
  exact inductionOnData ok rule m ty norm
termination_by sizeOf t

abbrev Plain (ds : Library d) (D : Family d) := Layer ds D (fun _ _ => True)

theorem observe (ok : ds.load = true) (mem : Declared ds D)
    (h : Closed ds t (spine D.key.level xs)) (sn : Mixed.Marked.StronglyNormalizing ds.program (n := 0) t) :
    ∃ y, Mixed.Steps ds.program (n := 0) t y ∧ NF ds y ∧ Closed ds y (spine D.key.level xs) ∧
      Plain ds D y (spine D.key.level xs) := by
  obtain ⟨y,path,norm⟩ := Checker.normalize ds (n := 0) t sn
  have ty := Mixed.preserve ok (l := .empty) trivial h path
  exact ⟨y,path,norm,ty,layer ok mem ty norm (by intros; trivial)⟩

variable {j k i : Fin d} {ys : Args d}

/-- A constructor can only return at an index whose head is k.
Allows arbitrary parameter arity, argument grades, and dependencies. -/
inductive Forces (j k : Fin d) : {n : Nat} → Term (d+n) → Prop where
  | result {n} (ps zs : Args (d+n)) :
      Forces j k (.app .zero (applyArgs (head j) ps) (applyArgs (head k) zs))
  | binder {n} {q} {a : Term (d+n)} {b : Term (d+(n+1))} :
      Forces j k b → Forces j k (.pi q a b)

theorem Forces.sub {n m} {x : Term (d+n)} {s : Subst (d+n) (d+m)}
    (shape : Forces j k x) (fix : Fixed s) : Forces j k (x.subst s) := by
  induction shape generalizing m with
  | result ps zs =>
    rw [Term.subst,apply_subst,apply_subst,head,head,Term.subst,Term.subst,fix j,fix k]
    exact .result _ _
  | binder _ ih => exact .binder (ih fix.lift)

private theorem last (h : ArgsRel (Eqv ds) (xs ++ [(.zero,t)]) (ys ++ [(.zero,u)])) :
    Eqv ds t u := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => cases h with | cons e => exact e
    | cons _ ys => cases h with | cons _ z => cases ys <;> cases z
  | cons _ xs ih =>
    cases ys with
    | nil => cases h with | cons _ z => cases xs <;> cases z
    | cons _ ys => cases h with | cons _ z => exact ih z

theorem indexHead (ok : ds.load = true) (rigid : Mixed.lookup ds.program j = none)
    (shape : Forces j k (n := 0) A)
    (r : Read ds P (spine j (xs ++ [(.zero,t)])) A ys) :
    ∃ zs, Eqv ds (spine k zs) t := by
  induction r with
  | done e =>
    cases shape with
    | binder =>
      obtain ⟨_,p⟩ := Mixed.Marked.rigidHead ok rigid e
      obtain ⟨_,_,eq,_⟩ := Mixed.pathPi p
      have v := congrArg (fun t => view (d := d) (n := 0) t []) eq
      rw [view_args] at v
      contradiction
    | result ps zs =>
      have eq : Eqv ds (spine j (ps ++ [(.zero,spine k zs)]))
          (spine j (xs ++ [(.zero,t)])) := by
        unfold spine
        rw [Dispatch.append]
        exact e
      exact ⟨zs,last (eq.apps_inj (Mixed.disjoint ok) rigid rigid).2⟩
  | more _ _ _ _ ih =>
    cases shape with
    | binder h => exact ih (h.sub (Subst.preserves_instantiate (d := d) (n := 0) _))

/-- An omitted index is empty even if there are many constructors.
Only the proposed inhabitant needs to normalize. -/
theorem noIndex (ok : ds.load = true) (mem : Declared ds D)
    (rk : Mixed.lookup ds.program k = none) (ri : Mixed.lookup ds.program i = none) (diff : k ≠ i)
    (result : ∀ c ∈ D.ctors, Forces D.key.level k (n := 0) (D.constructorType c))
    (sn : Mixed.Marked.StronglyNormalizing ds.program (n := 0) t) :
    ¬ Closed ds t (spine D.key.level (xs ++ [(.zero,spine i ys)])) := by
  intro h
  obtain ⟨_,_,_,_,c,hc,_,_,_,r⟩ := observe ok mem h sn
  obtain ⟨_,e⟩ := indexHead ok (mem.family ok) (result c hc) r
  exact diff (e.apps_inj (Mixed.disjoint ok) rk ri).1

namespace Prelude

/- A literal table permits kernel reduction without evaluating the frontend
in the kernel. The regression below compares every field, including names,
indices, recursive markers, and alternative scrutiny modes. -/
abbrev T := Term width
abbrev key (i : Fin width) : Key width := ⟨i.val,i⟩
abbrev g (i : Fin width) : T := head (n := 0) i
abbrev globalAt {n} (i : Fin width) : Term (width+n) := head i

def emptyF : Family width :=
  ⟨key 0,0,.nil,none,0,[],key 1,.one,[(key 2,.many)]⟩
def unitF : Family width :=
  ⟨key 3,0,.nil,none,0,[⟨key 4,.result .none⟩],key 5,.one,[(key 6,.many),(key 7,.zero)]⟩
def bitF : Family width :=
  ⟨key 8,0,.nil,none,0,[⟨key 9,.result .none⟩,⟨key 10,.result .none⟩],
    key 11,.one,[(key 12,.many)]⟩
def natF : Family width :=
  ⟨key 13,0,.nil,none,0,[⟨key 14,.result .none⟩,
    ⟨key 15,.child .one .none (.result .none)⟩],key 16,.one,[(key 17,.many)]⟩
abbrev small : Parameters width 1 := .snoc .nil (.univ 0)
def sigmaF : Family width :=
  ⟨key 18,2,.snoc small (.pi .zero (.var 0) (.univ 0)),none,0,
    [⟨key 19,.field .one (.var 1) (.field .one (.app .zero (.var 1) (.var 0)) (.result .none))⟩],
    key 20,.one,[(key 21,.many)]⟩
def idF : Family width :=
  ⟨key 22,2,.snoc small (.var 0),some (.var 1),0,
    [⟨key 23,.result (.atTerm (.var 0))⟩],key 24,.one,[(key 25,.many),(key 26,.zero)]⟩
def urF : Family width :=
  ⟨key 27,1,small,none,0,[⟨key 28,.field .many (.var 0) (.result .none)⟩],
    key 29,.one,[(key 30,.many)]⟩
def listF : Family width :=
  ⟨key 31,1,small,none,0,[⟨key 32,.result .none⟩,
    ⟨key 33,.field .one (.var 0) (.child .one .none (.result .none))⟩],
    key 34,.one,[(key 35,.many)]⟩
def vecF : Family width :=
  ⟨key 36,1,small,some (globalAt 13),0,[⟨key 37,.result (.atTerm (globalAt 14))⟩,
    ⟨key 38,.field .zero (globalAt 13) (.field .one (.var 1)
      (.child .one (.atTerm (.var 1)) (.result (.atTerm (.app .one (globalAt 15) (.var 2))))))⟩],
    key 39,.one,[(key 40,.many)]⟩
def finF : Family width :=
  ⟨key 41,0,.nil,some (g 13),0,[
    ⟨key 42,.field .zero (g 13) (.result (.atTerm (.app .one (globalAt 15) (.var 0))))⟩,
    ⟨key 43,.field .zero (g 13) (.child .one (.atTerm (.var 0))
      (.result (.atTerm (.app .one (globalAt 15) (.var 1)))))⟩],
    key 44,.one,[(key 45,.many)]⟩
def treeF : Family width :=
  ⟨key 46,1,small,some (globalAt 13),0,[
    ⟨key 47,.field .zero (globalAt 13) (.field .one (.var 1) (.result (.atTerm (.var 1))))⟩,
    ⟨key 48,.field .zero (globalAt 13) (.child .one (.atTerm (.var 0))
      (.child .one (.atTerm (.var 1)) (.result (.atTerm (.app .one (globalAt 15) (.var 2))))))⟩],
    key 49,.one,[(key 50,.many)]⟩

def pairF : Family width :=
  ⟨key 51,2,.snoc small (.univ 0),none,0,
    [⟨key 52,.field .one (.var 1) (.field .one (.var 1) (.result .none))⟩],
    key 53,.one,[(key 54,.many)]⟩

-- Origins count declarations, including intervening definitions. Each
-- polymorphic block records all of its zero-level arguments.
def table : Library width :=
  [.data ⟨⟨0,[]⟩,emptyF⟩, .data ⟨⟨1,[]⟩,unitF⟩, .data ⟨⟨2,[]⟩,bitF⟩,
   .data ⟨⟨4,[]⟩,natF⟩, .data ⟨⟨5,[0,0]⟩,sigmaF⟩, .data ⟨⟨6,[0]⟩,idF⟩,
   .data ⟨⟨7,[0]⟩,urF⟩, .data ⟨⟨8,[0]⟩,listF⟩, .data ⟨⟨10,[0]⟩,vecF⟩,
   .data ⟨⟨13,[]⟩,finF⟩, .data ⟨⟨14,[0]⟩,treeF⟩, .data ⟨⟨15,[0,0]⟩,pairF⟩]

section
def matchesSource : Bool := Id.run do
  let .ok src := Linea.Library.preludeFile | return false
  if h : src.size = width then
    return decide ((h ▸ src.env.library : Library width) = table)
  return false

#guard matchesSource
end

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem admitted : table.admit = true := by decide +kernel

end Prelude
end Observations

namespace Observations.Prelude
open Linea.Core Linea.Core.Dispatch

abbrev Typing := Closed table
abbrev SN := Checker.TypedSN table
theorem loaded : table.load = true := Library.loaded admitted

variable {x y A t : T}

theorem noEmpty (sn : SN) : ¬ Typing t (g 0) :=
  Bridge.noEmpty (D := emptyF) (xs := []) loaded ⟨_,.head _,rfl⟩ rfl sn

theorem noBottom (sn : SN) (i : Nat) (q : Grade) :
    ¬ Typing t (.pi q (.univ i) (.var 0)) :=
  Bridge.noBottom loaded sn i q t

theorem finMem : Declared table finF :=
  ⟨⟨⟨13,[]⟩,finF⟩, by simp [table], rfl⟩

theorem finSucc (c : finF.Ctor) (m : c ∈ finF.ctors) :
    Forces finF.key.level 15 (n := 0) (finF.constructorType c) := by
  rcases List.mem_cons.mp m with rfl | m
  · exact .binder (.result [] [(.one,.var 0)])
  · cases List.mem_singleton.mp m
    exact .binder (.binder (.result [] [(.one,.var 1)]))

abbrev fin (x : T) : T := .app .zero (g 41) x

theorem noFinZero (sn : SN) : ¬ Typing t (fin (g 14)) := by
  intro h
  exact noIndex (k := 15) (i := 14) (xs := []) (ys := []) loaded finMem rfl rfl
    (by decide) finSucc (sn (l := .empty) trivial h) h

theorem idMem : Declared table idF :=
  ⟨⟨⟨6,[0]⟩,idF⟩, by simp [table], rfl⟩

abbrev identityType (A x y : T) : T := spine 22 [(.zero,A),(.zero,x),(.zero,y)]
abbrev reflAt (A x : T) : T := spine 23 [(.zero,A),(.zero,x)]

theorem identity (h : Typing t (identityType A x y))
    (sn : Mixed.Marked.StronglyNormalizing table.program (n := 0) t) :
    Eqv table x y ∧ ∃ B z, Mixed.Steps table.program (n := 0) t (reflAt B z) ∧
      NF table (reflAt B z) ∧ Eqv table B A ∧ Eqv table z x := by
  obtain ⟨u,path,norm,_,c,hc,ys,rfl,gr,r⟩ := observe (xs := [(.zero,A),(.zero,x),(.zero,y)])
    loaded idMem h sn
  cases List.mem_singleton.mp hc
  change ys.map Prod.fst = [.zero,.zero] at gr
  rcases ys with _ | ⟨⟨q,B⟩,_|⟨⟨p,z⟩,_|_⟩⟩ <;> simp at gr
  obtain ⟨rfl,rfl⟩ := gr
  cases r with
  | more _ _ _ r =>
    cases r with
    | more _ _ _ r =>
      cases r with
      | done e =>
        change Eqv table (identityType (B.weaken.instantiate z) z z) (identityType A x y) at e
        rw [Term.instantiate_weaken] at e
        have b := (e.apps_inj (Mixed.disjoint loaded) rfl rfl).2
        cases b with
        | cons eB b =>
          cases b with
          | cons ex b =>
            cases b with
            | cons ey => exact ⟨ex.symm.trans ey,B,z,path,norm,eB,ex⟩

def numeral : Nat → T
  | 0 => g 14
  | k+1 => .app .one (g 15) (numeral k)

theorem natMem : Declared table natF :=
  ⟨⟨⟨4,[]⟩,natF⟩, by simp [table], rfl⟩

theorem numeralOfNormal {t : T} (ty : Typing t (g 13)) (nf : NF table t) :
    ∃ k, t = numeral k := by
  generalize eq : sizeOf t = k
  induction k using Nat.strongRecOn generalizing t with
  | ind k ih =>
    obtain ⟨c,hc,ys,rfl,gr,r⟩ := layer (P := fun _ _ => True) (xs := []) loaded natMem
      ty nf (by intros; trivial)
    rcases List.mem_cons.mp hc with rfl|hc
    · change ys.map Prod.fst = [] at gr
      cases List.map_eq_nil_iff.mp gr
      exact ⟨0,rfl⟩
    · cases List.mem_singleton.mp hc
      change ys.map Prod.fst = [.one] at gr
      rcases ys with _ | ⟨⟨q,x⟩,_|_⟩ <;> simp at gr
      subst q
      cases r with
      | more h n _ _ =>
        have small : sizeOf x < sizeOf (Term.app .one (g 15) x) := by simp; omega
        obtain ⟨k,e⟩ := ih (sizeOf x) (by rw [← eq]; exact small) h n rfl
        exact ⟨k+1,congrArg (Term.app .one (g 15)) e⟩

theorem nat (ty : Typing t (g 13)) (sn : Mixed.Marked.StronglyNormalizing table.program (n := 0) t) :
    ∃ k, Mixed.Steps table.program (n := 0) t (numeral k) ∧ NF table (numeral k) := by
  obtain ⟨_,path,nf,ty,_⟩ := observe (xs := []) loaded natMem ty sn
  obtain ⟨k,rfl⟩ := numeralOfNormal ty nf
  exact ⟨k,path,nf⟩

abbrev treeBit : T := spine 46 [(.zero,g 8),(.zero,numeral 1)]
abbrev tip (x : T) : T := spine 47 [(.zero,g 8),(.zero,g 14),(.one,x)]
abbrev fork (x y : T) : T :=
  spine 48 [(.zero,g 8),(.zero,g 14),(.one,tip x),(.one,tip y)]
abbrev original := fork (g 9) (g 10)
abbrev mirrored := fork (g 10) (g 9)

theorem trees : Typing original treeBit ∧ Typing mirrored treeBit ∧
    Typing (identityType treeBit original mirrored) (.univ 0) := by
  exact ⟨Library.check_term loaded rfl _,Library.check_term loaded rfl _,
    Library.check_term loaded rfl _⟩

theorem distinctTrees : ¬ Eqv table original mirrored := by
  intro e
  have a := (e.apps_inj (Mixed.disjoint loaded) rfl rfl).2
  cases a with
  | cons _ a =>
    cases a with
    | cons _ a =>
      cases a with
      | cons l =>
        have b := (l.apps_inj (Mixed.disjoint loaded) rfl rfl).2
        cases b with
        | cons _ b =>
          cases b with
          | cons _ b =>
            cases b with
            | cons x =>
              have d : Eqv table (spine 9 []) (spine 10 []) := x
              exact (by decide : (9 : Fin width) ≠ 10) (d.apps_inj (Mixed.disjoint loaded) rfl rfl).1

/-- Also rules out identification of computed results converting to these two values. -/
theorem swappedTree (sn : SN) (l : Eqv table x original) (r : Eqv table y mirrored) :
    ¬ Typing t (identityType treeBit x y) := by
  intro h
  have e := (identity h (sn (l := .empty) trivial h)).1
  exact distinctTrees (l.symm.trans (e.trans r))

theorem finiteTests : Typing (g 0) (.univ 0) ∧ Typing (fin (g 14)) (.univ 0) ∧
    Typing (.app .zero (g 42) (g 14)) (fin (numeral 1)) ∧
    Typing (.app .one (.app .zero (g 43) (numeral 1)) (.app .zero (g 42) (g 14)))
      (fin (numeral 2)) := by
  exact ⟨Library.check_term loaded rfl _,Library.check_term loaded rfl _,
    Library.check_term loaded rfl _,Library.check_term loaded rfl _⟩

/- The two programs differ only in the order of recursive answers.
Their typing, budgets and computation require no normalization premise. -/
open Linea.Core.Checker

def tree {n : Nat} (A k : Term (width+n)) : Term (width+n) :=
  .app .zero (.app .zero (globalAt 46) A) k

def motive : Term (width+1) :=
  .lam .zero (globalAt 13)
    (.lam .zero (tree (n := 2) (.var 1) (.var 0)) (tree (n := 3) (.var 2) (.var 1)))

def branch (swap : Bool) : Term (width+1) :=
  .lam .zero (globalAt 13)
   (.lam .zero (tree (n := 2) (.var 1) (.var 0))
   (.lam .one (tree (n := 3) (.var 2) (.var 1))
   (.lam .zero (tree (n := 4) (.var 3) (.var 2))
   (.lam .one (tree (n := 5) (.var 4) (.var 3))
     (.app .one (.app .one (.app .zero (.app .zero (globalAt (n := 6) 48) (.var 5)) (.var 4))
       (.var (if swap then 0 else 2))) (.var (if swap then 2 else 0)))))))

def program (swap : Bool) : T :=
  .lam .zero (.univ 0) (.app .many (.app .many
    (.app .zero (.app .zero (globalAt 49) (.var 0)) motive)
    (.app .zero (globalAt 47) (.var 0))) (branch swap))

def spec : T :=
  .pi .zero (.univ 0) (.pi .zero (g 13).weaken
    (.pi .one (tree (n := 2) (.var 1) (.var 0)) (tree (n := 3) (.var 2) (.var 1))))

def test (swap : Bool) : T :=
  .app .one (.app .zero (.app .zero (program swap) (g 8)) (numeral 1)) original

def equality := identityType treeBit (test false) (test true)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem checked (s : Bool) : Judgment table .empty (program s) spec Budget.empty := by
  apply accepted (r := tryCheck table 16 .empty (program s) spec Budget.empty)
  cases s <;> decide +kernel

theorem evaluation (s : Bool) : EqualAt table .empty (test s)
    (if s then mirrored else original) treeBit := by
  apply accepted (r := tryEqual table 16 .empty (test s) (if s then mirrored else original) treeBit)
  cases s <;> decide +kernel

theorem reduction (s : Bool) :
    Mixed.Steps table.program (n := 0) (test s) (if s then mirrored else original) ∧
      NF table (if s then mirrored else original) := by
  have e : (search table (n := 0) (test s) 16).map Subtype.val =
      some (if s then mirrored else original) := by cases s <;> decide +kernel
  cases h : search table (n := 0) (test s) 16 with
  | none => rw [h] at e; contradiction
  | some y =>
    rw [h] at e
    have eq := Option.some.inj e
    rw [← eq]
    exact y.property

theorem formed : Typing equality (.univ 0) := by
  have h := accepted (r := tryCheck table 16 .empty equality (.univ 0) Budget.empty)
    (by decide +kernel)
  exact h.2.2.1

theorem mixed (sn : SN) :
    (∀ s, Judgment table .empty (program s) spec Budget.empty) ∧
    Typing equality (.univ 0) ∧ (∀ t, ¬ Typing t equality) :=
  ⟨checked,formed,fun _ => swappedTree sn (evaluation false).2.2.2.2 (evaluation true).2.2.2.2⟩

end Observations.Prelude

namespace Realized
open Linea.Core Operations GraphBase
open Domain (H D Val atom node app lam beta enter pathH push)

/- Membership of every slot does not imply the equations, even on a
closed quantitative judgment. Take Bit at level 3 and collapse both
constructors to the sole element of a singleton type. -/
namespace Arbitrary

def bit : Family 4 :=
  ⟨⟨0,0⟩,0,.nil,none,3,[⟨⟨1,1⟩,.result .none⟩,⟨⟨2,2⟩,.result .none⟩],⟨3,3⟩,.one,[]⟩

def ds : Library 4 := Library.ofFamilies [bit]

def motive : Term 4 := .lam .zero (.var 3) (.univ 2)
def bottom : Term 4 := .pi .zero (.univ 1) (.var 0)
def redex : Term 4 :=
  .app .one (.app .one (.app .one (.app .zero (.var 0) motive) bottom) (.univ 1)) (.var 1)

theorem admitted : ds.admit = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem typed : Checker.Judgment ds .empty (.univ 0) redex Fin.elim0 := by
  exact Checker.accepted (r := Checker.tryCheck ds 100 .empty (.univ 0) redex Fin.elim0)
    (by decide +kernel)

def unit := node .eq (atom .refl) (atom .refl)
def first := lam fun _ => lam fun x => lam fun _ => lam fun _ => x

def env (i : Fin 4) : D :=
  if i.val = 0 then first else if i.val = 3 then unit else atom .refl

theorem pick (m x y v : D) : app (app (app (app first m) x) y) v = x := by
  rw [first,beta (.cst _),beta (by exact .abs fun _ => .abs fun _ => .id),
    beta (.cst _),beta (.cst _)]

theorem real : Real ds.types env := by
  have uu : H unit (atom (.u 3)) := enter (.eqty rfl)
  have one : H (atom .refl) unit := pathH.mpr ⟨rfl,rfl⟩
  intro i
  have split : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases split with rfl | rfl | rfl | rfl
  · have prior : Prior ds.types env (0 : Fin 4).rev := by
      intro i h
      have q : i = 1 ∨ i = 2 ∨ i = 3 := by simp [Fin.rev] at h; omega
      rcases q with rfl | rfl | rfl
      · exact one
      · exact one
      · exact uu
    obtain ⟨scope,_,h⟩ := Mixed.Real.sorted_entry (Library.loaded admitted) 0
    have formed := GraphTypes.literal (d := 4) (n := 0) h (Within.scope scope)
      (e := env) (fun k hk => prior k ((Library.earlier_slot _ _).mp hk))
    have s : Sorted (den bit.eliminatorType env) :=
      Domain.raiseG formed.graph (fun _ _ => trivial)
    change H first (den bit.eliminatorType env)
    refine piIntro s fun m _ sm => piIntro sm fun x hx sx =>
      piIntro sx fun y _ sy => piIntro sy fun v hv _ => ?_
    obtain ⟨_,rfl⟩ := pathH.mp (show H v unit from hv)
    change H (app (app (app (app first m) x) y) (atom .refl)) (app m (atom .refl))
    rw [pick]
    exact hx
  · exact one
  · exact one
  · exact uu

theorem fails : ¬ H (den (.univ 0) env) (den redex env) := by
  change ¬ H _ (app (app (app (app first (den motive env)) (den bottom env))
    (atom (.u 1))) (atom .refl))
  rw [pick]
  intro h
  let zero := node .eq (atom (.lit false)) (atom (.lit true))
  have hz : H zero (den (.univ 1) env) := enter (.eqty rfl)
  have bad := piApply (a := .univ 1) (b := .var 0) (q := .zero) h hz
  have e := (pathH.mp (show H _ zero from bad)).1
  simp [atom,Domain.node_eq] at e

/-- The generated iota equation and the always-first operation disagree. -/
theorem wrongEquation :
    Mixed.Conv ds.program (n := 0) redex (.univ 1) ∧ den redex env ≠ den (.univ 1) env := by
  refine ⟨.red (.root rfl), ?_⟩
  intro eq
  apply fails
  rw [eq]
  exact enter (.uni rfl (by decide))

theorem counterexample :
    Checker.Judgment ds .empty (.univ 0) redex Fin.elim0 ∧
    Real ds.types env ∧ ¬ H (den (.univ 0) env) (den redex env) :=
  ⟨typed,real,fails⟩

end Arbitrary

variable {d : Nat} {ds : Library d} {F : Family d}

open GraphCode

/-- Read every interpreted declaration at its fitted parameters.
The full index is compared at the end of each possible telescope. -/
theorem layer (ok : ds.admit = true) (m : Declared ds F) {e : Val (d+F.arity)}
    (fit : Fits (Mixed.Real.vals ds) F.params e) (i w : D) :
    H w (if F.index.isSome then app (den (F.head F.key) e) i else den (F.head F.key) e) ↔
      ∃ (c : F.Ctor) (j : Nat) (p : D), F.ctors[j]? = some c ∧
        Args (Members F.ctors e) c.fields e (if F.index.isSome then i else atom .refl) p ∧
        w = make c.fields j p := by
  rw [Mixed.Real.head ok m fit, GraphBuild.forkRead laws]
  exact decode (Mixed.Real.smallData ok m fit) _ _

/-- Constructor observations need no domain assumption on the supplied
values. Parameters are ignored, fields retained in introduction order. -/
theorem constructed (ok : ds.admit = true) (m : Declared ds F) (c : F.Ctor)
    (j : Nat) (posn : F.ctors[j]? = some c) (ps xs : List D)
    (hp : F.arity = ps.length) (hx : (Dispatch.fieldGrades c.fields).length = xs.length) :
    feed (feed (den (c.key.term (n := 0)) (Mixed.Real.vals ds)) ps) xs =
      make c.fields j (pack xs) := by
  rw [Key.term,den,Mixed.Real.constructor (Library.loaded ok) m (List.mem_of_getElem? posn),
      ctor,Mixed.Real.position (Library.loaded ok) m c j posn]
  rw (occs := .pos [1]) [hp]
  rw [hx,discarded,bundled xs (makeCont _ _)]

theorem injectTag {x y : D} {j k : Nat} (h : tag j x = tag k y) : j = k ∧ x = y := by
  induction j generalizing k with
  | zero =>
    cases k <;> simp [tag,pair,atom,Domain.node_eq] at *
    exact h
  | succ j ih =>
    cases k with
    | zero => simp [tag,pair,atom,Domain.node_eq] at h
    | succ k =>
      have eq := ih (k := k) (Domain.node_eq.mp h).2.2
      exact ⟨congrArg Nat.succ eq.1,eq.2⟩

theorem injectMake {n m : Nat} {b u : Bool} {fs : Fields d b n} {gs : Fields d u m}
    {x y : D} {j k : Nat} (h : make fs j x = make gs k y) : j = k ∧ x = y :=
  injectTag (Domain.node_eq.mp (Domain.node_eq.mp h).2.2).2.2

namespace Prelude
open Observations.Prelude

def env := Mixed.Real.vals table
def value (i : Fin width) := den (g i) env

theorem realized : Real table.types env := Mixed.Real.real admitted

theorem empty : Declared table emptyF :=
  ⟨⟨⟨0,[]⟩,emptyF⟩, by simp [table], rfl⟩
theorem bit : Declared table bitF :=
  ⟨⟨⟨2,[]⟩,bitF⟩, by simp [table], rfl⟩

theorem emptyVoid {x} (h : H x (value 0)) : False := by
  obtain ⟨c,j,p,posn,_⟩ := (layer admitted empty .nil (atom .refl) x).mp h
  change ([] : List emptyF.Ctor)[j]? = some c at posn
  simp at posn

theorem noEmpty {t} (h : Typing t (g 0)) : False :=
  emptyVoid (Mixed.Real.closed admitted h)

theorem zeroNeSucc (x : D) : value 14 ≠ app (value 15) x := by
  let z : natF.Ctor := ⟨key 14,.result .none⟩
  let s : natF.Ctor := ⟨key 15,.child .one .none (.result .none)⟩
  have hz : value 14 = make z.fields 0 (pack []) := constructed admitted natMem z 0 rfl [] [] rfl rfl
  have hs : app (value 15) x = make s.fields 1 (pack [x]) :=
    constructed admitted natMem s 1 rfl [] [x] rfl rfl
  rw [hz,hs]
  exact fun eq => Nat.zero_ne_one (injectMake eq).1

theorem finZeroVoid {x} (h : H x (app (value 41) (value 14))) : False := by
  obtain ⟨c,j,p,posn,fields,_⟩ := (layer admitted finMem .nil (value 14) x).mp h
  rcases j with _|_|j
  · cases posn
    obtain ⟨n,_,_,⟨eq,_⟩,_⟩ := fields
    exact zeroNeSucc n eq
  · cases posn
    obtain ⟨n,_,_,⟨_,_,_,⟨eq,_⟩,_⟩,_⟩ := fields
    exact zeroNeSucc n eq
  · change ([] : List finF.Ctor)[j]? = some c at posn
    simp at posn

theorem noFinZero {t} (h : Typing t (fin (g 14))) : False :=
  finZeroVoid (Mixed.Real.closed admitted h)

theorem offNeOn : value 9 ≠ value 10 := by
  let off : bitF.Ctor := ⟨key 9,.result .none⟩
  let on : bitF.Ctor := ⟨key 10,.result .none⟩
  have ho : value 9 = make off.fields 0 (pack []) :=
    constructed admitted bit off 0 rfl [] [] rfl rfl
  have hn : value 10 = make on.fields 1 (pack []) :=
    constructed admitted bit on 1 rfl [] [] rfl rfl
  rw [ho,hn]
  exact fun eq => Nat.zero_ne_one (injectMake eq).1

theorem bitValue {t} (h : Typing t (g 8)) :
    den t env = value 9 ∨ den t env = value 10 := by
  obtain ⟨c,j,p,posn,fields,hv⟩ :=
    (layer admitted bit .nil (atom .refl) (den t env)).mp (Mixed.Real.closed admitted h)
  rcases j with _|_|j
  · cases posn
    obtain ⟨_,rfl⟩ := fields
    left
    exact hv.trans (constructed admitted bit _ 0 rfl [] [] rfl rfl).symm
  · cases posn
    obtain ⟨_,rfl⟩ := fields
    right
    exact hv.trans (constructed admitted bit _ 1 rfl [] [] rfl rfl).symm
  · change ([] : List bitF.Ctor)[j]? = some c at posn
    simp at posn

theorem natural {t} (h : Typing t (g 13)) : ∃ k, den t env = den (numeral k) env := by
  have codeEq : value 13 = code natF.ctors env (atom .refl) := Mixed.Real.head admitted natMem .nil
  have hh : H (den t env) (value 13) := Mixed.Real.closed admitted h
  rw [codeEq] at hh
  refine GraphCode.inductionOn (Mixed.Real.smallData admitted natMem .nil)
    (fun _ w => ∃ k, w = den (numeral k) env) ?_ _ _ hh
  intro c j i p posn fields
  rcases j with _|_|j
  · cases posn
    obtain ⟨_,rfl⟩ := fields
    exact ⟨0,(constructed admitted natMem _ 0 rfl [] [] rfl rfl).symm⟩
  · cases posn
    obtain ⟨x,q,⟨_,k,eq⟩,⟨_,rfl⟩,rfl⟩ := fields
    subst x
    exact ⟨k+1,(constructed admitted natMem _ 1 rfl [] [den (numeral k) env] rfl rfl).symm⟩
  · change ([] : List natF.Ctor)[j]? = some c at posn
    simp at posn

theorem idEqual {A x y z : D}
    (u : H A (atom (.u 0))) (v : H x A)
    (h : H z (app (app (app (value 22) A) x) y)) : x = y := by
  have fit : Fits env idF.params (push (push env A) x) :=
    .snoc (.snoc .nil u) v
  obtain ⟨c,j,p,posn,fields,_⟩ := (layer admitted idMem fit y z).mp h
  cases List.mem_singleton.mp (List.mem_of_getElem? posn)
  obtain ⟨eq,_⟩ := fields
  exact Eq.symm eq

theorem tree : Declared table treeF :=
  ⟨⟨⟨14,[0]⟩,treeF⟩, by simp [table], rfl⟩

theorem tipInject {x y} (e : den (tip x) env = den (tip y) env) : den x env = den y env := by
  let t : treeF.Ctor := ⟨key 47,.field .zero (globalAt 13) (.field .one (.var 1)
    (.result (.atTerm (.var 1))))⟩
  have eq (x : T) : den (tip x) env = make t.fields 0 (pack [value 14,den x env]) :=
    constructed admitted tree t 0 rfl [value 8] [value 14,den x env] rfl rfl
  rw [eq,eq] at e
  exact (Domain.node_eq.mp (Domain.node_eq.mp (injectMake e).2).2.2).2.1

theorem forkInject {x y u v} (e : den (fork x y) env = den (fork u v) env) :
    den x env = den u env ∧ den y env = den v env := by
  let f : treeF.Ctor := ⟨key 48,.field .zero (globalAt 13) (.child .one (.atTerm (.var 0))
    (.child .one (.atTerm (.var 1)) (.result (.atTerm (.app .one (globalAt 15) (.var 2))))))⟩
  have eq (a b : T) : den (fork a b) env =
      make f.fields 1 (pack [value 14,den (tip a) env,den (tip b) env]) :=
    constructed admitted tree f 1 rfl [value 8] [value 14,den (tip a) env,den (tip b) env] rfl rfl
  rw [eq,eq] at e
  have h := (Domain.node_eq.mp (Domain.node_eq.mp (injectMake e).2).2.2).2
  exact ⟨tipInject h.1,tipInject (Domain.node_eq.mp h.2).2.1⟩

theorem swapped {x y t} (l : Observations.Eqv table x original) (r : Observations.Eqv table y mirrored)
    (h : Typing t (identityType treeBit x y)) : False := by
  have ty : Typing treeBit (.univ 0) := Library.check_term loaded rfl _
  have hx : H (den t env) (app (app (app (value 22) (den treeBit env)) (den x env)) (den y env)) :=
    Mixed.Real.closed admitted h
  have left : den x env = den original env := Mixed.Graph.conversion loaded Mixed.Real.pinned l
  have right : den y env = den mirrored env := Mixed.Graph.conversion loaded Mixed.Real.pinned r
  rw [left,right] at hx
  have e := idEqual (Mixed.Real.closed admitted ty) (Mixed.Real.closed admitted trees.1) hx
  exact offNeOn (forkInject e).1

/-- The second local over b : Bit requires b to be On. -/
def proofType : Term (width+1) :=
  .app .zero (.app .zero (.app .zero (globalAt 22) (globalAt 8)) (.var 0)) (globalAt 10)
def locals : Locals width 2 := .push (.push .empty (g 8)) proofType
def valuation := push (push env (value 10)) (den (reflAt (g 8) (g 10)) env)

theorem openTest :
    Checker.Valid table locals ∧
    Mixed.Graph.Pinned table (n := 2) (Mixed.Real.codes table) valuation ∧
    Real (locals.context table.signature) valuation ∧
    ∀ t a, Checker.Typing table locals t a → H (den t valuation) (den a valuation) := by
  have valid : Checker.Valid table locals := by
    have one : Locals.Valid table.signature (Literal.literal width) (.push .empty (g 8)) :=
      ⟨trivial,0,Library.check_term loaded rfl _⟩
    exact Mixed.ofLiteral (l := locals) ⟨one,0,Mixed.atLocals loaded one rfl⟩
  have pin : Mixed.Graph.Pinned table (n := 2) (Mixed.Real.codes table) valuation :=
    (Mixed.Real.pinned.push _).push _
  have on : Typing (g 10) (g 8) := Library.check_term loaded rfl _
  have refl : Typing (reflAt (g 8) (g 10)) (identityType (g 8) (g 10) (g 10)) :=
    Library.check_term loaded rfl _
  have real : Real (locals.context table.signature) valuation :=
    (realized.push (a := g 8) (Mixed.Real.closed admitted on)).push
      (a := proofType) (Mixed.Real.closed admitted refl)
  exact ⟨valid,pin,real,fun _ _ h => Mixed.Real.fundamental loaded h pin real⟩

theorem wrongBit {w : D} :
    ¬ Real (locals.context table.signature) (push (push env (value 9)) w) := by
  intro h
  have u : Typing (g 8) (.univ 0) := Library.check_term loaded rfl _
  have x : Typing (g 9) (g 8) := Library.check_term loaded rfl _
  exact offNeOn (idEqual (Mixed.Real.closed admitted u) (Mixed.Real.closed admitted x)
    (y := value 10) (z := w) (h 0))

theorem numeralInjective {k j : Nat} (e : den (numeral k) env = den (numeral j) env) : k = j := by
  induction k generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => exact (zeroNeSucc (den (numeral j) env) e).elim
  | succ k ih =>
    cases j with
    | zero => exact (zeroNeSucc (den (numeral k) env) e.symm).elim
    | succ j =>
      let s : natF.Ctor := ⟨key 15,.child .one .none (.result .none)⟩
      have eq (n : Nat) : den (numeral (n+1)) env = make s.fields 1 (pack [den (numeral n) env]) :=
        constructed admitted natMem s 1 rfl [] [den (numeral n) env] rfl rfl
      rw [eq,eq] at e
      exact congrArg Nat.succ (ih (Domain.node_eq.mp (injectMake e).2).2.1)

/-- Exercise every inhabited family with closed terms in the same valuation.
The Sigma example has fiber Fin n over a natural n. -/
def sample (t A : T) := Typing t A ∧ H (den t env) (den A env)

theorem samples :
    sample (g 4) (g 3) ∧
    sample (g 10) (g 8) ∧
    sample (numeral 1) (g 13) ∧
    sample (Observations.spine 19 [(.zero,g 13),(.zero,g 41),(.one,numeral 1),
      (.one,.app .zero (g 42) (g 14))]) (Observations.spine 18 [(.zero,g 13),(.zero,g 41)]) ∧
    sample (reflAt (g 8) (g 10)) (identityType (g 8) (g 10) (g 10)) ∧
    sample (Observations.spine 28 [(.zero,g 8),(.many,g 10)]) (.app .zero (g 27) (g 8)) ∧
    sample (Observations.spine 33 [(.zero,g 8),(.one,g 10),(.one,.app .zero (g 32) (g 8))])
      (.app .zero (g 31) (g 8)) ∧
    sample (Observations.spine 38 [(.zero,g 8),(.zero,g 14),(.one,g 10),
      (.one,.app .zero (g 37) (g 8))]) (Observations.spine 36 [(.zero,g 8),(.zero,numeral 1)]) ∧
    sample (.app .zero (g 42) (g 14)) (fin (numeral 1)) ∧
    sample original treeBit ∧
    sample (Observations.spine 52 [(.zero,g 8),(.zero,g 13),(.one,g 10),(.one,numeral 1)])
      (Observations.spine 51 [(.zero,g 8),(.zero,g 13)]) := by
  have check (t A : T) (ht : Literal.infer table.types t = some A) : sample t A := by
    have ty : Typing t A := Library.check_term loaded ht _
    exact ⟨ty, Mixed.Real.closed admitted ty⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals apply check <;> rfl

end Prelude
end Realized

end SemanticTests
