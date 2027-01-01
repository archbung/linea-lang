import CoreTests.SortingTraces
import CoreTests.SortingTypes
import CoreTests.SortingWitness
import CoreTests.SortingPermutation
import CoreTests.SortingScan
import CoreTests.SortingBins

/-! Assemble the judgments for the actual sort call and all three
internal witnesses. The finite checks concern open laws of the library.
Neither the key list nor its payloads requires a search bound. -/
open Linea.Core Checker Tests.Prelude

namespace Tests.Sorting.Code

variable {n m : Nat} (c : Code) {s : Subst (width+n) (width+m)}

private theorem fixedNum (h : Fixed s) (k : Nat) :
    (c.num k).subst s = c.num k := by
  induction k with
  | zero => exact h c.zeroKey
  | succ k ih =>
    change Term.app .one (s (Slot.decl c.succKey)) ((c.num k).subst s) = _
    rw [h _, ih]
    rfl

private theorem fixedEncoding (h : Fixed s) (a : T n) (f : Nat → T n)
    (g : Nat → T m) (xs : Rows) (same : ∀ x ∈ xs, (f x.2).subst s = g x.2) :
    (c.encode a f xs).subst s = c.encode (a.subst s) g xs := by
  have decl (i : Fin width) : s (Slot.decl i) = .var (Slot.decl i) := h i
  have family : (c.row a).subst s = c.row (a.subst s) := by
    simp only [row,Code.family,key,Term.subst,Term.subst_weaken,decl]
  induction xs with
  | nil => simp only [encode,nil,Term.subst,key,decl,family]
  | cons x xs ih =>
    have entry : (c.item a f x).subst s = c.item (a.subst s) g x := by
      simp only [item,record,Code.family,key,Term.subst,Term.subst_weaken,decl,same x (.head _)]
    simp only [encode,cons,Term.subst,key,decl,family,c.fixedNum h,entry,
      ih (fun y hy => same y (.tail _ hy))]

private theorem bound (xs : Rows) : ∃ k, ∀ x ∈ xs, x.2 < k := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨max (x.2+1) k, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · exact Nat.lt_of_lt_of_le (h y hy) (Nat.le_max_right ..)

/-- Placeholders for just the finitely many indices in the word allow
arbitrary open payloads, even when several positions share a term. -/
theorem reducesPayloads {ds : Library width} (ok : c.laws ds = true) (load : ds.load = true)
    (inert : c.inert ds = true) (a : T n) (f : Nat → T n) (xs : Rows) :
    Mixed.Steps ds.program (c.run a (c.num xs.length) (c.encode a f xs))
      (c.encode a f (ordered xs)) := by
  obtain ⟨k,h⟩ := bound xs
  let i : Fin (width+(k+1)) := Slot.loc (0 : Fin (k+1))
  let j (r : Nat) : Fin (width+(k+1)) :=
    if hr : r < k then Slot.loc (Fin.succ (⟨r,hr⟩ : Fin k)) else i
  let p := fun r => Term.var (j r)
  let s := Subst.ofLocals (Nat.le_refl width) (Fin.cases a (fun b : Fin k => f b.val))
  have fixed : Fixed s := Subst.preserves_ofLocals _ _
  have ty : s i = a := by
    unfold i s
    rw [Subst.ofLocals_loc]
    rfl
  have same (x) (hx : x ∈ xs) : (p x.2).subst s = f x.2 := by
    unfold p j s
    rw [dite_eq_left (h x hx),Term.subst,Subst.ofLocals_loc,Fin.cases_succ]
  have go := c.reduces ok load inert i j xs (.refl _) fixed
  change Mixed.Steps ds.program
    ((c.run (.var i) (c.num xs.length) (c.encode (.var i) p xs)).subst s)
    ((c.encode (.var i) p (ordered xs)).subst s) at go
  have out := c.fixedEncoding fixed (.var i) p f (ordered xs)
    (fun x hx => same x ((correct xs).2.1.mem_iff.mpr hx))
  rw [out, show (Term.var i).subst s = a from ty] at go
  unfold run at go
  simp only [Term.subst,c.fixedEncoding fixed (.var i) p f xs same,c.fixedNum fixed,
    lift_fixed _ fixed, ty] at go
  exact go
end Tests.Sorting.Code

namespace Tests.Sorting
variable {n : Nat} {α : Type u}

/-- Stable order on the actual payloads. Different occurrences may
share a payload, a term or a budget. -/
def group (b : Bool) (xs : List (Bool × α)) := xs.filter fun x => x.1 == b

def partition (xs : List (Bool × α)) := group false xs ++ group true xs

def Code.input (c : Code) (a : T n) (f : α → T n) : List (Bool × α) → T n
  | [] => c.nil a
  | x :: xs => c.cons a (c.num xs.length) (c.record a x.1 (f x.2)) (c.input a f xs)

def allowance (r : α → Budget n) (xs : List (Bool × α)) :=
  xs.foldr (fun z b => Budget.add (r z.2) b) Budget.empty

/-- No equality test or inhabitant is required of the payload type. -/
private theorem tag (xs : List (Bool × α)) :
    xs = [] ∨ ∃ (ys : Rows) (g : Nat → α), xs = ys.map (Prod.map id g) := by
  cases xs with
  | nil => exact .inl rfl
  | cons x xs =>
    let ys := x :: xs
    refine .inr ⟨(ys.map Prod.fst).zipIdx,fun i => (ys[i]?.getD x).2,?_⟩
    change ys = _
    apply List.ext_getElem (by simp)
    intro i h _
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add,Prod.map,
      List.getElem?_eq_getElem h]
    rfl

private theorem group_map (ys : Rows) (g : Nat → α) (b : Bool) :
    group b (ys.map (Prod.map id g)) = (block b ys).map (Prod.map id g) := by
  rw [group,List.filter_map]
  rfl

private theorem partition_map (ys : Rows) (g : Nat → α) :
    partition (ys.map (Prod.map id g)) = (ordered ys).map (Prod.map id g) := by
  rw [partition,group_map,group_map,ordered,List.map_append]

private theorem input_map (c : Code) (a : T n) (f : α → T n) (ys : Rows) (g : Nat → α) :
    c.input a f (ys.map (Prod.map id g)) = c.encode a (f ∘ g) ys := by
  induction ys with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,Code.input,List.length_map,ih]
    rfl

private theorem allowance_map (r : α → Budget n) (ys : Rows) (g : Nat → α) :
    allowance r (ys.map (Prod.map id g)) = Code.price (r ∘ g) ys := by
  unfold allowance Code.price
  rw [List.foldr_map]
  rfl

theorem stable (xs : List (Bool × α)) :
    (partition xs).Pairwise (fun a b => a.1.toNat ≤ b.1.toNat) ∧
    (partition xs).Perm xs ∧ ∀ b, group b (partition xs) = group b xs := by
  rcases tag xs with rfl | ⟨ys,g,rfl⟩
  · exact ⟨.nil,.nil,fun _ => rfl⟩
  · rw [partition_map,List.pairwise_map]
    obtain ⟨h,p,k⟩ := correct ys
    exact ⟨h,p.symm.map _,fun b => by rw [group_map,group_map,k]⟩

/-- Closed program components, extracted from the same source. -/
structure Algorithm where
  sorter : Code
  scan : Scan
  bins : T 0

namespace Algorithm

def test (alg : Algorithm) (ds : Library width) : Bool :=
  let c := alg.sorter
  c.basic ds && c.laws ds && c.inert ds &&
    alg.scan.laws c ds && c.binsLaws alg.bins ds && c.permLaws ds

/-- All observations and witnesses refer to the same input and call.
The two live observations may each be checked at the original allowance.
They do not represent two simultaneous uses of one linear result. -/
structure Result (alg : Algorithm) (ds : Library width) (l : Locals width n)
    (a k src call dst : T n) (u : Budget n) : Prop where
  input : Joint ds l src (alg.sorter.vec a k) u
  program : Joint ds l call (alg.sorter.vec a k) u
  order : Joint ds l (Scan.witness alg.sorter a k call)
    (alg.scan.holds alg.sorter a k call) Budget.empty
  permutation : ∃ p, Joint ds l p (alg.sorter.perm a k src call) Budget.empty ∧
    Joint ds l p (alg.sorter.perm a k src dst) Budget.empty
  stability : Joint ds l (alg.sorter.stableProof alg.bins a k src)
    (alg.sorter.stableTy alg.bins a k src call) Budget.empty
  before : Joint ds l (Code.observeBins alg.bins a k src) (alg.sorter.binsTy a) u
  after : Joint ds l (Code.observeBins alg.bins a k call) (alg.sorter.binsTy a) u
  run : Mixed.Steps ds.program call dst
  paths : ∀ {t}, Mixed.Steps ds.program call t → Joint ds l t (alg.sorter.vec a k) u ∧
    ∃ w, Mixed.Steps ds.program t w ∧ Mixed.Steps ds.program dst w ∧
      Joint ds l w (alg.sorter.vec a k) u

variable {ds : Library width} {l : Locals width n} {a : T n}
  (alg : Algorithm) (ok : alg.test ds = true)
  (v : Valid ds l) (ha : Typing ds l a (.univ 0))

include ok v ha in
/-- The indexed presentation permits repeated tags and arbitrary gaps. -/
theorem indexed (f : Nat → T n) (u : Nat → Budget n) (xs : Rows)
    (pay : ∀ z ∈ xs, Typing ds l (f z.2) a ∧ Usage.Demand ds.signature (f z.2) (u z.2)) :
    let c := alg.sorter
    let k := c.num xs.length
    let src := c.encode a f xs
    Result alg ds l a k src (c.run a k src) (c.encode a f (ordered xs)) (Code.price u xs) := by
  intro c k src
  simp only [test,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨basic,laws⟩,inert⟩,scan⟩,bins⟩,perm⟩ := ok
  have input := c.inputChecked basic v ha f u xs pay
  have call := c.callChecked basic v ha f u xs pay
  have load := Library.loaded call.admitted
  have go := c.reducesPayloads laws load inert a f xs
  have callTyped := call.checks.typed
  have typed := fun z hz => (pay z hz).1
  have hi := c.numTyped basic v xs.length
  have order := alg.scan.checked basic scan v ha f xs callTyped go
  have stable := c.stability alg.bins basic bins v ha f xs typed callTyped go
  obtain ⟨p,dst,hp⟩ := Code.permCertificate perm v ha f xs (ordered xs) typed (correct xs).2.1 callTyped go
  have before := c.checkedBins alg.bins bins v ha hi input
  have after := c.checkedBins alg.bins bins v ha hi call
  have program := Joint.checked call
  refine ⟨Joint.checked input,program,Joint.checked order,⟨p,Joint.checked hp,Joint.checked dst⟩,
    Joint.checked stable,Joint.checked before,Joint.checked after,go,?_⟩
  intro t path
  obtain ⟨w,left,right⟩ := Mixed.join_loaded load (path.conv.symm.trans go.conv)
  exact ⟨program.preserve path,w,left,right,program.preserve (path.trans left)⟩

/-- The stable output is fixed by the input, including the order of
all equal keys. The original call occurs in each internal statement. -/
def Specification (ds : Library width) (l : Locals width n) (a : T n)
    (f : α → T n) (u : α → Budget n) (xs : List (Bool × α)) : Prop :=
  let c := alg.sorter
  let k := c.num xs.length
  let src := c.input a f xs
  let ys := partition xs
  ys.Pairwise (fun x y => x.1.toNat ≤ y.1.toNat) ∧ ys.Perm xs ∧
    (∀ b, group b ys = group b xs) ∧
    Result alg ds l a k src (c.run a k src) (c.input a f ys) (allowance u xs)

include ok v ha in
/-- Each literal list gives its own internal witnesses. No local type,
payload or budget is fixed by the finite library checks. -/
theorem complete (f : α → T n) (u : α → Budget n) (xs : List (Bool × α))
    (pay : ∀ z ∈ xs, Typing ds l (f z.2) a ∧ Usage.Demand ds.signature (f z.2) (u z.2)) :
    alg.Specification ds l a f u xs := by
  obtain ⟨order,perm,ties⟩ := stable xs
  refine ⟨order,perm,ties,?_⟩
  rcases tag xs with rfl | ⟨ys,g,rfl⟩
  · exact alg.indexed ok v ha (fun _ => a) (fun _ => Budget.empty) [] (by simp)
  · rw [partition_map,input_map,input_map,List.length_map,allowance_map]
    exact alg.indexed ok v ha (f ∘ g) (u ∘ g) ys
      (fun z hz => pay _ (List.mem_map.mpr ⟨z,hz,rfl⟩))

end Algorithm

/-! ## Regression checks and a three-row fixture

These exercise the loader and a modified scan independently of the
proof of Algorithm.complete. -/
#guard (show Option Bool from do
  let s ← library.toOption
  let alg : Algorithm := ⟨← code s, ← scan s, ← closed s "bins"⟩
  return alg.test families) == some true

-- A well-typed scan can still report success for On followed by Off.
#guard (show Option Bool from do
  let s ← (Linea.Library.check (source.replace "Off Off ok" "Off On ok")).toOption
  let c ← code s
  let a ← scan s
  return a.typed c families && !a.equations c families) == some true

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

open SemanticTests.Observations.Prelude (table)

namespace Ties

def bit : T 3 := Code.key 8
def ctx : Locals width 3 := .push (.push (.push .empty (Code.key 8)) (Code.key 8)) (Code.key 8)
def payload (i : Fin 3) : T 3 := .var (Slot.loc i)
def xs : List (Bool × Fin 3) := [(true,2),(false,1),(false,0)]
def ys : List (Bool × Fin 3) := [(false,1),(false,0),(true,2)]

private theorem valid : Valid table ctx ∧ Typing table ctx bit (.univ 0) := by
  have h : Template.check table ctx bit (.univ 0) = true := by decide +kernel
  exact ⟨(Template.sound h).2.1,(Template.sound h).2.2.1⟩

private theorem paid (i : Fin 3) :
    Typing table ctx (payload i) bit ∧ Usage.Demand table.signature (payload i) (Budget.single i) := by
  have ty : ctx.context table.signature (Slot.loc i) = bit := by revert i; decide +kernel
  have usage : Usage.check table.signature (payload i) (Budget.single i) = true := by
    revert i
    decide +kernel
  exact ⟨by rw [← ty]; exact .var,(Usage.check_iff ..).mp usage⟩

end Ties

namespace Source

/-! ## Discharge the finite premises for the quoted program

SortingSource compares the quotation with the loaded file. The proof
below uses kernel-checked laws from SortingTraces on the quotation. -/

def algorithm : Algorithm := ⟨program,scanner,bins⟩

theorem checked : algorithm.test table = true := by
  have basic : program.basic table = true := by decide +kernel
  have perm : program.permLaws table = true := by
    simp only [Code.permLaws,basic]
    decide +kernel
  simp only [Algorithm.test,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨basic,laws⟩,inert⟩,scanLaws⟩,binsLaws⟩,perm⟩

/-! ## The sorting guarantee -/

/-- For every finite list of literal Boolean keys, the quoted call sorts,
permutes and preserves ties. In a valid context, the payload type must
live in universe zero. Only payloads present need typing and payment.
Their terms may mention locals. See Algorithm.Specification and Result. -/
theorem complete {l : Locals width n} {a : T n}
    (v : Valid table l) (ha : Typing table l a (.univ 0))
    (f : α → T n) (u : α → Budget n) (xs : List (Bool × α))
    (pay : ∀ z ∈ xs, Typing table l (f z.2) a ∧ Usage.Demand table.signature (f z.2) (u z.2)) :
    algorithm.Specification table l a f u xs :=
  algorithm.complete checked v ha f u xs pay

/-! ## Applications and negative controls -/

/-- Empty inputs require no inhabitant of the host payload type. -/
theorem empty {l : Locals width n} {a : T n} (v : Valid table l) (ha : Typing table l a (.univ 0)) :
    algorithm.Specification (α := Empty) table l a Empty.elim Empty.elim [] :=
  complete v ha _ _ [] (by simp)

open Ties in
/-- One exchange past two tied records, with a separate linear
allowance for each of the three unknown payloads. -/
theorem ties :
    let k : T 3 := program.num 3
    let src := program.input bit payload xs
    Algorithm.Result algorithm table ctx bit k src (program.run bit k src)
      (program.input bit payload ys) (fun _ => .one) := by
  have h := (complete valid.1 valid.2 payload Budget.single xs (fun z _ => paid z.2)).2.2.2
  have cost : allowance Budget.single xs = fun _ => .one := by
    funext i
    revert i
    decide +kernel
  rw [cost] at h
  exact h

namespace Repeated
open Ties (ctx bit payload valid paid)

-- A type error at any other tag is immaterial.
def image (i : Nat) : T 3 := if i = 2 then payload 2 else .univ 0
def word : Rows := [(true,2),(false,2)]
def input : T 3 := program.encode bit image word

/-- Supplying one slot twice requires an unrestricted allowance there.
No other slot is charged. -/
theorem charge :
    let k : T 3 := program.num 2
    let call := program.run bit k input
    Joint table ctx call (program.vec bit k) (fun i => if i = 2 then .many else .zero) ∧
      ¬ Usage.Demand table.signature call (Budget.single 2) := by
  have h := algorithm.indexed checked valid.1 valid.2 image (fun _ => Budget.single 2) word (by
    intro z hz
    simp only [word,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> exact paid 2)
  have cost : Code.price (fun _ => Budget.single (2 : Fin 3)) word =
      (fun i => if i = 2 then .many else .zero) := by
    funext i
    revert i
    decide +kernel
  have p := h.program
  rw [cost] at p
  refine ⟨p,?_⟩
  rw [← Usage.check_iff]
  decide +kernel

end Repeated

namespace Singleton
open SemanticTests.Observations.Prelude (loaded)

def fn : T 0 := .pi .one (Code.key 8) (Code.key 8)
def drop : T 0 := .lam .one (Code.key 8)
  (.app .one (.app .one (.app .one (.app .zero (Code.key 11)
    (.lam .zero (Code.key 8) (Code.key (n := 2) 8))) (.var 0)) (Code.key 9)) (Code.key 10))

def call : T 0 := program.run fn (program.num 1) (program.encode fn (fun _ => drop) [(true,0)])

/-- The linear argument occurs only in the unselected Off branch.
Both the payload and its singleton call typecheck statically. Neither
passes sharing, even in the empty context. -/
theorem unpaid :
    Typing table .empty drop fn ∧ ¬ Usage.Demand table.signature drop Budget.empty ∧
    Typing table .empty call (program.vec fn (program.num 1)) ∧
    ¬ Usage.Demand table.signature call Budget.empty ∧
    Mixed.Steps table.program (.app .one drop (Code.key 10)) (Code.key 9) := by
  refine ⟨Types.typed loaded trivial ?_,?_,Types.typed loaded trivial ?_,?_,?_⟩
  · decide +kernel
  · rw [← Usage.check_iff]
    decide +kernel
  · decide +kernel
  · rw [← Usage.check_iff]
    decide +kernel
  · exact .snoc (.snoc .nil .beta) (.root rfl)

end Singleton

end Source
end Tests.Sorting
