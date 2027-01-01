import Linea.Core.Mixed.GraphOperations
import Linea.Core.Semantics.Codes

/-! A receiver stores one pack of answers, checked at every finite depth.
The depth fold returns an entire family so a reply may change the index.
The code mentions only the answers and their tests, independent of the
universe of any producer state. -/
namespace Linea.Core.Mixed.Real.Cuts
open Semantics Domain Operations
open GraphCode (sigma sigmaU sigmaH FamilyCont numeralH)

abbrev Body := (D → D) → D → D
abbrev U (u : Nat) (a : D) := H a (atom (.u u))

/-- Continuity applies to arbitrary graphs. Smallness and the intersection
law apply only at valid indices. -/
structure Laws (u : Nat) (I : D → Prop) (B : Body) : Prop where
  cont : ∀ {X : D → D → D} {i : D → D}, FamilyCont X → Cont i →
    Cont fun t => B (X t) (i t)
  small : ∀ X, Cont X → (∀ j, I j → U u (X j)) → ∀ i, I i → U u (B X i)
  meet : ∀ X (P : Nat → D → D), Cont X → (∀ n, Cont (P n)) →
    (∀ j, I j → U u (X j)) → (∀ n j, I j → U u (P n j)) →
    (∀ j, I j → ∀ z, H z (X j) ↔ ∀ n, H z (P n j)) →
    ∀ i, I i → ∀ t, H t (B X i) ↔ ∀ n, H t (B (P n) i)

variable {u : Nat} {a i t z : D} {B : Body} {I : D → Prop}

/-- An arrow out of an empty equality accepts every graph at depth zero. -/
def void := node .eq emp (atom .refl)
def any := node .pi void (lam fun _ => void)

private theorem anyG : G (· < u) any (F (dom void) fun _ => dom void) := by
  have g : G (· < u) void (dom void) := domG (.eqty rfl)
  refine .pi rfl g fun _ _ => ?_
  rw [beta (.cst _)]
  exact g

private theorem anyH (x : D) : H x any := by
  apply (readG (anyG (u := 0))).mpr
  intro y hy
  exact False.elim ((congrFun (pathH.mp hy).1 (.mark .refl)).mpr rfl)

def test (a x : D) := sigma a fun y => node .eq y x
def cert (x : D) := pair x (atom .refl)

private theorem testU (ha : U u a) (x : D) : U u (test a x) :=
  sigmaU ha (.mk _ .id (.cst _)) fun _ _ => enter (.eqty rfl)

private theorem testC {a x : D → D} (ha : Cont a) (hx : Cont x) :
    Cont fun v => test (a v) (x v) :=
  .mk _ ha (.abs fun _ => .mk _ (.cst _) hx)

private theorem testH (ha : U u a) (x y : D) :
    H y (test a x) ↔ H x a ∧ y = cert x := by
  rw [test, sigmaH (testU ha x) (.mk _ .id (.cst _))]
  constructor
  · rintro ⟨z,p,hz,hp,rfl⟩
    obtain ⟨rfl,rfl⟩ := pathH.mp hp
    exact ⟨hz,rfl⟩
  · rintro ⟨hx,rfl⟩
    exact ⟨x,_,hx,pathH.mpr ⟨rfl,rfl⟩,rfl⟩

/-- The same representation works for a single finite test (constant A)
and for checking all depths. -/
def box (A : D → D) :=
  sigma any fun x => node .pi (atom .nat) (lam fun n => test (A n) x)

def Witness (x y : D) := ∀ n, app y (numeral n) = cert x

variable {A : D → D}

private theorem boxC {A : D → D → D} (h : ∀ n, Cont fun v => A v n) :
    Cont fun v => box (A v) :=
  .mk _ (.cst _) (.abs fun _ => .mk _ (.cst _) (.abs fun n => testC (h n) (.cst _)))

private theorem testsG (hc : Cont A) (ha : ∀ n, U u (A (numeral n))) (x : D) :
    G (· < u) (node .pi (atom .nat) (lam fun n => test (A n) x))
      (F N fun n => dom (test (A n) x)) := by
  refine .pi rfl (.nat rfl) ?_
  intro n hn
  obtain ⟨k,rfl⟩ := hn.repr
  rw [beta (testC hc (.cst _))]
  exact (testU (ha k) x).graph

private theorem boxU (hc : Cont A) (ha : ∀ n, U u (A (numeral n))) : U u (box A) :=
  sigmaU (enter anyG) (.mk _ (.cst _) (.abs fun _ => testC (.cst _) .id))
    fun x _ => enter (testsG hc ha x)

private theorem boxH (hc : Cont A) (ha : ∀ n, U u (A (numeral n))) (z : D) :
    H z (box A) ↔ ∃ x y, (∀ n, H x (A (numeral n))) ∧ Witness x y ∧ z = pair x y := by
  rw [box, sigmaH (boxU hc ha) (.mk _ (.cst _) (.abs fun _ => testC (.cst _) .id))]
  constructor
  · rintro ⟨x,y,_,hy,rfl⟩
    have h (n : Nat) := (testH (ha n) x _).mp
      ((readG (testsG hc ha x)).mp hy _ (natH.mp (numeralH n)))
    exact ⟨x,y,fun n => (h n).1,fun n => (h n).2,rfl⟩
  · rintro ⟨x,y,hx,hy,rfl⟩
    refine ⟨x,y,anyH _,(readG (testsG hc ha x)).mpr ?_,rfl⟩
    intro n hn
    obtain ⟨j,rfl⟩ := hn.repr
    exact (testH (ha j) _ _).mpr ⟨hx j,hy j⟩

def step (B : Body) (_ r : D) := lam fun i => box fun _ => B (app r) i
def stage (B : Body) (n : D) := app (foldD (lam fun _ => any) (step B) n)
def cut (B : Body) (n : Nat) := stage B (numeral n)
def carrier (B : Body) (i : D) := box fun n => B (stage B n) i

theorem carrier_cont {B : D → Body} {i : D → D}
    (hB : ∀ {X : D → D → D} {j : D → D}, FamilyCont X → Cont j →
      Cont fun v => B v (X v) (j v)) (hi : Cont i) :
    Cont fun v => carrier (B v) (i v) := by
  apply boxC
  intro n
  apply hB _ hi
  intro j hj
  refine Cont.ap ?_ hj
  refine Cont.fold (d := fun v => step (B v)) (.cst _) ?_ (.cst _)
  intro _ r
  exact .abs fun _ => boxC fun _ => hB (fun h => (Cont.cst r).ap h) (.cst _)

theorem cutC (n : Nat) : Cont (cut B n) :=
  (Cont.cst _).ap .id

namespace Laws
variable (h : Laws u I B)
include h

theorem carrierC : Cont (carrier B) :=
  carrier_cont (B := fun _ => B) h.cont .id

private theorem stepC : Bi (step B) :=
  fun _ hr => .abs fun _ => boxC fun _ => h.cont (fun hj => hr.ap hj) (.cst _)

theorem zero (i : D) : cut B 0 i = any := by
  rw [cut, stage, numeral, fold_z h.stepC, beta (.cst _)]

theorem succ (n : Nat) (i : D) :
    cut B (n+1) i = box (fun _ => B (cut B n) i) := by
  rw [cut, stage, numeral, fold_s h.stepC]
  exact beta (f := fun j => box fun _ => B (cut B n) j)
    (boxC fun _ => h.cont (fun hj => (Cont.cst _).ap hj) .id) i

theorem cutU (n : Nat) : ∀ i, I i → U u (cut B n i) := by
  induction n with
  | zero =>
    intro i _
    rw [h.zero]
    exact enter anyG
  | succ n ih =>
    intro i hi
    rw [h.succ]
    exact boxU (.cst _) fun _ => h.small _ (cutC n) ih i hi

private theorem stageC (i : D) : Cont fun n => B (stage B n) i :=
  h.cont (fun hj => ((Cont.cst _).ap .id).ap hj) (.cst _)

theorem carrierU (i : D) (hi : I i) : U u (carrier B i) :=
  boxU (h.stageC i) fun n => h.small _ (cutC n) (h.cutU n) i hi

theorem carrierH (i : D) (hi : I i) (z : D) :
    H z (carrier B i) ↔
      ∃ x y, (∀ n, H x (B (cut B n) i)) ∧ Witness x y ∧ z = pair x y :=
  boxH (h.stageC i) (fun n => h.small _ (cutC n) (h.cutU n) i hi) z

theorem zeroH (i z : D) : H z (cut B 0 i) := by
  rw [h.zero]
  exact anyH _

theorem succ_iff (n : Nat) (hi : I i) (z : D) :
    H z (cut B (n+1) i) ↔
      ∃ x y, H x (B (cut B n) i) ∧ Witness x y ∧ z = pair x y := by
  rw [h.succ, boxH (.cst _) (fun _ => h.small _ (cutC n) (h.cutU n) i hi)]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr_left fun _ => ⟨fun h => h 0,fun h _ => h⟩

theorem succH (n : Nat) (hi : I i) (ht : H t (B (cut B n) i)) :
    H (Mixed.Graph.store t) (cut B (n+1) i) :=
  (h.succ_iff n hi _).mpr ⟨_,_,ht,fun _ => beta (.cst _) _,rfl⟩

/-- At depth one we can already recover the stored answer and witness.
Projection forces all later tests to use the identical answer. -/
theorem allCuts (i : D) (hi : I i) (z : D) :
    H z (carrier B i) ↔ ∀ n, H z (cut B n i) := by
  rw [h.carrierH i hi]
  constructor
  · rintro ⟨x,y,hx,hy,rfl⟩ (_|n)
    · exact h.zeroH _ _
    · exact (h.succ_iff n hi _).mpr ⟨x,y,hx n,hy,rfl⟩
  · intro hz
    obtain ⟨x,y,_,hy,rfl⟩ := (h.succ_iff 0 hi _).mp (hz 1)
    refine ⟨x,y,?_,hy,rfl⟩
    intro n
    obtain ⟨a,b,ha,_,he⟩ := (h.succ_iff n hi _).mp (hz (n+1))
    have e : x = a := congrArg L he
    exact e.symm ▸ ha

theorem answers (hi : I i) (t : D) :
    H t (B (carrier B) i) ↔ ∀ n, H t (B (cut B n) i) :=
  h.meet _ _ h.carrierC cutC h.carrierU h.cutU h.allCuts i hi t

theorem storeH (hi : I i) (ht : H t (B (carrier B) i)) :
    H (Mixed.Graph.store t) (carrier B i) :=
  (h.carrierH i hi _).mpr ⟨_,_,(h.answers hi _).mp ht,fun _ => beta (.cst _) _,rfl⟩

theorem observeH (hi : I i) (hz : H z (carrier B i)) :
    H (L z) (B (carrier B) i) := by
  obtain ⟨x,_,hx,_,rfl⟩ := (h.carrierH i hi _).mp hz
  exact (h.answers hi x).mpr hx

end Laws
end Linea.Core.Mixed.Real.Cuts
