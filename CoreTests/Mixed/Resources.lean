import CoreTests.Mixed.PairAction
import Linea.Core.LiteralSoundness
import Linea.Core.Mixed.Resources

/-! In the same loaded table, compare two simultaneous Pair fields
with three alternatives stored by a roll. -/
namespace Linea.Core.Mixed.ResourceTests
open PairTests
open Dispatch (applyArgs)

private abbrev T (n : Nat) := Term (16+n)
private abbrev Valid {n} (l : Locals 16 n) :=
  l.Valid (signature ds) (Conv (program ds))

private theorem ok : load ds = true := by decide +kernel

private theorem inferred {n} {l : Locals 16 n} {x A : T n} (v : Valid l)
    (h : Literal.infer (l.context (signature ds)) x = some A) :
    Typed ds (l.context (signature ds)) x A :=
  (Literal.infer_sound (S := signature ds) (C := Conv (program ds))
    (fun e p => e.subst p) (formedTypes ok) v h).1

private def one : Locals 16 1 := .push .empty R
private theorem valid : Valid one :=
  ⟨trivial,0,inferred (l := .empty) trivial (by decide +kernel)⟩

private theorem images {x A : T 1} (h : Typed ds (one.context (signature ds)) x A) :
    Images ds ((one.push A).context (signature ds)) (one.context (signature ds))
      (Fin.cases x Term.var) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    change Typed ds _ x (A.weaken.instantiate x)
    rwa [Term.instantiate_weaken]
  | succ i =>
    change Typed ds _ (.var i) (((one.context (signature ds)) i).weaken.instantiate x)
    rw [Term.instantiate_weaken]
    exact .var

private def fork : T 2 :=
  applyArgs (key 4).term [(.zero,R),(.zero,R),(.one,.var 1),(.one,.var 0)]
private def pairType : T 2 := .app .zero (.app .zero (key 3).term R) R
private def identify : Subst (16+2) (16+1) := Fin.cases (.var 0) Term.var
private def merge : Matrix 2 1 := Matrix.openWith (Budget.single 0)
private def linear (n : Nat) : Budget n := fun _ => .one

private theorem aliasRows {u : Budget 2} : Usage.Rows (signature ds) identify merge u := by
  intro i _
  rw [← Usage.check_iff]
  exact (by decide +kernel : ∀ j : Fin 2, Usage.check (signature ds) (identify (Slot.loc j))
    (merge.act (Budget.single j)) = true) i

private theorem twoValid : Valid (one.push R) := ⟨valid,0,inferred valid (by decide +kernel)⟩

-- Each image needs the same local once. The two uses add to ω.
theorem aliasPair :
    Checked ds one (fork.subst identify) (pairType.subst identify) (merge.act (linear 2)) ∧
    merge.act (linear 2) 0 = .many ∧
    ¬ Usage.Demand (signature ds) (fork.subst identify) (linear 1) := by
  have before : Checked ds (one.push R) fork pairType (linear 2) :=
    ⟨twoValid,inferred twoValid (by decide +kernel),(Usage.check_iff ..).mp (by decide +kernel)⟩
  refine ⟨Checked.subst before valid (Subst.preserves_instantiate _)
    (images (x := .var 0) (A := R) .var) aliasRows,rfl,?_⟩
  rw [← Usage.check_iff]
  decide +kernel

private def close {n} (r : T n) : T n := .app .one (.app .zero (key 11).term U) r
private def partialRoll {n} (r x : T n) : T n :=
  let next := applyArgs (key 4).term [(.zero,U),(.zero,R),(.one,(key 1).term),(.one,r)]
  applyArgs (key 13).term [(.zero,U),(.one,next),(.one,x)]
private def offer {n} (r x : T n) : T n := .app .one (partialRoll r x) r
private def inner {n} (r : T n) : T n := close (offer r (close r))
private def pending : T 1 := partialRoll (.var 0) (inner (.var 0))
private def shared : T 1 := close (offer (.var 0) (inner (.var 0)))
private def separate : T 2 := close (offer (.var 1) (inner (.var 0)))
private def reusable (n : Nat) : Budget n := fun _ => .many

-- Before identification the second arm uses a different receiver.
-- The matrix transports ω even after identifying the two captures.
theorem aliasRoll :
    separate.subst identify = shared ∧
    Checked ds one shared U (merge.act (reusable 2)) ∧
    merge.act (reusable 2) 0 = .many := by
  have h : Checked ds (one.push R) separate U (reusable 2) :=
    ⟨twoValid,inferred twoValid (by decide +kernel),(Usage.check_iff ..).mp (by decide +kernel)⟩
  exact ⟨rfl,Checked.subst h valid (Subst.preserves_instantiate _)
    (images (x := .var 0) (A := R) .var) aliasRows,rfl⟩

-- All three arms spend the receiver once. A proper prefix cannot
-- escape in a live position even when reuse is allowed.
theorem sharing :
    Checked ds one shared U (linear 1) ∧
    Usage.check (signature ds) pending (reusable 1) = false := by
  exact ⟨⟨valid,inferred valid (by decide +kernel),(Usage.check_iff ..).mp
    (by decide +kernel)⟩,by decide +kernel⟩

-- Reduce the inner observation while the outer group still needs
-- its final arm, then select the reduced arm.
private theorem path : Steps (program ds) shared (close (.var 0)) := by
  have select : Step (program ds) (n := 1) (inner (.var 0)) (close (.var 0)) :=
    .root (by decide +kernel)
  exact .snoc (.snoc .nil (.appR (.appL (.appR select)))) select

theorem residual : Checked ds one (close (.var 0)) U (linear 1) :=
  Checked.preserve ok sharing.1 path

private def pendingType {n} : T n := .pi .one R (@R (n+1))
private def erased : T 2 := .app .zero (.lam .zero pendingType (.var 2)) (.var 0)
private def insert : Subst (16+2) (16+1) := Fin.cases pending Term.var
private def budget : Budget 2 := Budget.extend .zero (linear 1)

-- This pending roll has its function type but cannot pay as a live
-- argument. At grade zero it can replace the newest local.
theorem erasedImage : Checked ds one (erased.subst insert) R (linear 1) := by
  have v : Valid (one.push pendingType) := ⟨valid,0,inferred valid (by decide +kernel)⟩
  have h : Checked ds (one.push pendingType) erased R budget :=
    ⟨v,inferred v (by decide +kernel),(Usage.check_iff ..).mp (by decide +kernel)⟩
  have t : Typed ds (one.context (signature ds)) pending pendingType :=
    inferred valid (by decide +kernel)
  apply Checked.subst (s := insert) (M := merge) h valid
    (Subst.preserves_instantiate _) (images t)
  intro i live
  cases i using Fin.cases with
  | zero => exact (live rfl).elim
  | succ j => exact aliasRows (u := budget) j.succ live

end Linea.Core.Mixed.ResourceTests
