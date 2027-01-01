import Linea.Core.Mixed.ErasedJoin
import Linea.Core.Mixed.Numerals

/-! Unary numerals cannot trigger a data eliminator or an observer in a
loaded table, even for arbitrary decoder slots. Thus a checked successful
read fixes the answer after every finite runtime prefix. -/
namespace Linea.Core.Mixed.Runtime
open Linea.Core.Runtime (erase)
open Dispatch (head_inj elimGrades)
open Linea.Core.Mixed.Checker
variable {d : Nat} {ds : Library d}

theorem erase_numeral (z s : Fin d) (k : Nat) :
    erase (numeral z s k) = numeral z s k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [numeral,erase,ih]

/-- Every data rule requires at least a motive. Every observer requires
a roll with a stored answer or an introduction with a seed. -/
private theorem noBarePair (ok : load ds = true) {r : Code d} {c : Arm d}
    (m : Match (program ds) (n := 0) r c [] []) : False := by
  obtain ⟨b,_,rs,hr,mem⟩ := compiled_from (generated ok) (List.mem_of_find?_eq_some m.elim)
  cases b with
  | data a =>
    rw [compileBlock] at hr
    cases hr
    obtain ⟨rule,_,rfl⟩ := List.mem_map.mp mem
    have len := congrArg List.length m.methods
    simp [dataCode,elimGrades] at len
    omega
  | codata B =>
    rw [compileBlock] at hr
    have hit := List.mem_map_of_mem (f := some) mem
    rw [mapM_keys _ some (fun _ _ eq => eq.symm) hr] at hit
    obtain ⟨p,hp,compiled⟩ := List.mem_map.mp hit
    have len := congrArg List.length m.fields
    rcases observe_method compiled m with ⟨rfl,_⟩ | ⟨i,t,hi,ht,rfl,_⟩
    · have pos := List.snd_lt_of_mem_zipIdx hp
      simp [rollArm,producerArm,rollGrades] at len
      omega
    · simp [introArm,producerArm,introGrades] at len

private def NoRoot (ds : Library d) :=
  ∀ (z s : Fin d) (k : Nat) (t : Term d),
    Mixed.step (program ds) (n := 0) (numeral z s (k+1)) ≠ some t

private theorem noRoot (ok : load ds = true) : NoRoot ds := by
  intro z s k t h
  rw [numeral] at h
  obtain ⟨D,c,xs,ys,m,e,_⟩ := parts h
  obtain ⟨_,hf,hx⟩ := Term.app.inj e
  cases s using Slot.cases (d := d) (n := 0) with
  | l i => exact Fin.elim0 i
  | g j =>
    obtain ⟨rfl,rfl⟩ := head_inj (i := j) (xs := []) hf
    cases k with
    | zero =>
      cases z using Slot.cases (d := d) (n := 0) with
      | l i => exact Fin.elim0 i
      | g i =>
        obtain ⟨_,rfl⟩ := head_inj (i := i) (xs := []) hx
        exact noBarePair ok m
    | succ k =>
      -- The same successor slot cannot be both observer and producer.
      have same := (head_inj (n := 0) (i := D.key)
        (xs := [(.one,numeral z (Slot.decl D.key) k)]) hx).1
      have sep := List.all_eq_true.mp (List.all_eq_true.mp (disjoint ok) D
        (List.mem_of_find?_eq_some m.elim)) c (List.mem_of_find?_eq_some m.ctor)
      rw [← same,m.elim] at sep
      contradiction

private theorem numeral_normal (ok : load ds = true) (z s : Fin d) (k : Nat) :
    Marked.Normal (program ds) (n := 0) (numeral z s k) := by
  induction k with
  | zero =>
    intro _ r
    rw [numeral] at r
    cases r with
    | root e => contradiction
  | succ k ih =>
    intro _ r
    rw [numeral] at r
    cases r with
    | appR h => exact ih h
    | appL h => cases h; contradiction
    | root h => exact noRoot ok z s k _ h

private theorem stops (h : NoRoot ds) (z s : Fin d) (k : Nat) :
    ∀ t, ¬ Move ds (n := 0) (numeral z s k) t := by
  induction k with
  | zero =>
    intro _ r
    rw [numeral] at r
    cases r with
    | rule e => contradiction
  | succ k ih =>
    intro _ r
    rw [numeral] at r
    cases r with
    | right _ p => exact ih _ p
    | left p => cases p; contradiction
    | rule p =>
      obtain ⟨_,e,_⟩ := Option.map_eq_some_iff.mp p
      exact h z s k _ e

theorem numeral_stops (ok : load ds = true) (z s : Fin d) (k : Nat) :
    ∀ t, ¬ Move ds (n := 0) (numeral z s k) t :=
  stops (noRoot ok) z s k

/-- A table of data alone needs no loading hypothesis, since each
eliminator already requires a motive before the scrutinee. -/
theorem numeral_stops_data (xs : Catalog d) (z s : Fin d) (k : Nat) :
    ∀ t, ¬ Move (xs.map Block.data) (n := 0) (numeral z s k) t := by
  apply stops
  intro z s k t h
  rw [data_step,numeral] at h
  cases s using Slot.cases (d := d) (n := 0) with
  | l i => exact Fin.elim0 i
  | g j =>
    obtain ⟨_,_,len⟩ := Dispatch.step_head (n := 0) (j := j)
      (xs := [(.one,numeral z (Slot.decl j) k)]) h
    simp only [List.length_cons,List.length_nil,elimGrades,List.length_append,
      List.length_replicate] at len
    omega

end Linea.Core.Mixed.Runtime

namespace Linea.Core.Mixed.Checker.NatShape
open Linea.Core.Mixed.Runtime
open Linea.Core.Runtime (erase demand)
variable {d : Nat} (N : NatShape d) {ds : Library d} {t : Term d} {k : Nat}

/-- Exact success on raw inputs, including continuation to the reported
numeral and the original payment after every finite runtime prefix. -/
theorem run_runtime_iff :
    N.run ds t = some k ↔ Judgment ds .empty t N.typeTerm Budget.empty ∧
      Steps (program ds) (n := 0) t (numeral N.z N.s k) ∧
      ∀ v, Moves ds (n := 0) (erase t) v →
        Moves ds (n := 0) v (numeral N.z N.s k) ∧
        Usage.Demand (signature ds) (n := 0) v Budget.empty := by
  rw [N.run_iff]
  constructor
  · rintro ⟨ok,p,_⟩
    refine ⟨ok,p,fun v pre => ?_⟩
    have path := simulate ok.admitted ok.checks.usage p
    rw [erase_numeral] at path
    exact ⟨continuation ok.admitted pre path (numeral_stops (loaded ok.admitted) N.z N.s k),
      residual (loaded ok.admitted) ((demand _).mpr ok.checks.usage) pre⟩
  · rintro ⟨ok,p,_⟩
    exact ⟨ok,p,numeral_normal (loaded ok.admitted) ..⟩

/-- For a checked input at an installed Nat family, runtime reachability
alone identifies the answer. No source reduction witness is required. -/
theorem target_iff (mem : Marked.Declared ds N.family)
    (ok : Judgment ds .empty t N.typeTerm Budget.empty) :
    N.run ds t = some k ↔ Moves ds (n := 0) (erase t) (numeral N.z N.s k) := by
  constructor
  · intro h
    exact (((N.run_runtime_iff).mp h).2.2 _ .nil).1
  · intro path
    obtain ⟨j,hj⟩ := (N.succeeds mem).mpr ok
    have p := (((N.run_runtime_iff).mp hj).2.2 _ path).1
    have e : numeral N.z N.s k = numeral N.z N.s j :=
      stop_eq (numeral_stops (loaded ok.admitted) N.z N.s k) p
    exact hj.trans ((readNumeral N.z N.s j).symm.trans
      ((congrArg (readNat N.z N.s) e.symm).trans (readNumeral ..)))

end Linea.Core.Mixed.Checker.NatShape
