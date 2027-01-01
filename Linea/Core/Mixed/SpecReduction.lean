import Linea.Core.Mixed.SpecCompile
import Linea.Core.Mixed.ErasedRoot

/-! Specializing an open redex preserves the two selected slots, even
when different seed levels coincide. The generated body commutes with
instantiation on the actual spines. Erasure removes the level labels
but leaves the live producer head available for dispatch. -/
namespace Linea.Core.Mixed.Spec
open Dispatch (Args)
open Linea.Core.Runtime (erase eraseArg)
variable {n d : Nat} {f : Nat → Nat} {p : Program d} {ds : Library d}
  {r : Code d} {c : Arm d} {xs ys : Args (d+n)} {x y : Term (d+n)}

theorem lookup_map (f : Nat → Nat) (p : Program d) (j : Fin d) :
    lookup (p.map (code f)) j = (lookup p j).map (code f) := by
  rw [lookup, List.find?_map]
  rfl

theorem select_map (f : Nat → Nat) (r : Code d) (j : Fin d) :
    select (code f r) j = (select r j).map (arm f) := by
  rw [select, code, List.find?_map]
  rfl

theorem run_map (zero : f 0 = 0) (c : Arm d) (xs ys : Args (d+n)) :
    (c.run xs ys).levels f = (arm f c).run (args f xs) (args f ys) := by
  rw [Arm.run, Specialize.subst, parameters_map zero]
  simp only [Arm.run, arm, args, Specialize.args, List.map_append]

theorem call_map (f : Nat → Nat) (r : Code d) (c : Arm d) (xs ys : Args (d+n)) :
    (call r c xs ys).levels f = call (code f r) (arm f c) (args f xs) (args f ys) := by
  rw [call, Term.levels, applyArgs_map, applyArgs_map]
  rfl

theorem erase_levels (f : Nat → Nat) (t : Term n) : erase (t.levels f) = erase t := by
  induction t <;> simp_all only [Term.levels, erase]

private theorem erase_args (f : Nat → Nat) (xs : Args n) :
    (args f xs).map eraseArg = xs.map eraseArg := by
  simp only [args, Specialize.args, List.map_map, Function.comp_def, eraseArg, erase_levels]
  rfl

private theorem grades (f : Nat → Nat) (xs : Args n) :
    (args f xs).map Prod.fst = xs.map Prod.fst := by
  rw [args, Specialize.args, List.map_map]
  rfl

private theorem liftStep (root : ∀ {k} {t u : Term (d+k)},
    step (program ds) t = some u →
    step (program (table f ds)) (t.levels f) = some (u.levels f))
    (e : Step (program ds) x y) :
    Step (program (table f ds)) (x.levels f) (y.levels f) := by
  induction e with
  | root r => exact .root (root r)
  | beta => rw [Specialize.instantiate]; exact .beta
  | piL _ ih => exact .piL ih
  | piR _ ih => exact .piR ih
  | lamL _ ih => exact .lamL ih
  | lamR _ ih => exact .lamR ih
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih

private theorem liftConv (reduce : ∀ {t u : Term (d+n)}, Step (program ds) t u →
    Step (program (table f ds)) (t.levels f) (u.levels f))
    (e : Conv (program ds) x y) :
    Conv (program (table f ds)) (x.levels f) (y.levels f) := by
  induction e with
  | red r => exact .red (reduce r)
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ i j => exact .trans i j

/-- Data dispatch needs no stability premise, even on malformed inputs.
Successful contractions never read the default value for a missing
argument, so the level map may even change zero. -/
theorem data_root_map {as : Catalog d} (e : step (program (as.map Block.data)) x = some y) :
    step (program (table f (as.map Block.data))) (x.levels f) = some (y.levels f) := by
  rw [data_step] at e
  have tables : table f (as.map Block.data) = (as.map (inst f)).map Block.data := by
    rw [table,List.map_map,List.map_map]
    rfl
  rw [tables,data_step,List.map_map]
  simpa only [Specialize.table,List.map_map,Function.comp_def,inst] using Specialize.root f e

theorem data_step_map {as : Catalog d} (e : Step (program (as.map Block.data)) x y) :
    Step (program (table f (as.map Block.data))) (x.levels f) (y.levels f) :=
  liftStep (fun r => data_root_map r) e

theorem data_steps_map {as : Catalog d} (e : Steps (program (as.map Block.data)) x y) :
    Steps (program (table f (as.map Block.data))) (x.levels f) (y.levels f) :=
  e.map (Term.levels f) (fun r => data_step_map r)

theorem data_conv_map {as : Catalog d} (e : Conv (program (as.map Block.data)) x y) :
    Conv (program (table f (as.map Block.data))) (x.levels f) (y.levels f) :=
  liftConv (fun r => data_step_map r) e

variable (h : Stable f (catalog ds)) (ok : compile (catalog ds) ds = some p)
include h ok

/-- Successful compilation suffices. The unspecialized table need
not itself be a loadable concrete instance. -/
theorem program_map : program (table f ds) = (program ds).map (code f) := by
  rw [program, catalog_table, compile_map h ok, program, ok]
  rfl

theorem match_map (m : Match (program ds) r c xs ys) :
    Match (program (table f ds)) (code f r) (arm f c) (args f xs) (args f ys) := by
  refine ⟨?_, ?_, (grades f xs).trans m.methods, (grades f ys).trans m.fields⟩
  · rw [program_map h ok, lookup_map]
    exact congrArg (Option.map (code f)) m.elim
  · rw [select_map]
    exact congrArg (Option.map (arm f)) m.ctor

theorem root_map (e : step (program ds) x = some y) :
    step (program (table f ds)) (x.levels f) = some (y.levels f) := by
  obtain ⟨_,_,_,_,m,rfl,rfl⟩ := parts e
  rw [call_map, run_map h.zero]
  exact (match_map h ok m).step

theorem step_map (e : Step (program ds) x y) :
    Step (program (table f ds)) (x.levels f) (y.levels f) :=
  liftStep (fun r => root_map h ok r) e

theorem steps_map (e : Steps (program ds) x y) :
    Steps (program (table f ds)) (x.levels f) (y.levels f) :=
  e.map (Term.levels f) (fun r => step_map h ok r)

theorem conv_map (e : Conv (program ds) x y) :
    Conv (program (table f ds)) (x.levels f) (y.levels f) :=
  liftConv (fun r => step_map h ok r) e

/-- A live observer sees the same slot pair on the erased input.
Admission of the specialization justifies running its generated body
on masked arguments. -/
theorem erased_match (valid : admit (table f ds) = true) (live : r.grade ≠ .zero)
    (m : Match (program ds) r c xs ys) :
    erase (call r c xs ys) = call (code f r) (arm f c) (xs.map eraseArg) (ys.map eraseArg) ∧
    Match (program (table f ds)) (code f r) (arm f c) (xs.map eraseArg) (ys.map eraseArg) ∧
    erase ((arm f c).run (xs.map eraseArg) (ys.map eraseArg)) = erase (c.run xs ys) := by
  have source := match_map h ok m
  obtain ⟨restore,compute⟩ := Runtime.eraseMatch valid source
  rw [← call_map, erase_levels, erase_args, erase_args] at restore
  rw [← run_map h.zero, erase_levels, erase_args, erase_args] at compute
  refine ⟨?_, ⟨source.elim, source.ctor, (Core.Runtime.eraseArg_grades xs).trans m.methods,
    (Core.Runtime.eraseArg_grades ys).trans m.fields⟩, compute⟩
  rw [← restore, call, erase]
  cases e : r.grade with
  | zero => exact (live e).elim
  | one | many => rfl

theorem erased_root (valid : admit (table f ds) = true) (e : step (program ds) x = some y) :
    Runtime.root (table f ds) (erase x) = some (erase y) := by
  simpa only [erase_levels] using Runtime.forwardRoot valid (root_map h ok e)

end Linea.Core.Mixed.Spec
