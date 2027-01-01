import Linea.Core.Mixed.SpecBase

/-! Specialize the arguments used to generate a mapper. Even before the
arity check, `parameters_map` holds when specialization fixes zero, the
default universe returned by an out-of-range lookup. -/
namespace Linea.Core.Mixed.Spec
open Dispatch
variable {d n : Nat} {f : Nat → Nat}

theorem applyArgs_map (f : Nat → Nat) (xs : Args n) (t : Term n) :
    (applyArgs t xs).levels f = applyArgs (t.levels f) (args f xs) :=
  Specialize.applyArgs_map f xs t

theorem arg_map (zero : f 0 = 0) (xs : Args n) (i : Nat) :
    (arg xs i).levels f = arg (args f xs) i := by
  simp only [arg, args, Specialize.args, List.getElem?_map]
  cases xs[i]? with
  | none => exact congrArg Term.univ zero
  | some => rfl

theorem parameters_map (zero : f 0 = 0) (k : Nat) (xs : Args (d+n)) :
    Specialize.images f (parameters (d := d) k xs) = parameters k (args f xs) := by
  funext i
  cases i using Slot.cases (d := d) (n := k) with
  | l i => simp only [Specialize.images, parameters, Subst.ofLocals_loc, arg_map zero]
  | g c => simp only [Specialize.images, parameters, Subst.ofLocals, Slot.split_decl, Term.levels]

theorem actuals_map {k : Nat} (f : Nat → Nat) (L : Layer d k) (s : Subst (d+k) (d+n))
    (X : Term (d+n)) :
    args f (L.actuals s X) = (layer f L).actuals (Specialize.images f s) (X.levels f) := by
  simp only [layer, Layer.actuals, args, Specialize.args, List.map_append, List.map_cons, List.map_nil,
    List.map_take, List.map_drop, List.map_map, Function.comp_def, Specialize.subst]

end Linea.Core.Mixed.Spec
