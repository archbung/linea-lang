import Linea.Core.Syntax

/-!
# Laws for simultaneous substitution

These equalities hold for arbitrary slot maps. To compose substitutions
under a binder, first commute renaming with substitution in both directions.
This gives the weakening equation needed for the old slots of a lifted map.
-/
namespace Linea.Core
variable {n m k : Nat}

theorem Ren.lift_id : Ren.lift (n := n) id = id := by
  funext i
  cases i using Fin.cases <;> rfl

theorem Subst.lift_var : Subst.lift (n := n) Term.var = Term.var := by
  funext i
  cases i using Fin.cases <;> rfl

theorem Term.rename_id (t : Term n) : t.rename id = t := by
  induction t <;> simp_all only [rename, Ren.lift_id, id_eq]

theorem Term.subst_var (t : Term n) : t.subst var = t := by
  induction t <;> simp_all only [subst, Subst.lift_var]

theorem Ren.lift_comp (r : Ren n m) (p : Ren m k) :
    Ren.lift (fun i => p (r i)) = fun i => Ren.lift p (Ren.lift r i) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem Term.rename_rename (t : Term n) (r : Ren n m) (p : Ren m k) :
    (t.rename r).rename p = t.rename (fun i => p (r i)) := by
  induction t generalizing m k <;> simp_all only [rename, Ren.lift_comp]

theorem Term.rename_weaken (t : Term n) (r : Ren n m) :
    t.weaken.rename (Ren.lift r) = (t.rename r).weaken := by
  unfold weaken
  rw [rename_rename, rename_rename]
  rfl

theorem Subst.lift_after_rename (r : Ren n m) (s : Subst m k) :
    Subst.lift (fun i => s (r i)) = fun i => Subst.lift s (Ren.lift r i) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem Term.subst_rename (t : Term n) (r : Ren n m) (s : Subst m k) :
    (t.rename r).subst s = t.subst (fun i => s (r i)) := by
  induction t generalizing m k <;> simp_all only [rename, subst, Subst.lift_after_rename]

theorem Subst.lift_rename (s : Subst n m) (r : Ren m k) :
    Subst.lift (fun i => (s i).rename r) =
      fun i => (Subst.lift s i).rename (Ren.lift r) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact ((s i).rename_weaken r).symm

theorem Term.rename_subst (t : Term n) (s : Subst n m) (r : Ren m k) :
    (t.subst s).rename r = t.subst (fun i => (s i).rename r) := by
  induction t generalizing m k <;> simp_all only [rename, subst, Subst.lift_rename]

theorem Term.subst_weaken (t : Term n) (s : Subst n m) :
    t.weaken.subst (Subst.lift s) = (t.subst s).weaken := by
  unfold weaken
  rw [subst_rename, rename_subst]
  rfl

theorem Subst.lift_comp (s : Subst n m) (p : Subst m k) :
    Subst.lift (fun i => (s i).subst p) =
      fun i => (Subst.lift s i).subst (Subst.lift p) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact ((s i).subst_weaken p).symm

/-- Composition needs no injectivity, closure or typing assumption. -/
theorem Term.subst_subst (t : Term n) (s : Subst n m) (p : Subst m k) :
    (t.subst s).subst p = t.subst (fun i => (s i).subst p) := by
  induction t generalizing m k <;> simp_all only [subst, Subst.lift_comp]

/-- Renaming is the special case in which all images are variables. -/
theorem Term.rename_eq_subst (t : Term n) (r : Ren n m) :
    t.rename r = t.subst (fun i => var (r i)) := by
  exact (t.rename r).subst_var.symm.trans (t.subst_rename r var)

theorem Term.instantiate_weaken (t x : Term n) : t.weaken.instantiate x = t := by
  unfold instantiate weaken
  rw [subst_rename]
  exact t.subst_var

/-- Substituting in a body before opening it extends the environment by the argument. -/
theorem Term.instantiate_lift (body : Term (n+1)) (s : Subst n m) (x : Term m) :
    (body.subst (Subst.lift s)).instantiate x = body.subst (Fin.cases x s) := by
  unfold instantiate
  rw [subst_subst]
  apply congrArg (fun p => body.subst p)
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact (s i).instantiate_weaken x

theorem Term.subst_instantiate (body : Term (n+1)) (x : Term n) (s : Subst n m) :
    (body.instantiate x).subst s =
      (body.subst (Subst.lift s)).instantiate (x.subst s) := by
  rw [instantiate_lift, instantiate, subst_subst]
  apply congrArg (fun p => body.subst p)
  funext i
  cases i using Fin.cases <;> rfl

theorem Term.rename_instantiate (body : Term (n+1)) (x : Term n) (r : Ren n m) :
    (body.instantiate x).rename r =
      (body.rename (Ren.lift r)).instantiate (x.rename r) := by
  unfold instantiate
  rw [rename_subst, subst_rename]
  apply congrArg (fun p => body.subst p)
  funext i
  cases i using Fin.cases <;> rfl

end Linea.Core
