import Linea.Core.Mixed.Charge
import Linea.Core.RuntimeDispatch

/-! The erased dispatcher retains the compiled program. Only an erased
operand of a data eliminator can be replaced by a constructor tag.
`root_data` compares the two dispatchers even on rejected data tables. -/
namespace Linea.Core.Mixed.Runtime
open Dispatch (Args applyArgs head view)
open Linea.Core.Runtime (erase dummy)

variable {d n : Nat} {ds : Library d}

private def rules : Block d → List (Rule d)
  | .data a => a.family.rules
  | .codata _ => []

private def dataRule (ds : Library d) (j : Fin d) :=
  (ds.flatMap rules).find? (fun r => r.key.level.val == j.val)

def patch (ds : Library d) : Term (d+n) → Term (d+n)
  | .app .zero f _ =>
    let tag := do
      let (j,_) ← view (d := d) f []
      let rule ← dataRule ds j
      let ctor ← rule.owner.ctors.head?
      return applyArgs (head ctor.key.level) (List.replicate rule.owner.arity (.zero,dummy))
    .app .zero f (tag.getD dummy)
  | t => t

theorem patch_same (ds : Library d) (x : Term (d+n)) :
    erase (patch ds x) = erase x := by
  cases x with
  | app q => cases q <;> rfl
  | _ => rfl

def root (ds : Library d) (x : Term (d+n)) : Option (Term (d+n)) :=
  (Mixed.step (program ds) (patch ds x)).map erase

theorem root_data (xs : Catalog d) (x : Term (d+n)) :
    root (xs.map Block.data) x = Core.Runtime.root (xs.map Instance.family) x := by
  rw [root, data_step, Core.Runtime.root]
  have eq : patch (xs.map Block.data) x = Core.Runtime.patch (xs.map Instance.family) x := by
    cases x with
    | app q =>
      cases q <;> try rfl
      simp only [patch, Core.Runtime.patch, dataRule, Dispatch.find, List.flatMap_map]
      rfl
    | _ => rfl
  rw [eq]

private theorem rule_levels (ds : Library d) :
    ((ds.flatMap rules).map (fun r => r.key.level.val)).Sublist
      ((roles ds).map (fun p => p.1.level.val)) := by
  induction ds with
  | nil => exact .slnil
  | cons b ds ih =>
    rw [roles, List.flatMap_cons, List.flatMap_cons, List.map_append, List.map_append]
    refine List.Sublist.append ?_ ih
    cases b with
    | codata => exact List.nil_sublist _
    | data =>
      simp only [rules, Block.roles, List.map_cons, List.map_append, List.map_map,
        Function.comp_def]
      exact List.Sublist.cons _ (List.sublist_append_right _ _)

theorem patch_data {a : Instance d} {r : Rule d} {c : r.owner.Ctor}
    {xs ys : Args (d+n)} (ok : admit ds = true) (ha : Block.data a ∈ ds)
    (hr : r ∈ a.family.rules) (hc : c ∈ r.owner.ctors)
    (m : Match (program ds) (dataCode r) (dataArm r c) xs ys) :
    patch ds (erase (call (dataCode r) (dataArm r c) xs ys)) =
      call (dataCode r) (dataArm r c) (xs.map Core.Runtime.eraseArg)
        (ys.map Core.Runtime.eraseArg) := by
  rw [call, erase, Core.Runtime.eraseApplyArgs, Core.Runtime.eraseApplyArgs, call]
  have hd (i : Fin d) : erase (head (n := n) i) = head (n := n) i := rfl
  rw [hd,hd]
  cases e : (dataCode r).grade with
  | one | many => rfl
  | zero =>
    change r.scrut = .zero at e
    have hit : dataRule ds r.key.level = some r :=
      find_unique_nat _ ((role_nodup (ordered (loaded ok))).sublist (rule_levels ds))
        (List.mem_flatMap.mpr ⟨_,ha,hr⟩)
    have unique : ∃ key ix, r.owner.ctors = [⟨key,.result ix⟩] := by
      rw [a.family.owns hr]
      have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ ha
      simp only [admissible,Bool.and_eq_true] at good
      have single := List.all_eq_true.mp good.1.1.2 r hr
      simp [e,Family.singleton] at single
      split at single <;> try contradiction
      exact ⟨_,_,by assumption⟩
    obtain ⟨key,ix,eq⟩ := unique
    rw [eq] at hc
    cases List.mem_singleton.mp hc
    have params := m.fields
    simp only [dataArm,Dispatch.ctorGrades,Dispatch.fieldGrades,List.append_nil] at params
    simp [dataCode,dataArm,patch,Dispatch.view_args,hit,eq,Core.Runtime.eraseArg_parameters _ _ params]

end Linea.Core.Mixed.Runtime
