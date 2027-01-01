import Linea.Core.Restriction

/-! Insert new levels before the locals. Relocate the original annotations
as well as the keys so recursively computed indices stay in scope. -/
namespace Linea.Core
variable {d e n k : Nat} {b : Bool} (h : d ≤ e)

def Key.grow (a : Key d) : Key e := ⟨a.name,a.level.castLE h⟩

def Parameters.grow {k} : Parameters d k → Parameters e k
  | .nil => .nil
  | .snoc p x => .snoc (grow p) (x.grow h)

def Index.grow : Index d b k → Index e b k
  | .none => .none
  | .atTerm x => .atTerm (x.grow h)

def Fields.grow {k} : Fields d b k → Fields e b k
  | .result i => .result (i.grow h)
  | .field q a fs => .field q (a.grow h) (grow fs)
  | .child q i fs => .child q (i.grow h) (grow fs)

def Constructor.grow (c : Constructor d b k) : Constructor e b k :=
  ⟨c.key.grow h,c.fields.grow h⟩

def growSlot (s : Key d × ElimMode) := (s.1.grow h,s.2)

def Family.grow : Family d → Family e
  | ⟨a,k,p,none,u,cs,r,l,more⟩ =>
    ⟨a.grow h,k,p.grow h,none,u,cs.map (Constructor.grow h),r.grow h,l,more.map (growSlot h)⟩
  | ⟨a,k,p,some i,u,cs,r,l,more⟩ =>
    ⟨a.grow h,k,p.grow h,some (i.grow h),u,cs.map (Constructor.grow h),r.grow h,l,more.map (growSlot h)⟩

def Rule.grow (r : Rule d) : Rule e := ⟨r.owner.grow h,growSlot h r.slot⟩

theorem Family.grow_rules (D : Family d) : (D.grow h).rules = D.rules.map (Rule.grow h) := by
  cases D with
  | mk key k p i u cs r l more =>
    cases i <;> simp only [rules,grow,List.map_cons,List.map_map,Function.comp_def] <;> rfl

theorem Rule.grow_scheme (r : Rule d) : (r.grow h).scheme = r.scheme.grow h := by
  obtain ⟨⟨_,_,_,i,_,_,_,_,_⟩,_⟩ := r
  cases i <;> rfl

def Families.grow (ds : Families d) : Families e := ds.map (Family.grow h)

theorem Term.grow_app (q) (f x : Term (d+n)) :
    (app q f x).grow h = app q (f.grow h) (x.grow h) := rfl

theorem Term.grow_pi (q) (a : Term (d+n)) (t : Term (d+(n+1))) :
    (pi q a t).grow h = pi q (a.grow h) (t.grow (n := n+1) h) := by
  simp only [grow,rename,Ren.lift_extend]

theorem Term.grow_lam (q) (a : Term (d+n)) (t : Term (d+(n+1))) :
    (lam q a t).grow h = lam q (a.grow h) (t.grow (n := n+1) h) := by
  simp only [grow,rename,Ren.lift_extend]

theorem Term.grow_weaken (x : Term (d+n)) :
    x.weaken.grow (n := n+1) h = (x.grow h).weaken := by
  unfold grow
  rw [← Ren.lift_extend,rename_weaken]

theorem Term.grow_injective {x y : Term (d+n)} (eq : x.grow h = y.grow h) : x = y := by
  let s : Subst (e+n) (d+n) := Slot.split (fun i => .var (Slot.loc i))
    (fun j => if p : j.val < d then .var (Slot.decl ⟨j.val,p⟩) else .univ 0)
  have back (t : Term (d+n)) : (t.grow h).subst s = t := by
    rw [grow,subst_rename]
    have id : (fun i => s (Ren.extend h i)) = Term.var := by
      funext i
      cases i using Slot.cases (d := d) (n := n) with
      | l i => simp only [Ren.extend,Slot.split_loc,s]
      | g j => simp only [Ren.extend,Slot.split_decl,s,Fin.val_castLE,dite_eq_left j.isLt]
    rw [id,subst_var]
  rw [← back x,eq,back]

theorem Key.grow_term (a : Key d) :
    (a.term (n := n)).grow h = (a.grow h).term := Term.grow_decl h _

theorem Fields.grow_recursive (fs : Fields d b k) :
    (fs.grow h).recursive = fs.recursive := by
  induction fs <;> simp_all only [grow,recursive]

namespace Dispatch
theorem grow_grades (fs : Fields d b k) : fieldGrades (fs.grow h) = fieldGrades fs := by
  induction fs <;> simp_all only [Fields.grow,fieldGrades]

def argsGrow (xs : Args (d+n)) : Args (e+n) := xs.map (fun z => (z.1,z.2.grow h))

theorem grow_args (f : Term (d+n)) (xs : Args (d+n)) :
    (applyArgs f xs).grow h = applyArgs (f.grow h) (argsGrow h xs) := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih => exact ih (.app a.1 f a.2)

theorem grow_arg (xs : Args (d+n)) (i : Nat) :
    (arg xs i).grow h = arg (argsGrow h xs) i := by
  simp only [arg,argsGrow,List.getElem?_map]
  cases xs[i]? <;> rfl

theorem grow_parameters (xs : Args (d+n)) :
    Subst.grow h (parameters k xs) = parameters k (argsGrow h xs) := by
  simp only [Subst.grow,parameters,Subst.ofLocals_loc,grow_arg]

theorem grow_cons (x : Term (d+n)) (s : Subst (d+k) (d+n)) :
    Subst.grow (n := k+1) h (Slot.cons x s) = Slot.cons (x.grow h) (Subst.grow h s) := by
  funext i
  cases i using Slot.cases (d := e) (n := k+1) with
  | g c => rw [Slot.decl_succ,Slot.cons_succ,← Slot.decl_succ,Subst.grow,Subst.ofLocals,
      Slot.split_decl,Subst.grow,Subst.ofLocals,Slot.split_decl]
  | l i =>
    rw [Subst.grow,Subst.ofLocals_loc]
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change (s (Slot.loc i)).grow h = Subst.grow h s (Slot.loc i)
      rw [Subst.grow,Subst.ofLocals_loc]

theorem fixed_cons (x : Term (d+n)) {s : Subst (d+k) (d+n)} (p : Fixed s) :
    Fixed (n := k+1) (Slot.cons x s) := by
  intro c
  rw [Slot.decl_succ,Slot.cons_succ]
  exact p c

theorem grow_index (i : Index d b k) (f : Term (d+n)) {s : Subst (d+k) (d+n)} (p : Fixed s) :
    (i.applyTo f s).grow h = (i.grow h).applyTo (f.grow h) (Subst.grow h s) := by
  cases i <;> simp only [Index.grow,Index.applyTo,Term.grow_app,Term.grow_subst h p]

theorem grow_supply {D : Family d} {E : Family e} (l : E.scrut = D.scrut)
    (fs : Fields d b k) (r f : Term (d+n)) {s : Subst (d+k) (d+n)} (p : Fixed s)
    (xs : Args (d+n)) :
    (supply D r f s fs xs).grow h =
      supply E (r.grow h) (f.grow h) (Subst.grow h s) (fs.grow h) (argsGrow h xs) := by
  induction fs generalizing xs f with
  | result => cases xs <;> rfl
  | field _ _ _ ih | child _ _ _ ih =>
    cases xs with
    | nil => rfl
    | cons a xs =>
      rw [supply,ih _ (fixed_cons _ p)]
      simp only [argsGrow,List.map_cons,Fields.grow,supply,Term.grow_app,grow_index h _ _ p,
        grow_cons,Family.childGrade,Family.fieldGrade,l]

end Dispatch
end Linea.Core
