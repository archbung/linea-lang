import Linea.Core.Template
import Linea.Core.Reduction

/-! Specialization preserves open reduction and conversion. Dispatch can
use an arbitrary map on labels. Its default argument (universe zero) is
never used by a successful contraction, even if the map changes zero. -/
namespace Linea.Core.Specialize
open Dispatch
variable (f : Nat → Nat) {d n k : Nat} {b : Bool}

def args (xs : Args n) : Args n := xs.map fun a => (a.1,a.2.levels f)

theorem view_map (t : Term (d+n)) (xs : Args (d+n)) {c : Fin d} {ys : Args (d+n)}
    (h : view t xs = some (c,ys)) : view (t.levels f) (args f xs) = some (c,args f ys) := by
  cases t with
  | var i =>
    cases i using Slot.cases (d := d) (n := n) <;>
      simp only [view,spine,Slot.split_decl,Slot.split_loc,Option.some.injEq,Prod.mk.injEq] at h
    · contradiction
    · obtain ⟨rfl,rfl⟩ := h
      simp only [Term.levels,view,spine,Slot.split_decl]
  | app q t x => exact view_map t ((q,x)::xs) h
  | _ => simp [view,spine] at h
termination_by sizeOf t

theorem applyArgs_map (xs : Args n) (t : Term n) :
    (applyArgs t xs).levels f = applyArgs (t.levels f) (args f xs) := by
  induction xs generalizing t with
  | nil => rfl
  | cons a xs ih => exact ih (.app a.1 t a.2)

theorem arg_map (xs : Args n) (i : Nat) (h : i < xs.length) :
    (arg xs i).levels f = arg (args f xs) i := by
  simp only [arg,args,List.getElem?_map,List.getElem?_eq_getElem h]
  rfl

theorem parameters_map (xs : Args (d+n)) (bound : k ≤ xs.length) :
    images f (parameters (d := d) k xs) = parameters k (args f xs) := by
  funext i
  cases i using Slot.cases (d := d) (n := k) with
  | l i => simp only [images,parameters,Subst.ofLocals_loc,arg_map f xs (k-1-i.val) (by omega)]
  | g c => simp only [images,parameters,Subst.ofLocals,Slot.split_decl,Term.levels]

theorem grades_map (fs : Fields d b k) : fieldGrades (fields f fs) = fieldGrades fs := by
  induction fs <;> simp only [fields,fieldGrades, *]

theorem supply_map (D : Family d) (fs : Fields d b k) (r t : Term (d+n))
    (s : Subst (d+k) (d+n)) (xs : Args (d+n)) :
    (supply D r t s fs xs).levels f =
    supply (family f D) (r.levels f) (t.levels f) (images f s) (fields f fs) (args f xs) := by
  have live : (family f D).scrut = D.scrut := by
    obtain ⟨_,_,_,i,_,_,_,_,_⟩ := D
    cases i <;> rfl
  have ext {j} (s : Subst j (d+n)) (x : Term (d+n)) : images f (Slot.cons x s) = Slot.cons (x.levels f) (images f s) := by
    funext i
    cases i using Fin.cases <;> rfl
  induction fs generalizing t xs with
  | result => cases xs <;> rfl
  | field _ _ _ ih | child _ _ _ ih =>
    cases xs with
    | nil => rfl
    | cons a xs =>
      rw [supply,ih]
      simp only [fields,args,List.map_cons,supply,Term.levels,applyIndex,ext,
        Family.fieldGrade,Family.childGrade,live]


theorem fire_map (D : Family d) (s : Key d × ElimMode) (a : Fin d) (q : Grade)
    (xs ys : Args (d+n)) {t : Term (d+n)} (h : fire ⟨D,s⟩ a q xs ys = some t) :
    fire (rule f ⟨D,s⟩) a q (args f xs) (args f ys) = some (t.levels f) := by
  rw [fire] at h
  split at h <;> try contradiction
  rename_i c hc
  split at h <;> try contradiction
  rename_i ok
  cases h
  have len := congrArg List.length ok.2.1
  have bound := congrArg List.length ok.2.2
  simp only [elimGrades,ctorGrades,List.length_map,List.length_append,List.length_replicate] at len bound
  have hit : D.ctors.findIdx (fun z => z.key.level.val == c.key.level.val) < D.ctors.length :=
    List.findIdx_lt_length_of_exists ⟨c,List.mem_of_find?_eq_some hc,Nat.beq_refl _⟩
  have enough : D.arity + 1 + D.ctors.findIdx (fun z => z.key.level.val == c.key.level.val) < xs.length := by
    omega
  have gr (us : Args (d+n)) : (args f us).map Prod.fst = us.map Prod.fst := by
    rw [args,List.map_map]
    rfl
  have elim : elimGrades (family f D) = elimGrades D := by
    rw [elimGrades,methodGrade]
    obtain ⟨_,_,_,i,_,_,_,_,_⟩ := D
    cases i <;> simp only [elimGrades,family,List.length_map] <;> rfl
  simp only [fire,rule,gr,elim]
  obtain ⟨key,k,p,i,u,cs,r,l,more⟩ := D
  cases i
  all_goals
    have picked := congrArg (Option.map (ctor f)) hc
    simp only [pick,family,List.find?_map]
    unfold pick at picked
    dsimp only [Function.comp_def,ctor] at picked ⊢
    erw [picked]
    refine Eq.trans (ite_eq_left ?_) ?_
    rotate_left
    · apply congrArg some
      dsimp only [contract]
      rw [supply_map,applyArgs_map,arg_map _ _ _ enough,parameters_map _ _ (show k ≤ ys.length by
        dsimp only at bound
        omega)]
      simp only [family,ctor,List.length_map,List.findIdx_map,args,List.map_take,List.map_drop]
      rfl
    · refine ⟨ok.1, ok.2.1, ?_⟩
      simp only [ctorGrades,ctor,grades_map]
      exact ok.2.2

theorem root {ds : Families d} {t u : Term (d+n)} (h : Dispatch.step ds t = some u) :
    Dispatch.step (table f ds) (t.levels f) = some (u.levels f) := by
  cases t with
  | app q t x =>
    rw [Dispatch.step] at h
    split at h <;> try contradiction
    rename_i e xs a ys ht hx
    split at h <;> try contradiction
    rename_i r hr
    have vt := view_map f t [] ht
    have vx := view_map f x [] hx
    simp only [show args (n := d+n) f [] = [] from rfl] at vt vx
    rw [Term.levels,Dispatch.step,vt,vx]
    simp only [find,hr,Option.map_some]
    exact fire_map f r.owner r.slot a q xs ys h
  | _ => simp [Dispatch.step] at h

variable {ds : Families d} {a c : Term (d+n)}

theorem step (h : Step ds a c) : Step (table f ds) (a.levels f) (c.levels f) := by
  induction h with
  | root r => exact .root (root f r)
  | beta => rw [instantiate]; exact .beta
  | piL _ ih => exact .piL ih
  | piR _ ih => exact .piR ih
  | lamL _ ih => exact .lamL ih
  | lamR _ ih => exact .lamR ih
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih

theorem steps (h : Steps ds a c) : Steps (table f ds) (a.levels f) (c.levels f) :=
  h.map (Term.levels f) (fun r => step f r)

theorem conv (h : Conv ds a c) : Conv (table f ds) (a.levels f) (c.levels f) := by
  induction h with
  | red r => exact .red (step f r)
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ i j => exact .trans i j
end Linea.Core.Specialize
